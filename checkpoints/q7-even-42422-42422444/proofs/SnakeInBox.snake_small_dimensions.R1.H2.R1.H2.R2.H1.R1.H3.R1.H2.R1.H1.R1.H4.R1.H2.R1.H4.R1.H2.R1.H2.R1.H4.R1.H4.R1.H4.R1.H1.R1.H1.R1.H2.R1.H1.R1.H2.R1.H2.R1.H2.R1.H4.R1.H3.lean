import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s41282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293467) (lf 7969885243834116915238) (lf 57349)) (node (lf 11476983971) (lf 1116992771199516683) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8043699245025388494892) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911))) (node (node (lf 106507) (lf 3244369) (lf 1044953873154637912) (lf 106507)) (node (lf 24741897609229) (lf 126453166162006) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 8486529194683838267446) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798886) (lf 828759097855049740) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027071633) (lf 3539321) (lf 14027071633) (lf 14027071633)) (node (lf 1515699) (lf 1026922976333217816) (lf 1515699) (lf 1515699)) (node (lf 14966972615) (lf 954875276960628812) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 7453367393773962166294) (lf 7315693645) (lf 7315693645))) (node (node (lf 8043618172539944263818) (lf 954848892238331932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819308721) (lf 8412553052910864777244) (lf 12819308721) (lf 12819308721)) (node (lf 48934106603545) (lf 936833392740794394) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466164312) (lf 8560181050895361425440) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597573) (lf 3408169) (lf 8560199070791429079082) (lf 1597573)) (node (lf 15369281669) (lf 1035930175722176523) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 981879283209945132) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690018385) (lf 1071957875511640072) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293082253) (lf 3277145) (lf 8191264204709729747014) (lf 95118293082253)) (node (lf 130303739076749) (lf 126450683084811) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 9150503897146556252218) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407143297191) (lf 8560226075896518934540) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1286291) (lf 3539327) (lf 1286291) (lf 1286291)) (node (lf 101717107859607) (lf 1035940071326973976) (lf 101717107859607) (lf 101717107859607)) (node (lf 941365585509941392) (lf 1035940071327137868) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 131407076245678) (lf 7010483408616565243930) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10537361549) (lf 900814488306286599) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 8486421093999130017820) (lf 4765294659) (lf 4765294659)) (node (lf 66526426767385) (lf 999910175803162698) (lf 66526426767385) (lf 66526426767385)) (node (lf 761917) (lf 8560036937906308562980) (lf 761917) (lf 761917)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8560262124484747264048) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1117002667811340360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9150422830154240180278) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876195) (lf 8560262102494514708488) (lf 1876195) (lf 1876195))) (node (node (lf 1302673) (lf 3490145) (lf 8781623070961850581072) (lf 1302673)) (node (lf 11879702699) (lf 918820090991050776) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 1035930175722487866) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032805) (lf 8191075027137100775446) (lf 8121032805) (lf 8121032805))) (node (node (lf 84022336846697872777953286) (lf 109960223064088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399003) (lf 125351037239320) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569875) (lf 1117009263874277460) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 8191210137324945391642) (lf 974931) (lf 974931))) (node (node (lf 6375858207) (lf 1026915279751708683) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 9150566931048665137180) (lf 55531042021443) (lf 55531042021443)) (node (lf 12765570287955625000986) (lf 6051225685288554807304) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3482023) (lf 7969849213937586257956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3260743) (lf 1071964475802632260) (lf 581639)) (node (lf 90067113590792198824411146) (lf 116557293027412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 954863183003811894) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474425509) (lf 828747003226963980) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1116987273641295896) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 8486457146985404858440) (lf 5436465223) (lf 5436465223)) (node (lf 136355080077512) (lf 8560036930209727168534) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1269787) (lf 126452897726488) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9150359765465805717532) (lf 4094124061) (lf 4094124061)) (node (lf 52232775721031) (lf 1117012562409160794) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 6494001599448057430048) (lf 2023543) (lf 2023543))) (node (node (lf 53328528777233) (lf 100061329932299) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311491) (lf 7527109346167288709164) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241869909) (lf 828752500516749320) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 7969786164642314584102) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548869) (lf 3440925) (lf 8191291208715307974694) (lf 548869)) (node (lf 15235113123) (lf 954865384912748602) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 9150503889449974857772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690001951) (lf 7305703361494888349704) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1155211) (lf 3391829) (lf 1071984267011932264) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 119856096346202) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 7822320309438543102010) (lf 13758980291) (lf 13758980291)) (node (lf 128108608643239) (lf 855785093665898508) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3422740499) (lf 3391869) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 954873077803057176) (lf 1499191) (lf 1499191)) (node (lf 6510223439) (lf 8486457149184428113996) (lf 6510223439) (lf 6510223439)) (node (lf 1941709) (lf 8191246163922941165590) (lf 1941709) (lf 1941709))) (node (node (lf 18143888236557) (lf 85768349646859) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248542897) (lf 7822320292945868685340) (lf 17248542897) (lf 17248542897)) (node (lf 66526426882121) (lf 999887086058979360) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 8560262115688654241824) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597575) (lf 3195179) (lf 936849889374634032) (lf 1597575)) (node (lf 6912532515) (lf 1116994971498381370) (lf 6912532515) (lf 6912532515)) (node (lf 57729796874311) (lf 1026915279752134700) (lf 57729796874311) (lf 57729796874311)) (node (lf 12986944728738600517712) (lf 7305793433487435923464) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093893) (lf 3440987) (lf 8560226107782356140102) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 136347495694347) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 8486457139288823463994) (lf 59928820162573) (lf 59928820162573)) (node (lf 8781695141208057757862) (lf 6125012669280108625942) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14295474309) (lf 9060401163) (lf 14295474309) (lf 14295474309)) (node (lf 105015642742935) (lf 1026937269984591896) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912656949392) (lf 9150621000632472748108) (lf 114912656949392) (lf 114912656949392)) (node (lf 7449944113) (lf 6493992588950267789338) (lf 7449944113) (lf 7449944113))) (node (node (lf 14832345229) (lf 918828887084204043) (lf 14832345229) (lf 14832345229)) (node (lf 6644359235) (lf 954848889352650780) (lf 6644359235) (lf 6644359235)) (node (lf 136903762026697) (lf 1071978764957499486) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 8560054952304818077732) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 909831590682116158) (lf 11074084997)) (node (lf 3288653833) (lf 112159246516300) (lf 3288653833) (lf 3288653833)) (node (lf 119310502125765) (lf 8043681236124437119030) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007363) (lf 6051207673089068548108) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 3391845) (lf 8781650096957661364312) (lf 1433739)) (node (lf 11745452199) (lf 1026906483658555416) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 9150620990736868098106) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121032777) (lf 6272631657866327261206) (lf 8121032777) (lf 8121032777))) (node (node (lf 819742003734659206) (lf 116553869885451) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834534455804051482) (lf 1117018059967332376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12544308438262711230546) (lf 119853210615894) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 679987) (lf 7674755346455666966554) (lf 679987) (lf 679987))) (node (node (lf 14966595743) (lf 1116987274916986924) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 8486529180390187106332) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610379350171) (lf 6051252706886319079432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3162443) (lf 999907981276201030) (lf 1630343)) (node (lf 102815948431523) (lf 1035944471588290644) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013001) (lf 981884780365398070) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307497435301) (lf 6125057699778824273932) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5435957257) (lf 3506545) (lf 5435957257) (lf 5435957257)) (node (lf 3959840803) (lf 100061329932312) (lf 3959840803) (lf 3959840803)) (node (lf 6375989323) (lf 1026930672914841672) (lf 6375989323) (lf 6375989323)) (node (lf 16040878251) (lf 7969786155846221561878) (lf 16040878251) (lf 16040878251))) (node (node (lf 85232590957989897410068490) (lf 136347495104523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 7822239228152575868956) (lf 34638576148527) (lf 34638576148527)) (node (lf 47834326425623) (lf 1035953265466703968) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 8191102054232423186464) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625756950164884652048) (lf 981884780365135883) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713432342661) (lf 837764095133827116) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321741) (lf 7969732104954111623176) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 891813892429758502) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 8781623047872106397734) (lf 286739)) (node (lf 6778363941) (lf 981886982677020730) (lf 6778363941) (lf 6778363941)) (node (lf 127007486189767) (lf 8412670155297269645356) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087631) (lf 855785093397463048) (lf 6376087631) (lf 6376087631))) (node (node (lf 1155085) (lf 3539285) (lf 8560262132181328658494) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 1117012562409111559) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 8412616119798322495546) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288199) (lf 972878683977744396) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1269907) (lf 3506557) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578646) (lf 1026930672914726936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750395921) (lf 1026932871938097228) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 8191327228716233981974) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478164982626875817996) (lf 1026906486276390940) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17248493729) (lf 8412616103305648078876) (lf 17248493729) (lf 17248493729)) (node (lf 66526963769429) (lf 101166881873968) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186392) (lf 6272640672762163413028) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1071957878195994672) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 109960223178824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 9150611975841031946284) (lf 57729259986953) (lf 57729259986953)) (node (lf 12986944727638820388896) (lf 7674737322161552801800) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7526974222789667537028) (lf 3211615) (lf 8560289158177139441734) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1035953267949748324) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114947084) (lf 1026922976333447226) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 7969687076654419230742) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 85771235328024) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 6443155480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933395) (lf 1035944469373567060) (lf 5704933395) (lf 5704933395)) (node (lf 7047094321) (lf 6494019610548032061466) (lf 7047094321) (lf 7047094321))) (node (node (lf 2214846487) (lf 954857688331354156) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 981870486714236956) (lf 15235326147) (lf 15235326147)) (node (lf 136354006204616) (lf 6493929528659879837704) (lf 136354006204616) (lf 136354006204616)) (node (lf 210014640652350) (lf 7969786163542802956324) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1044939579503476798) (lf 13221601413)) (node (lf 7046832165) (lf 1035940071326973963) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035271) (lf 7822338321638029361206) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 3539301) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 900814488306286616) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 918844281589432392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835916005) (lf 7969732112650693017622) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 819742003734659206) (lf 5771558923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 7379472334386467536924) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368595) (lf 125351037239382) (lf 14564368595) (lf 14564368595)) (node (lf 2023603) (lf 8560262112390119358490) (lf 2023603) (lf 2023603))) (node (node (lf 12819095703) (lf 900819990092513334) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 7379517379178834346028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 120410684874907) (lf 828750301493461000) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 8560262117887677497380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3375437) (lf 999910180299456586) (lf 4899151881)) (node (lf 11745452195) (lf 1117009265149542484) (lf 11745452195) (lf 11745452195)) (node (lf 7969930299079227113608) (lf 1116992771199778870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1062975421309026468) (lf 7010501415318493364236) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731940489) (lf 3506547) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 1035927976698888216) (lf 1466531) (lf 1466531)) (node (lf 7449862223) (lf 8486484168583169130568) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 882806692101259286) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 120407060603027) (lf 819740903148535836) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 8486322014807327686684) (lf 4228309023) (lf 4228309023)) (node (lf 103367511432038939215151126) (lf 999873891919446024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 882806692772347936) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521290514576) (lf 100064887046198) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311429) (lf 7527172396562072010796) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241755165) (lf 6494001586253917896712) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 7969786166841337839658) (lf 1106053)) (node (lf 15369281699) (lf 102263910301754) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278150) (lf 94564443144236) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 122610177917086) (lf 936849886690279432) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 7969930296323065118788) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 125353386082400) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 8043699252721969889338) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407143526567) (lf 7674737324360576057356) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 112155958018072) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553310987325458780586000) (lf 8412697194487219961932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909359) (lf 8781695096670051434518) (lf 909359) (lf 909359))) (node (node (lf 10478164998020239958028) (lf 1116978477548142603) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 140750240546976) (lf 918820091662532636) (lf 140750240546976) (lf 140750240546976)) (node (lf 66526426865689) (lf 936853183950094398) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058409375531192) (lf 7305658340891777351716) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7969885249331675054128) (lf 1089541)) (node (lf 819750800901554310) (lf 1026930675263766600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 7822257256844736544822) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778806307) (lf 7969930263337716285448) (lf 6778806307) (lf 6778806307))) (node (node (lf 647185) (lf 3342687) (lf 8560289160376162697290) (lf 647185)) (node (lf 7449468971) (lf 1117019160754192486) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 8412697184591615311930) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032807) (lf 828750302432985110) (lf 8121032807) (lf 8121032807))) (node (node (lf 47830836387863) (lf 100059182202891) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 119853210615832) (lf 16711622839) (lf 16711622839)) (node (lf 14698586323) (lf 8486484175180238897236) (lf 14698586323) (lf 14698586323)) (node (lf 1657384043480219696) (lf 882806692369694746) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 4228112411) (lf 981879286095626284) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1116978477548617756) (lf 14161633475) (lf 14161633475)) (node (lf 52233044189211) (lf 7969669054559328321544) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 891813892295540772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3342661) (lf 936856486981271620) (lf 1105927)) (node (lf 1333122666856742920) (lf 116557561380948) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 128106595147913) (lf 8486421108292781178934) (lf 128106595147913) (lf 128106595147913)) (node (lf 107598678076773038304280644) (lf 8559964867118130970636) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7600842271574581133446) (lf 3457383) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401455) (lf 981879282806915096) (lf 401455) (lf 401455)) (node (lf 8707854107422429315212) (lf 954873077937373256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117020816129425608) (lf 7231871356900223533078) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 48930482233353) (lf 9060483096) (lf 48930482233353) (lf 48930482233353)) (node (lf 104466155454618) (lf 8043555121041219354652) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564368581) (lf 1117018059967332438) (lf 14564368581) (lf 14564368581)) (node (lf 135255098540210) (lf 828752502127362080) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1318945) (lf 954863185621057590) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 8043600165833586163756) (lf 112713432342723) (lf 112713432342723)) (node (lf 990912328639266970) (lf 8560009900915381501960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685)))) (node (node (node (lf 900799099506311300) (lf 3490125) (lf 999913478834339920) (lf 900799099506311300)) (node (lf 1417261) (lf 125351037157387) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 9150566945342316298294) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 61029942616103) (lf 828755799320117260) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 3424633) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 954865381221548056) (lf 12282388627) (lf 12282388627)) (node (lf 16040730831) (lf 1117002666804510792) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 999900282413105174) (lf 1941613) (lf 1941613))) (node (node (lf 120409073901723) (lf 900805696441352220) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 7822257242551085383708) (lf 12819325087) (lf 12819325087)) (node (lf 1777753) (lf 936825696159399948) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 999900283084193824) (lf 16712130743) (lf 16712130743))) (node (node (lf 11208532131) (lf 1035927978913873974) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8412616112101741101100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832804045) (lf 7674593206973476683784) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 8560145025396877279270) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3326235) (lf 8191246172719034187814) (lf 90117)) (node (lf 12013854883) (lf 1116992772475125814) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 918828888426643500) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690034775) (lf 7010528434717234380808) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 221195) (lf 3260753) (lf 1071975470918910040) (lf 221195)) (node (lf 33538124898317) (lf 136348502523990) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416455883) (lf 9150611981338590085174) (lf 120410416455883) (lf 120410416455883)) (node (lf 108203214755541699262988326) (lf 7010555458514021908492) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 1466533) (lf 1035930175722176536) (lf 1466533) (lf 1466533)) (node (lf 16040714439) (lf 8043735291414593568844) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 7674728322658879438870) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043618171440365453450) (lf 85770967367708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819308705) (lf 8486340029205837201436) (lf 12819308705) (lf 12819308705)) (node (lf 53332287348809) (lf 999883787524096026) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583272) (lf 7969930276531855818784) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1138823) (lf 3424553) (lf 8191327239711350259754) (lf 1138823)) (node (lf 1026915284114751620) (lf 1035930178205564986) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 8412697176895033917484) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332690018337) (lf 7305766411889671651336) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112710479126669) (lf 3342681) (lf 8781560015069509140550) (lf 112710479126669)) (node (lf 792728653582860428) (lf 126453166162016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162629) (lf 954865381355978810) (lf 59928820162629) (lf 59928820162629)) (node (lf 135805189808295) (lf 8191327223218675843084) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295474323) (lf 9059893259) (lf 14295474323) (lf 14295474323)) (node (lf 105015642841255) (lf 1117004865827602456) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 1117004865827766348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449976937) (lf 8191075029336124031002) (lf 7449976937) (lf 7449976937))) (node (node (lf 14832345243) (lf 900814492534374444) (lf 14832345243) (lf 14832345243)) (node (lf 5033730115) (lf 9150503880653881835548) (lf 5033730115) (lf 5033730115)) (node (lf 103971162662587912732344344) (lf 999913474338046032) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711431637323710524) (lf 6494019616045590200356) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 8781623053369664536624) (lf 4630618117)) (node (lf 3288653861) (lf 954875276826345483) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 7527172402059630149686) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369789635) (lf 8781623031379431981064) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 3514795) (lf 8560289163674697580624) (lf 1433745)) (node (lf 11879702695) (lf 954848888546885656) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301381) (lf 1116994970223116346) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047258185) (lf 8560009908611962896406) (lf 7047258185) (lf 7047258185))) (node (node (lf 84023517438318590189256710) (lf 112159246352408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115739) (lf 126450683084824) (lf 34638576115739) (lf 34638576115739)) (node (lf 981901281160872082) (lf 8486529211176512684116) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974899) (lf 7674737332057157451802) (lf 974899) (lf 974899))) (node (node (lf 10805829787) (lf 1026915282369413164) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1026906483659112476) (lf 46734412161093) (lf 46734412161093)) (node (lf 12765570287955624935450) (lf 828747002958528520) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 3293511) (lf 909835988728627270) (lf 1122439)) (node (lf 10994466657705893576714) (lf 116557561462868) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502109321) (lf 8412670160794827784246) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307766132933) (lf 828750301761896460) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 900819985864507416) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376005711) (lf 9150539933640156676168) (lf 6376005711) (lf 6376005711)) (node (lf 16040960227) (lf 828755799991205910) (lf 16040960227) (lf 16040960227))) (node (node (lf 50031738724379) (lf 126450682494987) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 6863008536317934354460) (lf 4094009373) (lf 4094009373)) (node (lf 52232775720983) (lf 8486529214475047567450) (lf 52232775720983) (lf 52232775720983)) (node (lf 991351) (lf 828753601639006240) (lf 991351) (lf 991351))) (node (node (lf 53328528744465) (lf 100064886964278) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182403) (lf 7822257251347178405932) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241869901) (lf 7010501413119470108680) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 8560081975002093977638) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 8560226090190170095654) (lf 548871)) (node (lf 8338730055520019054755) (lf 102263641784378) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 954857684774584364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338127) (lf 7674638242969750470664) (lf 6510338127) (lf 6510338127))) (node (node (lf 1269899) (lf 3424597) (lf 7969885257028256448574) (lf 1269899)) (node (lf 90673421184014633310388236) (lf 1026940568519524363) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698520779) (lf 900822185827434554) (lf 14698520779) (lf 14698520779)) (node (lf 135805726957799) (lf 882806691430170636) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 109956934729752) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941677) (lf 7674755344256643710998) (lf 1941677) (lf 1941677))) (node (node (lf 33537319477275) (lf 85771235885084) (lf 33537319477275) (lf 33537319477275)) (node (lf 17248542881) (lf 900805693153017884) (lf 17248542881) (lf 17248542881)) (node (lf 48934106505241) (lf 101166210785318) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956185305) (lf 8781623044573571514400) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1204363) (lf 3260715) (lf 972878686393663536) (lf 1204363)) (node (lf 3691372583) (lf 918844284206678088) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453641) (lf 1035922479141093420) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517664) (lf 7674728314962298044424) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112711552835717) (lf 3473755) (lf 8781587036667273412678) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 136348770959456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132458639373) (lf 9150539925943575281722) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076843046387410583718) (lf 828747003898052630) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1745053) (lf 9060483083) (lf 1745053) (lf 1745053)) (node (lf 135801968320663) (lf 1035944469373550616) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 981901273039814740) (lf 1728595) (lf 1728595)) (node (lf 7449747505) (lf 7010501423015074758682) (lf 7449747505) (lf 7449747505))) (node (node (lf 990879889489084556) (lf 918828891312324652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 8412670146501176623132) (lf 13356277955) (lf 13356277955)) (node (lf 136354006204616) (lf 6272523563778688778248) (lf 136354006204616) (lf 136354006204616)) (node (lf 17181802716) (lf 828759099465662500) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 13221568645) (lf 3309885) (lf 936853188446388286) (lf 13221568645)) (node (lf 7046832167) (lf 112159514951756) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147973) (lf 900819987475267638) (lf 128106595147973) (lf 128106595147973)) (node (lf 15504007331) (lf 6124994649384040972300) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 3424613) (lf 8781695132953935151192) (lf 1695883)) (node (lf 12819226795) (lf 1035913683047514136) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 7822338331533634011208) (lf 130306155323533) (lf 130306155323533)) (node (lf 991337) (lf 828752501456273430) (lf 991337) (lf 991337))) (node (node (lf 86871553228934) (lf 116557561364504) (lf 86871553228934) (lf 86871553228934)) (node (lf 11584825526706189451290) (lf 1117019159478976536) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12544308436063486623812) (lf 1026940568519524438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13651122103079349665842) (lf 8191291202118238208026) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10671579287) (lf 837769590141796363) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150469) (lf 9150611967044938924060) (lf 55530505150469) (lf 55530505150469)) (node (lf 121510733373595) (lf 6125039683181291503624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 7969930278730879074340) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3195211) (lf 1044943977549987910) (lf 1122313)) (node (lf 11611234467) (lf 1035944469373550603) (lf 11611234467) (lf 11611234467)) (node (lf 128107132035209) (lf 100062001283126) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062977070778040516) (lf 6272631652368769122316) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 981884780365135896) (lf 3959840787) (lf 3959840787)) (node (lf 7449731147) (lf 1117002666804428872) (lf 7449731147) (lf 7449731147)) (node (lf 16040681643) (lf 8191147084731138834454) (lf 16040681643) (lf 16040681643))) (node (node (lf 102815008792731) (lf 136348770959384) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 8043600157037493141532) (lf 4228341815) (lf 4228341815)) (node (lf 65427317907527) (lf 1117018059967332448) (lf 65427317907527) (lf 65427317907527)) (node (lf 974951) (lf 8560036935707285307424) (lf 974951) (lf 974951))) (node (node (lf 10625756950164884619280) (lf 981884783653765174) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377215173) (lf 8412553061706957799468) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510321693) (lf 8191093033839028895752) (lf 6510321693) (lf 6510321693)) (node (lf 3424531) (lf 909828290939273254) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 8560289140584953397286) (lf 548883)) (node (lf 6778298373) (lf 102261024309255) (lf 6778298373) (lf 6778298373)) (node (lf 927851487757353094) (lf 8486457131592242069548) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6376054815) (lf 882806691161735176) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932933) (lf 3359063) (lf 7674737355146901635140) (lf 42333143932933)) (node (lf 97318390292645) (lf 1117012563415990362) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 9150485882748046737466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288167) (lf 999900281742016524) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1466515) (lf 3539325) (lf 1466515) (lf 1466515)) (node (lf 11437512780695877238806) (lf 1035937872303685656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5436448785) (lf 1035940071327055948) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 8560262110191096102934) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020239958042) (lf 1035913685262712860) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17248428193) (lf 8486403079600620503068) (lf 17248428193) (lf 17248428193)) (node (lf 53332287332377) (lf 999895882152001584) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315186360) (lf 6494001601647080685604) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7969849220534656024624) (lf 1597587)) (node (lf 100617059360931) (lf 981894678989979720) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852101) (lf 9150620983040286703660) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859683) (lf 7969885227341442498568) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 3244383) (lf 8781650087062056714310) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1117018059967332363) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939107644646129676) (lf 1035930175722405946) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274597) (lf 8191048005539336503318) (lf 7047274597) (lf 7047274597))) (node (node (lf 30238247673875) (lf 94567060045848) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 125351037157400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107619411) (lf 1117009263874195540) (lf 6107619411) (lf 6107619411)) (node (lf 1657385143260479568) (lf 828755800259641370) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 4228128799) (lf 94563771711499) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 85768350122012) (lf 13624729795) (lf 13624729795)) (node (lf 16644776136) (lf 828744803935240200) (lf 16644776136) (lf 16644776136)) (node (lf 210014640521278) (lf 8191147092427720228900) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1351813) (lf 3178821) (lf 1071961177267748926) (lf 1351813)) (node (lf 7046733833) (lf 1117004865827602443) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614601) (lf 8043699250522946633782) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930162520133) (lf 7674521151578461880332) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 918828887084204056) (lf 16040583343) (lf 16040583343)) (node (lf 8117504253868195217548) (lf 8412634141893413404744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608659657) (lf 8560027923010472411158) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 18143619768329) (lf 119855827861528) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 7527046286976412385308) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295916741) (lf 126450683084886) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 6125057710773940551712) (lf 1859795) (lf 1859795))) (node (node (lf 14966579351) (lf 900819985864507403) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999920078253867210) (lf 7305631303900850290696) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 8781623046772594769956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 1044946176573243466) (lf 79791760533807327459983364)) (node (lf 12550791339) (lf 119855827861590) (lf 12550791339) (lf 12550791339)) (node (lf 8560226109437932765320) (lf 981884780768084022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1062977070777794724) (lf 7969732107153134878732) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 1116992771199516696) (lf 1466515) (lf 1466515)) (node (lf 14027448523) (lf 9150566955237920948296) (lf 14027448523) (lf 14027448523)) (node (lf 130857723052202) (lf 891813891356016662) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 120409073885339) (lf 819740903416971292) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 9150404801462079504412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 103367511405016791359471638) (lf 720652914045222924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 891813892027105312) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 1026920779659116598) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 7822320301741961707564) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832853205) (lf 828753600028393480) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 1044936279760633894) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 8560081977201117233194) (lf 1138821)) (node (lf 11611185285) (lf 1026922976333217799) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 1026915279752052780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 14967062686) (lf 972878683709308936) (lf 14967062686) (lf 14967062686))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 125351037239307) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 918836585008037946) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 8560181039900245147660) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 981896874993221656) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 8486484170782192386124) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927727) (lf 6125039693076896153626) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805813403) (lf 1116978478823964700) (lf 10805813403) (lf 10805813403)) (node (lf 140750240481440) (lf 8043699236229295472668) (lf 140750240481440) (lf 140750240481440)) (node (lf 66526963769417) (lf 936857581996605510) (lf 66526963769417) (lf 66526963769417)) (node (lf 958557) (lf 7674593222366639472676) (lf 958557) (lf 958557)))) (node (node (node (lf 872488965) (lf 3408183) (lf 8560181059691454447664) (lf 872488965)) (node (lf 1035923583015338118) (lf 1026930675532202056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 8043618185729653817398) (lf 57729259970569) (lf 57729259970569)) (node (lf 6913024067) (lf 8191291192222633558024) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 3375457) (lf 8781695125257353756746) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 774704900767711256) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 8486484160886587736122) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274569) (lf 7305631311597431685142) (lf 7047274569) (lf 7047274569))) (node (node (lf 47832447000599) (lf 100064886702104) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 1026940568519524376) (lf 16711622839) (lf 16711622839)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 909828290133966874) (lf 958563) (lf 958563))) (node (node (lf 6375596059) (lf 94567060471852) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 981870487116922908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909905947) (lf 8191029983444245594120) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 3162439) (lf 972885284000301124) (lf 73735)) (node (lf 1333122667527831560) (lf 981901273039798279) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 119311039013061) (lf 9150503894947532996662) (lf 119311039013061) (lf 119311039013061)) (node (lf 107598678076773038304280612) (lf 6051225687487578062860) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 94564442800152) (lf 401453) (lf 401453)) (node (lf 8707854109071898083468) (lf 8043735289215570313288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355080093924) (lf 7674593214670058078230) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1261056276323049494) (lf 6442647563) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 104466155389082) (lf 774704904257503260) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832804037) (lf 1117019159478976598) (lf 14832804037) (lf 14832804037)) (node (lf 991349) (lf 7969732118148251156512) (lf 991349) (lf 991349))) (node (node (lf 53328528793629) (lf 954863182198259723) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111478853827) (lf 819749696624312364) (lf 117111478853827) (lf 117111478853827)) (node (lf 999919527894007962) (lf 8781370829800298774536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 828759099599880230) (lf 3293453) (lf 3293453)))) (node (node (node (lf 109960357789828) (lf 3539277) (lf 1044949475108126800) (lf 109960357789828)) (node (lf 26941055131685) (lf 126450683002887) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1026920777310273590) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 102260353220632) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 8486529204579442917448) (lf 13893198023) (lf 13893198023)) (node (lf 893029) (lf 1044936278686892054) (lf 893029) (lf 893029))) (node (node (lf 120409073868947) (lf 918820094950866972) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 837755298369716252) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348821) (lf 972854493178429452) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 1044936279357980704) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 1035927976698888203) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 9150485875051465343020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 7969741112153366380552) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 8560199068592405823526) (lf 155653)) (node (lf 15235080355) (lf 918836587893719098) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 8412634126500250615852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338139) (lf 828759097586614280) (lf 6510338139) (lf 6510338139))) (node (node (lf 352267) (lf 3342673) (lf 1044957171689521246) (lf 352267)) (node (lf 59926403964941) (lf 136347495612427) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 9150620988537844842550) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777123) (lf 7969786150348663422988) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 1515685) (lf 1116994970222805016) (lf 1515685) (lf 1515685)) (node (lf 16040845519) (lf 954875277631717452) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 7674737329858134196246) (lf 7315497005) (lf 7315497005))) (node (node (lf 8043618172539877081226) (lf 981870489734168604) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248542905) (lf 9150422815860589019164) (lf 17248542905) (lf 17248542905)) (node (lf 66526963769431) (lf 792721503199559712) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 8560226086891635212320) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1204359) (lf 3457321) (lf 855785096081817648) (lf 1204359)) (node (lf 1368103) (lf 1116994971229945914) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8486484153190006341676) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332689952801) (lf 7969849198544423469064) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 3359067) (lf 7969930297422576746566) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 136347495694343) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 8043735281518988918842) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 8560289126291302236172) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1745043) (lf 100064618266635) (lf 1745043) (lf 1745043)) (node (lf 105015642841239) (lf 116554004594712) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912791199888) (lf 8486529206778466173004) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449976913) (lf 8560009910810986151962) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805813389) (lf 900814488306286603) (lf 10805813389) (lf 10805813389)) (node (lf 5570601027) (lf 954848888681562140) (lf 5570601027) (lf 5570601027)) (node (lf 103972048106303450790821912) (lf 1071971068376105040) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2105581) (lf 7010528450110397169700) (lf 2105581) (lf 2105581)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 882809992917844030) (lf 9463472261)) (node (lf 2617548809) (lf 954875280517398604) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 7822320307239519846454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369789603) (lf 8560289124092278980616) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 3539297) (lf 8781650092559614853200) (lf 1695889)) (node (lf 12819243183) (lf 85767678558232) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 8486529196882861523002) (lf 130306155323589) (lf 130306155323589)) (node (lf 860261) (lf 8781370837496880168982) (lf 860261) (lf 860261))) (node (node (lf 84023517546408279848181766) (lf 112159514787864) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 136347495694360) (lf 34638576050203) (lf 34638576050203)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 8191246166121964421146) (lf 811091) (lf 811091))) (node (node (lf 10805829783) (lf 1035922479140667403) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 1035913683048071196) (lf 55530505183301) (lf 55530505183301)) (node (lf 12765561280206010400794) (lf 7010456377123196321800) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3342663) (lf 936857586492899398) (lf 1237127)) (node (lf 10994520702000933650442) (lf 1026937269984591883) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595131529) (lf 8486457137089800208438) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307766132901) (lf 8191075021639542636556) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214731785) (lf 3457393) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 918834384642424856) (lf 3959873587) (lf 3959873587)) (node (lf 7449747535) (lf 981894675970048072) (lf 7449747535) (lf 7449747535)) (node (lf 16040960203) (lf 7969759134248457289750) (lf 16040960203) (lf 16040960203))) (node (node (lf 85231410240267290920763402) (lf 126453166161944) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1423171021246398492) (lf 7379517370382741323804) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 48934106488855) (lf 9150612001129799385178) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7674593220167616217120) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625473221738958618640) (lf 981884780365135879) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747322053) (lf 837764094462738476) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 855785095410728998) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 8191327237512327004198) (lf 155659)) (node (lf 1351717) (lf 102263910219834) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 8043735273822407524396) (lf 113812943986883) (lf 113812943986883)) (node (lf 6510338079) (lf 7969786148149640167432) (lf 6510338079) (lf 6510338079))) (node (node (lf 1400971) (lf 3473749) (lf 7969930293024530235454) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 1026940571136852058) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 8043681238323460374586) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 909828289194442764) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10109185075051814371347) (lf 3441021) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11437260579116744491030) (lf 981894675969933336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5436448841) (lf 981896874993303628) (lf 5436448841) (lf 5436448841)) (node (lf 15906676941) (lf 7969930271034297679894) (lf 15906676941) (lf 15906676941))) (node (node (lf 33537319477261) (lf 1026906483658555399) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416589985) (lf 8043681221830785957916) (lf 12416589985) (lf 12416589985)) (node (lf 66526426882073) (lf 999890384593862694) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 8560289137286418513952) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335435) (lf 3309867) (lf 999900284157935664) (lf 1335435)) (node (lf 6912598055) (lf 954873081225707592) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745223) (lf 1116987273641721900) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600452128) (lf 7969876220142187741192) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 112711552966797) (lf 3490139) (lf 8191327255104513048646) (lf 112711552966797)) (node (lf 1433647) (lf 1035953267681312868) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 981886979388653626) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 7010456384819777716246) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1745029) (lf 126452897726475) (lf 1745029) (lf 1745029)) (node (lf 7010591510958326464662) (lf 1117009263874179096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 116554675699796) (lf 5839167571) (lf 5839167571)) (node (lf 7315726417) (lf 828753601236353050) (lf 7315726417) (lf 7315726417))) (node (node (lf 1302559) (lf 954857684640038919) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8486457122796149047324) (lf 13624713411) (lf 13624713411)) (node (lf 14564360392) (lf 6051207670890045292552) (lf 14564360392) (lf 14564360392)) (node (lf 7449862207) (lf 7010555471708161441828) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1155205) (lf 3309887) (lf 972881985465417790) (lf 1155205)) (node (lf 7046750217) (lf 1026932874555457612) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 8412616117599299239990) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859779) (lf 828744804203675660) (lf 1859779) (lf 1859779))) (node (node (lf 1302663) (lf 3457381) (lf 8781695136252470034526) (lf 1302663)) (node (lf 16040452267) (lf 1116978477548142616) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 918844280918343752) (lf 121509793800333) (lf 121509793800333)) (node (lf 860233) (lf 7231862349700968775702) (lf 860233) (lf 860233))) (node (node (lf 100065692762246) (lf 5771558919) (lf 100065692762246) (lf 100065692762246)) (node (lf 11584834533905444192282) (lf 6715389547731715719196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12544308438262509879364) (lf 1035947767908483158) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 8560226083593100328986) (lf 2023651) (lf 2023651))) (node (node (lf 12819095707) (lf 837769595577647158) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 9150620974244193681436) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245066907) (lf 6272613635771236352008) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8560226089090658467876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1677795333) (lf 3244363) (lf 1071965575314260038) (lf 1677795333)) (node (lf 12550774955) (lf 1117009264881107028) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906121) (lf 1026920777310191670) (lf 128107668906121) (lf 128107668906121)) (node (lf 1062977070778040484) (lf 6493992581253686394892) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 100062001020952) (lf 1499315) (lf 1499315)) (node (lf 6375989319) (lf 981894676372734024) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 8560081966206000955414) (lf 15235375275) (lf 15235375275))) (node (node (lf 120407194837147) (lf 774704906874748956) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 819740900531290140) (lf 4228341791) (lf 4228341791)) (node (lf 52232641372183) (lf 1117019159478976608) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 828759099197227040) (lf 974935) (lf 974935))) (node (node (lf 10805829789) (lf 100064618610742) (lf 10805829789) (lf 10805829789)) (node (lf 125907571875973) (lf 8486340038001930223660) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 936849888703545382) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 8781650069469870669862) (lf 548899)) (node (lf 11611185315) (lf 102263641866298) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 9150539918246993887276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 105784551419033653416149022) (lf 891813890416492552) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 42334217805837) (lf 3408215) (lf 7969885260326791331908) (lf 42334217805837)) (node (lf 130304007577771) (lf 1117012562409111563) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 7822338323837052616762) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 1044936278015803404) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1728659) (lf 3359103) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503480342) (lf 1117002666804314136) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510223433) (lf 1117004865827684428) (lf 6510223433) (lf 6510223433)) (node (lf 909415) (lf 8781623039076013375510) (lf 909415) (lf 909415))) (node (node (lf 85837127663781805736280076) (lf 1035913683047514123) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104465954111648) (lf 9150485866255372320796) (lf 104465954111648) (lf 104465954111648)) (node (lf 66526426865737) (lf 118759604789336) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315055288) (lf 828753601907441700) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1597603) (lf 3506477) (lf 8560145030894435418160) (lf 1597603)) (node (lf 127005875298467) (lf 981894675969933323) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 7379535399074901999670) (lf 57729796874309) (lf 57729796874309)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 8781695123058330501190) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 1117018061242564708) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114897932) (lf 1116994970223034426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755045) (lf 8559982887014198624278) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47830433718291) (lf 94567328481304) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 126450683002904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151171) (lf 981901273442500692) (lf 5839151171) (lf 5839151171)) (node (lf 1657385143260479536) (lf 8560054946807259938842) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 6375612447) (lf 94567328825388) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1026906483659030556) (lf 14161600707) (lf 14161600707)) (node (lf 136354006204616) (lf 7305586267904576503816) (lf 136354006204616) (lf 136354006204616)) (node (lf 2105593) (lf 8560081973902582349860) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1613957) (lf 3195205) (lf 891820490707484740) (lf 1613957)) (node (lf 7046832137) (lf 1117004867103031372) (lf 7046832137) (lf 7046832137)) (node (lf 128107668906183) (lf 918834385984782390) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731139018789) (lf 7969669056758351577100) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 954857684640038936) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 8486421118188385828936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 6494001593950499291158) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 48930482233367) (lf 119852807421963) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816351084699) (lf 7822194192156302082076) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510599237829) (lf 136347495694422) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 6272631663363885400096) (lf 1859763) (lf 1859763))) (node (node (lf 14966841503) (lf 900819990360948790) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 7822239236948668891180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 999920078253867162) (lf 7969714090555602108424) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 8560289139485441769508) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79174032212100) (lf 3440973) (lf 1071967774337515594) (lf 79174032212100)) (node (lf 12550758563) (lf 9060483158) (lf 12550758563) (lf 12550758563)) (node (lf 8560262138234951729288) (lf 8412697182392592056374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 900822184887795736) (lf 12550856883) (lf 12550856883)) (node (lf 14027448519) (lf 1026930672914923592) (lf 14027448519) (lf 14027448519)) (node (lf 129757540335786) (lf 936849887629803542) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 102815008776339) (lf 837755301658050588) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 7379535384781250838556) (lf 12819325111) (lf 12819325111)) (node (lf 103367511432038939215052822) (lf 792710508083281932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 936849888300892192) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885984291) (lf 1026920777309929483) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 8043681230626878980140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853197) (lf 7010510420318724866056) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1071957877524906022) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 999900283755282474) (lf 1204357)) (node (lf 15369347237) (lf 1026922976333217803) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1035922479141011500) (lf 1646665) (lf 1646665)) (node (lf 122610177917086) (lf 999900281473581064) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 81000834017453136398098442) (lf 3178841) (lf 8560262135479863541828) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 125353654517856) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 8412634134196832010298) (lf 59928551710789) (lf 59928551710789)) (node (lf 135805726941383) (lf 7969903243938975268876) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 112156629106712) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 9150566957436944203852) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911055) (lf 6493974574551758274586) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223397517) (lf 819749699509993516) (lf 88521223397517) (lf 88521223397517)) (node (lf 140749837828256) (lf 918820092333621276) (lf 140749837828256) (lf 140749837828256)) (node (lf 53332287234073) (lf 999907976779907142) (lf 53332287234073) (lf 53332287234073)) (node (lf 893021) (lf 7969741127546529169444) (lf 893021) (lf 893021)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 7969930285327948841008) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1035937874518523976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 837769592691966006) (lf 57730333810761) (lf 57730333810761)) (node (lf 6913024035) (lf 8560226073697495678984) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187979) (lf 3408225) (lf 8191327260602071187536) (lf 1187979)) (node (lf 7449468967) (lf 837755296490422296) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 9150566947541339553850) (lf 121509793849541) (lf 121509793849541)) (node (lf 860263) (lf 7674566193072293806102) (lf 860263) (lf 860263))) (node (node (lf 47832446984211) (lf 102263641554968) (lf 47832446984211) (lf 47832446984211)) (node (lf 2039993) (lf 1035947767908483096) (lf 2039993) (lf 2039993)) (node (lf 14295916691) (lf 1026937269984690260) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 936849887898239002) (lf 958547) (lf 958547))) (node (node (lf 4228112407) (lf 94564442800139) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8412697168098940895260) (lf 1613893) (lf 1613893)) (node (lf 52232909840411) (lf 8559964864919107715080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 999900283352629284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3211591) (lf 999906881764573252) (lf 188423)) (node (lf 1400875) (lf 981901276059746388) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 954863182332723254) (lf 128107132035269) (lf 128107132035269)) (node (lf 107598678076773038304034852) (lf 6272586616372495335436) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 401425) (lf 1026915279751708696) (lf 401425) (lf 401425)) (node (lf 1695823) (lf 954873078608461896) (lf 1695823) (lf 1695823)) (node (lf 128108541542600) (lf 7969741119849947774998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1261056275853262856) (lf 9328918552) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 102816283967642) (lf 8412490002516081475612) (lf 102816283967642) (lf 102816283967642)) (node (lf 990910679573217476) (lf 1026940568519573594) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958565) (lf 8191093047033168429088) (lf 958565) (lf 958565))) (node (node (lf 53328528793625) (lf 954863185889493046) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907571876035) (lf 8412535047308448284716) (lf 125907571876035) (lf 125907571876035)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 7010555472807673069606) (lf 3326221) (lf 3326221)))) (node (node (node (lf 109960827576454) (lf 3178833) (lf 1071971072872398928) (lf 109960827576454)) (node (lf 26941055131661) (lf 126452897726550) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 1035927976699232310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 7969759128750899150860) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 981886979388424216) (lf 12550824083) (lf 12550824083)) (node (lf 14966972619) (lf 9150611991234194735176) (lf 14966972619) (lf 14966972619)) (node (lf 893005) (lf 1071957876451164182) (lf 893005) (lf 893005))) (node (node (lf 6862900449933387776138) (lf 918820095219302428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292319) (lf 8043618171436002656284) (lf 12819292319) (lf 12819292319)) (node (lf 48934106603593) (lf 999876090942701580) (lf 48934106603593) (lf 48934106603593)) (node (lf 136356019617974) (lf 1071957877122252832) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013838499) (lf 1035927979182309430) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 8191102041038283653128) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 8191237165519779430438) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 7969930279830390702118) (lf 286725)) (node (lf 12013887651) (lf 954865384644313146) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8486421102795223040044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338135) (lf 7010555456314998652936) (lf 6510338135) (lf 6510338135))) (node (node (lf 614411) (lf 3375445) (lf 1071978769453793374) (lf 614411)) (node (lf 26941055082509) (lf 136348770959446) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 7527172404258653405242) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643271) (lf 8560081960708442816524) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 12349489316) (lf 918844280247222296) (lf 12349489316) (lf 12349489316)) (node (lf 1712209) (lf 8412670172889455689804) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 7969885235038023893014) (lf 1941733) (lf 1941733))) (node (node (lf 1286173) (lf 981870490002604060) (lf 1286173) (lf 1286173)) (node (lf 12819243169) (lf 7527172387765978988572) (lf 12819243169) (lf 12819243169)) (node (lf 53332287348761) (lf 936836691275677728) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988130267224) (lf 8191327234213792120864) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1335431) (lf 3522857) (lf 891813893100847152) (lf 1335431)) (node (lf 3691307043) (lf 1116994970222805003) (lf 3691307043) (lf 3691307043)) (node (lf 48933703852103) (lf 9150566939844758159404) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332287299617) (lf 8560145008904202862600) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 95118293049477) (lf 3391835) (lf 8191291226307494019142) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 136348502524000) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132727140365) (lf 954865382027067450) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394278) (lf 6051225692985136201750) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1286277) (lf 109960223064075) (lf 1286277) (lf 1286277)) (node (lf 100617327796375) (lf 116554675683352) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912791167120) (lf 9150611993433217990732) (lf 114912791167120) (lf 114912791167120)) (node (lf 7449944145) (lf 6272631660065350516762) (lf 7449944145) (lf 7449944145))) (node (node (lf 14832378013) (lf 918828887084204039) (lf 14832378013) (lf 14832378013)) (node (lf 5033746499) (lf 8043735265026314502172) (lf 5033746499) (lf 5033746499)) (node (lf 103972048137830297584074776) (lf 999917872384557144) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2105565) (lf 7969759141945038684196) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1122437) (lf 3522875) (lf 891817192172601406) (lf 1122437)) (node (lf 7046750245) (lf 981896878281670732) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614661) (lf 900819986804178998) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892579) (lf 5682272791614206427148) (lf 1892579) (lf 1892579))) (node (node (lf 1302667) (lf 3375461) (lf 8560289168072744091736) (lf 1302667)) (node (lf 16040468655) (lf 85768349646872) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 9150611983537613340730) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032805) (lf 6125057705276382412822) (lf 8121032805) (lf 8121032805))) (node (node (lf 84023517546408279781031942) (lf 116557292929048) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455804051498) (lf 1035953265466703896) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 102762974726248130400632900) (lf 9150621005030519259220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 8560181047596826542106) (lf 811059) (lf 811059))) (node (node (lf 12819112095) (lf 1116987273641295883) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 1116978477548699676) (lf 55531042054213) (lf 55531042054213)) (node (lf 12765570287405265141786) (lf 8191047997842755108872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 7969885242734605287460) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3457353) (lf 972886383511928902) (lf 1368199)) (node (lf 11745468587) (lf 1026937272601968724) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 9150539923744552026166) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474179749) (lf 8560009903114404757516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 954863182198259736) (lf 3691405347) (lf 3691405347)) (node (lf 5302214727) (lf 109957605933128) (lf 5302214727) (lf 5302214727)) (node (lf 15906463915) (lf 828759098526138390) (lf 15906463915) (lf 15906463915))) (node (node (lf 85232590831888008332066826) (lf 136348502523928) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 7527091322972686172188) (lf 1564735) (lf 1564735)) (node (lf 52232641470535) (lf 9150621008329054142554) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 7969741125347505913888) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046200935750735069642768) (lf 981884783385329718) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840344261) (lf 8043618180232095678508) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321749) (lf 7674584199774221926408) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 882806693175001126) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 8560262118987189125158) (lf 548875)) (node (lf 6778298403) (lf 981886982408585274) (lf 6778298403) (lf 6778298403)) (node (lf 127007083520195) (lf 954857685445673004) (lf 127007083520195) (lf 127007083520195)) (node (lf 6376087639) (lf 8560081958509419560968) (lf 6376087639) (lf 6376087639))) (node (node (lf 1663115) (lf 3490133) (lf 8191327250706466537534) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 1035947767908483083) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698537163) (lf 900822186498523194) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 936849886958714892) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1237139) (lf 3473789) (lf 1237139) (lf 1237139)) (node (lf 11437512784544503578662) (lf 109957605818392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510223437) (lf 112156629188684) (lf 6510223437) (lf 6510223437)) (node (lf 15906676909) (lf 8191291199919214952470) (lf 15906676909) (lf 15906676909))) (node (node (lf 51129505521677) (lf 1026906483658555403) (lf 51129505521677) (lf 51129505521677)) (node (lf 17248493745) (lf 900805693824106524) (lf 17248493745) (lf 17248493745)) (node (lf 53332287332425) (lf 1044926380867649574) (lf 53332287332425) (lf 53332287332425)) (node (lf 136904835801273) (lf 8781695102167609573408) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1044936280431722544) (lf 1597579)) (node (lf 6912663591) (lf 954873081494143048) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964745) (lf 8486529189186280128556) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738332016672) (lf 8560172030501967134728) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 8560262136579375169606) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 1035953265466703883) (lf 3288719403) (lf 3288719403)) (node (lf 100344237589254090412032012) (lf 102261024538682) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870067985174806694) (lf 7674539171474529533974) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 116558702723204) (lf 85770966892568) (lf 116558702723204) (lf 116558702723204)) (node (lf 9076653869361651925158) (lf 119852807929880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107603027) (lf 1026937269984608340) (lf 6107603027) (lf 6107603027)) (node (lf 7315529777) (lf 8560036932408750424090) (lf 7315529777) (lf 7315529777))) (node (node (lf 2214846491) (lf 954857684640038923) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150539909450900865052) (lf 14161584323) (lf 14161584323)) (node (lf 16644776148) (lf 6272568599774962565128) (lf 16644776148) (lf 16644776148)) (node (lf 210014640652382) (lf 7305703376888051138596) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 999903583229689918) (lf 11074117765)) (node (lf 3288637449) (lf 1035940073541779532) (lf 3288637449) (lf 3288637449)) (node (lf 119311039013063) (lf 9150485880549023481910) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859747) (lf 7231799293808627335180) (lf 1859747) (lf 1859747))) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 837764092583575576) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 8043699260418551283784) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032777) (lf 7674584207470803320854) (lf 8121032777) (lf 8121032777))) (node (node (lf 100066162565254) (lf 9060401176) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911276715) (lf 6862963500321660567580) (lf 105015911276715) (lf 105015911276715)) (node (lf 12544308438262711230532) (lf 1117012562409111638) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2023635) (lf 8191327230915257237530) (lf 2023635) (lf 2023635))) (node (node (lf 14966579355) (lf 900819985864507399) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904130) (lf 6863008545114027376684) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 122610245001371) (lf 6493974564656153624584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8191327236412815376420) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1677860873) (lf 3342667) (lf 936859785516154954) (lf 1677860873)) (node (lf 102816082649251) (lf 1117009263874179083) (lf 102816082649251) (lf 102816082649251)) (node (lf 8560262142083443769540) (lf 1035927976699150390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1044961022799544484) (lf 828752500785184780) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 1026920777309929496) (lf 1532083) (lf 1532083)) (node (lf 7449731143) (lf 8412697192288196706376) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 855785094336987158) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 102814874558611) (lf 774704907143184412) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 8412535038512355262492) (lf 4228309039) (lf 4228309039)) (node (lf 103367511432038939215151174) (lf 9150621013826612281444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 8560081971703559094304) (lf 974903) (lf 974903))) (node (node (lf 10805813393) (lf 100062001020939) (lf 10805813393) (lf 10805813393)) (node (lf 125908377247941) (lf 9150422824656682041388) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820701) (lf 6272640657369000624136) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 972878685722574886) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 102261024309259) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 981879282807259180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 14967062734) (lf 909828288926007304) (lf 14967062734) (lf 14967062734))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 8560181070686570725444) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1117012563684425818) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 918836584336949306) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 1071957875780075532) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 954875276826345496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510223377) (lf 981896875395989580) (lf 6510223377) (lf 6510223377)) (node (lf 909391) (lf 8560289131788860375062) (lf 909391) (lf 909391))) (node (node (lf 10478164998020038606860) (lf 1116978478555529244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750240546992) (lf 7822338307344378200092) (lf 140750240546992) (lf 140750240546992)) (node (lf 48933972287513) (lf 130854232694894) (lf 48933972287513) (lf 48933972287513)) (node (lf 1121531562716496056) (lf 7010510435711887654948) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7674737344151785357360) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 109960223260744) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 7527109351664846848054) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778806339) (lf 8560181037701221892104) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 8191291228506517274698) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 1117019159478976523) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 981886979791339578) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274597) (lf 6125039690877872898070) (lf 7047274597) (lf 7047274597))) (node (node (lf 30238650343447) (lf 100064618266648) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515703) (lf 136347495612440) (lf 1515703) (lf 1515703)) (node (lf 5839151123) (lf 8412697198885266473044) (lf 5839151123) (lf 5839151123)) (node (lf 1657385143260282928) (lf 855785094605422618) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2080595991) (lf 981879282806915083) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1035913683047989276) (lf 15235342531) (lf 15235342531)) (node (lf 1794139) (lf 7674521149379438624776) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 855785095276511268) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 909834889216999492) (lf 13221798021)) (node (lf 1333122667527847972) (lf 116557292945492) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 119310502125705) (lf 8412634131997808754742) (lf 119310502125705) (lf 119310502125705)) (node (lf 59930162274341) (lf 8191029985643268849676) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 94563771711512) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 9150503904843137646664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899593) (lf 828753600967917590) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 48929945346057) (lf 119856096296984) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454634) (lf 774704903586414620) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832836821) (lf 1035953265466703958) (lf 14832836821) (lf 14832836821)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104918) (lf 918834388870463542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943860034904068) (lf 819749695953223724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 999920078253801626) (lf 8191075019440519381000) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 6494019617145101828134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900799099506311300) (lf 3457357) (lf 972891881070067792) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 9328918614) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443769480) (lf 8486484158687564480566) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 918836583665713176) (lf 12282388643) (lf 12282388643)) (node (lf 14966989007) (lf 1035937872303882312) (lf 14966989007) (lf 14966989007)) (node (lf 130857051963562) (lf 972878684648833046) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 120407194820755) (lf 837755301926486044) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 7527109337371195686940) (lf 12819325103) (lf 12819325103)) (node (lf 103367511432038389123694614) (lf 101164465954828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 972878685319921696) (lf 16712130791) (lf 16712130791))) (node (node (lf 2886000675) (lf 1026920779927552054) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 900814489917128748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853149) (lf 7305658325498614562824) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 7969849215037097885734) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1044936280029069354) (lf 1335429)) (node (lf 125905692565637) (lf 1026922978950807610) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1116987273641639980) (lf 44535120453701) (lf 44535120453701)) (node (lf 14966964382) (lf 1044936277747367944) (lf 14966964382) (lf 14966964382))) (node (node (lf 112709673787525) (lf 3227993) (lf 7674755370644922777670) (lf 112709673787525)) (node (lf 130304007577741) (lf 126452897726560) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 8486421110491804434490) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 8191291194421656813580) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 1026932871938015256) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912791199944) (lf 1026932871938179148) (lf 114912791199944) (lf 114912791199944)) (node (lf 16040911023) (lf 828750302701420570) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682651) (lf 837764098019508268) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 8412634117704157593628) (lf 1597507) (lf 1597507)) (node (lf 66526963769369) (lf 936859781019861066) (lf 66526963769369) (lf 66526963769369)) (node (lf 892989) (lf 8191102056431446442020) (lf 892989) (lf 892989)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 8191327243009885143088) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1035937872303685643) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 8412553067204515938358) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504023779) (lf 8191327221019652587528) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3440993) (lf 8560262142076933308496) (lf 1187975)) (node (lf 7449600047) (lf 900805692213133336) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 1026922976333529146) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032807) (lf 7969714098252183502870) (lf 8121032807) (lf 8121032807))) (node (node (lf 47832447049751) (lf 102263909990424) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1117012562409111576) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 1035944469373648980) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 999900282681540634) (lf 974947) (lf 974947))) (node (node (lf 6375596055) (lf 94567328907308) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 8486484144393913319452) (lf 55530505150531) (lf 55530505150531)) (node (lf 12765570287955625001034) (lf 8781325793804024987656) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3449251) (lf 1044936279626416164) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3227975) (lf 1044942878038360132) (lf 319495)) (node (lf 32438613270563) (lf 981901276328181844) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455598217) (lf 8043735279319965663286) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474425541) (lf 6493947545257412608012) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1035922479140667416) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 8412670170690432434248) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093896) (lf 8191102048734865047574) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1261056276323049480) (lf 125353386082328) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4094124077) (lf 8486276978811053899804) (lf 4094124077) (lf 4094124077)) (node (lf 48934106587207) (lf 1035947767908532314) (lf 48934106587207) (lf 48934106587207)) (node (lf 958549) (lf 8560027928508030550048) (lf 958549) (lf 958549))) (node (node (lf 53328528777241) (lf 100064618528822) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 9150404810258172526636) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321755) (lf 6493992579054663139336) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138699) (lf 3211601) (lf 999917876880851032) (lf 1138699)) (node (lf 33538124898341) (lf 126450683002891) (lf 33538124898341) (lf 33538124898341)) (node (lf 12175202411205714526218) (lf 1116992771199860790) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108203214782563847118798918) (lf 8560054939110678544396) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 12416606373) (lf 102261024309272) (lf 12416606373) (lf 12416606373)) (node (lf 16040714443) (lf 9150620998433449492552) (lf 16040714443) (lf 16040714443)) (node (lf 892973) (lf 8191210135125922136086) (lf 892973) (lf 892973))) (node (node (lf 8043492070650799079562) (lf 954848888546885643) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 837755299040804892) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526426882133) (lf 936831193717538838) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7969885240535582031904) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 1116992772206690358) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 918828887755554860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 995415378645057692) (lf 8560036922513145774088) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p41282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x305a437c84f10dd49063e987fb92061fea91fc08101c20a1c0208096a473022c0e79238a38b018c8e2523d838a0362414c1f904451f96414826481771f9405d4075808a018c03a511d8092447291dc049228548e608184f701b148de8e6809aa46b01948e2523386d62bd2918c85b0f91486602d80870f7a48623f0c0bb10d61f82917c75b21c548b642e886b920a21aa915c08d05820362914c0ff03e1470605d91c10285489e03382c301b1489621b8518a4471f340f55221818a035c171521f92321eba90ec03b0135486626f805b074e486290dc05b243310ac2035217a39a025a3f4c7e9017548562ac85b4a427016c0a98142a4230304907c0d305c51f7e3ef80ba91db242c476874aa35f02ec8d781eaa367005c05d91b30f7120b645b882c90cb01940e9814a82cb06e4041816490af23cc42b4801909e21920b2c37302ca213445b8800a39b473405d520d8fc202ea8dac345017646d40b2510d8176146488687dea417016c06e809700e6482618e87d6a40f177c29986030b81466e033919a84c302141305205a3da480e12b9201904a23f28f6c75b23d947fe48c88439216210a8fec7f1102520ae46e882aa32f018c0239196a3cf018c8f351fb866e0cc28fcc885109e1f723edc82d116e1f6a8e8c08901ea0a6c8e851f7858608e28fac78323e71e8c47b890b121120964738824a3e3030406691c48f0b1d6c29785990bc21e123e1c7c3111d466e161919aa3df14a431551ed8ec61e0a8f5c919114f242c45348f991f623e23f3c7e7017547a644d88c3123d22264858888a3cf03ec8e251e58eda181c3d951e3839a0dfa8f0c6b521dd477e172836b069146f607991bca3bb13e406c51a38182031c8d151db84c620a605d91b3105145060249140903b23cc40e47cd90260c7647987cc829f01940a7414980ca074418e814880eb03c403a51d982a607920a3c05d017647040a34841922e21028ebc0d506fd01de02380768fab24143ea50f38e961e8c87988eaa3ab1ecc48ac7a321e624528e9d0dd118d207e32d874b103e231a8e8c04f015d206e40d91cf920a20a28e6c7df12061f4a3dec86501761ef43f447e38fc602ea8e5c3a1239302ec20387e310bf23cc42f51c7820e46fa88bc049222d47160238074a387470405d51bfa37e02ea3f8c8f30fe147063f888f30fc546fe3f287f3028146f604481a523451fb648187eca34b02ec8d287c8a37723743ff51b990b6203a8dbc1b702811ff648287fc90b7240c42d51b58ffa46ce48287e0a36303ac0f280bb235f46944074181811606020a4c10f029146b63f689030f91207e48b88ea8f771eec40f51ab81da07928d4c0f505c5469e231807a830b022c08b8184a34b240c3ef51a3809a02ba8d0c0c1233f030c1bf519d80ce0b3c8cdc1f9047101ee031807a91cb019c16781f904751f063e088e4a3331d8c3d890df0f0144160259104a32f03e403a519581160612871c76321c5464e1f2883f8bf215723e2c7c5107d464610182050eb1457e2fe915e8f0b152444787850f871f0c47f518f8bd6077c315518d8146136a8c5c16303251f1e47a87c7122a46263b187b2a2e71e8c3169173121146163bc9184a30f1de43da918586761e528c1d12b006d4606315875f0a5a22fc4458548a2ff07ec0278222a2fb1dbc3d94839922e20e28bdc0d70c3d45e61179006a2ef18a48bac88922e7242c45e51718eb61e128b7c5150c5145b62fa87aaa2d714b48ae48ef82760c42452c8ef0e952026404888b91f6222a402c8a5122e20128b4c10107391fde3e187f6a2cf014c1114845915a230c4225165910e458e48b88a48f7f1efc41e8310a2c3221c449c9171125457e0f780a3035545763ba858722b704ec2b85159859609da8abc5f90e1a0fbc26851558e12454e2fa848b09a145463d78733122a245c46f514f8f024536314852991f223ec45f451f8a3e0314294514b8cd61ea42ae51498ebe15f42968546a28f007401983f6a28b07f40fd835ca287018c07d8074a283018c236807aa2130ecc884513fa27e38e42148e32a27f10f471e842d1c6144f606080c50c3944ee28081d30c3144e606280d503e110f621e84271c6d104e034841280ef018c07c8076a26f0024002800109c2109c2b28405028644d643087f391ba1fca343c6870d221d62899c2ef060d44c606580d1006d44be3ae865d225b1e8c46588fb121944ae0fe81ff0eb144a603484fb0825449e28280d8a24b04542a1512383921862890c7b50f31447e3bb8796a23b03e488dc06300e94466087812ea22f018c2358078a22b13dc29351138dc21b743bb8758a223018c2328078a21f146442d910d920621f2885c2c70e41442604784fb0925440e0e481f08c37023c1d691028c2f186c06a8616a1ff13d487f5107839213dc30e510580c603f422f8076a20712dc2798492a20313d42298412a1ff114c29350fd8442086401b50fb8ed2167c3c250f98bfa1eaa87bc5bf21eb1e8c45290f3922e241a878c20104ed43be3ad87830cb643b647b88c992162322875c28921d31e8c41988e7121d439e3ab874f0396073419850e58bbe1702871c78321c31ec486fc8f521bb245c48a50db8eb61d9c2c68784a1b31d6c3b48784a1af14ec29e8036a1ab08041648240a1a7177c30190d18a6616fa867c6fd0bd212b23c0c75b0f01) (ReplayFast.packedGroup 6 0x26540ef8962a63f05cc2ea531983221d8c4b1859f0c6214a48b841918322167c4b1530787d6452a0c8d30714d61d8c98f878111ee23fc460819126324c8a0c8d30714d6201c04180810c4a0644991c12b13294c7e986931ea643191401b531f8ec645c447a90dd263b1c9c3d7531b8c0a170a983c59126264c1c5475319a31e258a98bc88f262b23fc8b853138106021c2e2852f262322a4987c88b0a914c1e2c88763260e141c444854f077a143c8aa8a50a61b181c53f530b8b224c263b19170a60f23dc8b85305917a22fc444930391f215243a09170a603143c97fc6fd09614bf63228643006d4bee2838628a5f316442a452f78a72174a2e2c5e10b894bd647c90d8a5e709b437852f1a5c62942977d1f30f014bb61368356a5d70d8c4e292e984da4b9e1778356a5c7021c04092e2a5cb084414752e38a1e12c2970d20725ba22a296fc1d907314b7647c9170a5b70b941b5834c8b8b14bc2e252d985960d4c8f152d7810e13ac3ef52d5811203cc06c52d38bfa457c06c808903554b462fa85d8a59f0eac22484129dff01440584eb39d6606dc77f4eb39d663ab40df8f409d6706f40dc81c11d653bfe0dd81b91dfd4b363ea885c909b191c377437385621f9c4268372a597038424f804301354b2601f8425080e4b1e9188072a58b011405852c38396045c0be52c18e22136295fc2c505c5499604b926503cd4af608e82ef02f94aee07d91118096444295cc1110386066c0be47db856a07dc3ed52b781c6010c252809aa4bf1c1c92f52b582fa060408f85d2a56711a403e52b1821e4abe0e8814aa55b075430f52ab82060b8a926c64f24994aa627b861ea16f42dc27184ed213d42de85b84e121414a9e0198113022a106c34bc6970d3a1d62952c10f029546f61c680ff237a0694026829f053602c493785f9253521960878864a5470edc1da8758a53f46f4026829f253d4a8604282b70fca1fa400a8801080946d604282b723691f9604282b7068a1f9294fc1a925354a761d883f6a5370e4c3d55299889e106294bc52f0b7d4a561768306a527115c03c52918a02106a947c44b08294a360c481e4a517138c3ef5289807610dc252928780e64a169048098a507074c0a85281871e1eaa93fc7090de949f600d911aa4f719043355279858e0b8a91ec065247949de02680aea4eb0e243d552738bf21eaa938c37901b1449e0ea9126a4df04bc0898306a4db1c84935c6470de949a63138518a4cf0e84202525183a2019492852658faa2042931c3b107f549862829224a24f0b4c893525f8c821bd292ec6470d55496e2528098a4b313d420952578c4e079a290c68d0835132627a8520835303dc0d484c90161495642088eaa46f00d41fc51fd8c46158c0f391fd028548961698720a43b0eac20d521b85de0d7290cc0492235484e1d08406a41713d420d513f8e160a92867c6fb113d245e38487aa92271c3487c49118cce0fea487c1d1029d1f6e04b87db04c50ec61d883af0eb10a8602782a1099e02ca486c1bb0fbd242e29f85d89213241c4608628920b21e448343358f1e1b7a196c32d0ea20cd2481c081246d23ee273921891e703a491248f18102482a473c6b1227d23760d8921291b3138490d48d78102487221ec43f087901ce02d80728137020404d4263810a098a0b3c08302cd05a60418168880f018420340978102025a23fc08708fd1016030840488170184205440980c21022118c05f0461050e02e8142828b01740a2414180ba050223ec08708f902660408098813b020404e48d38a1e433a2a5c75f0a95153e3af854e8a9b1d7c2a645498ebe1522132c08504c9120604384808f071d6c3c147878eb61e1a2a3c75f0a8d19763ae865c8cb31d7432c465b8eba196a452c8fb1149043647d810c919723ec46b489791f6225a41ec8fb1079208e47d8822918723ec465489f921623c2439c90b10e520c64858830900f242c403486991e6227a3efc9030fbd1ede48187b690a3240c434484790a2211a41bc851106d209e4288826901b214440647f990a21fe2460c8c3118122b646188ac9137230c44d488f9186223a43cc8c310f1202e461880a919b239c46c487791ce21da433c8e710cd22e647388cc8fd7245c3f548b7922e234a427c84f1171228e42788a2910b213c4424859909e21623dcc8b70f7122d646e88b491432374450481591ba205200bc905002d215648288548f47244c3d1490792221e8a478c9090f4523ae48387a29097243c3d14849921a1e8a3a5c8f10e951fae475874a86cb21241b247b990960d92086c7eb0219005e3dc80168f6f1edc00b51b7820e01748db51f780ce47da8acc08d22b144060349100a1ff03f487f525382024452249c08f092502de04480b681670224059423980ce08e2120c067048108f6033823c8477019c11d423f80ce08fa13bc08d04ed43c604690f0882b01a420a415180ca054203ec06300f902c604480b0815f022405740b5811202d20a5c065029501e6031807882ff022c0bf417d811605f20c1c08b0305105e0348416883301a420c5129876644a288bc0fd222d435603390d4a4a30b4c8ee524f82b2079a0a6c0650299493632680369067239c419524b80ca043c0a652498e220a92923c71109a1106e034841a90571c2c15347ff90561ffa426c8b71099491661092438c0e)) (q (ReplayFast.packedGroup 6 0x1f7a9c2c2551fe54e0e31186271c754e061928150a6ff07349bec35302f94dee3b587b0a6f303fc9bbc1c901b14dd62818418a6e70b04149937183f609da9b7c033266a435c097536d8df629429b5c6c10cba43b43c15369a6a60364045835ca6cf1cd49b2c7c111f94b1e96384048e8747ac2e0431584923b72186c30d0e860c529b1c03b093602629b0c5bd08f94d7e4608906a6a7023416580d8a6a344249a7c7090de14d0e16782388997132c29251c180ba47029a0c057006d4cd632493278ef61d62991c2e10e22029415341f5855e07d413d8262a61b13bc33b8406a5e3035c062823b003e01e2975c1cb022e054225fc4fb097d470e0d891c302894b7e07a80b2a3030e640d387aaa2df0dd417a83569d630dac86c90df0f653a76162837e956f1c5435e8734955f1e8451f8607110e2a8686e87ae951f1e8430384af14fe0d9c96f4a7f8f4215ec8c04a6b83b218aa528c6350cb528fe296857b0a91288634089c5916e231a257c52d095d2656464865a903f18d440f49638f4215ec496c60723ca242e31588359182247a257c57b23ca15241ffc88b12350a36088817c83230644146899506c624b438589c4832328840c8880b01020a344ca8083032d0646510890b07fe29ac3af8191125a241a0c8c3ff14d6242c4b184af03221bec37e8aaf14a219041f3866a8323064455b86d71069258e3cf8a21051a265404180810af229fc2968197101215221ffca21051a2654041808107fe1e7c51f8579154229fc4b1860703be463c0ca8807117928fe1ff8a3f0bf21bf45284a3f947e20d637d8aae87ff242c510892d120e242c41a83fe94430a3499a899487ff24b404080850eba1d7c5578a6b0c820ffc106821d051e27121ffc191156e19b433886d70ab20ffa496c28d132a064455b892d00fe0d8c1b089c514420cf497582ef04da0c1c1bc835d00a60854088803702fe193424886f492170a344ca86f90e0e1c245578a510eba17c4483870b06c62712146caa1121612bc1468a8f03222adc04180870bbe4c6c45588771d3a3ac455786d70c8219ac1de83e711a62942758c28d151e177c0438083263622ac43b8e9d025629ac04093530bfa294438093429d3b1be438492f0947f12bc0c88ab70e0e0fac36b89fb8aba1d4c335490b851a2a3c0c88ab70106021c2bc87b51542177c302931b115222b44538897123e22f431581d914fe258c29991e522ba0d9c4fd833b07310a360c88ab70bee0a349ae48af8a72464a146ce9d0e160a32419c5390ab90a362fb8191156e24b403f89c5051a0d7c510833d0242049c0b982ef22660d740fd86e7121600da146c75d0df21c24528828d106e20cc3d1428d938a1e9437c8191156e020c0408085051e0a3410682d5067a0c1c1ce839722660bc40d2819b22b23972419c5ed264d142e07b8524895f28fc55084af14d6179c2c7850b117a22242a4852d14fd142e55084af14d6179c51f858f0a2a4c3431444bf87661052257ca3f095e2a8428a87a707fe157429c9341151e29fc45385df0c0a160c99244af947e020c0438081154212fc2ee84af14d617e42fd85f314a22654547850b263622ac4578877101a12c43cf8196897f0ffc0c88ab7097e27144198a6b0aba1d3c3c887ab0e1e1b72419caa1097e27141ff8a3f0b1e1eac388870f14a2147c55783c50a1a426225fc4bf07fe3ac45358833269d3ac625f8aa1147e1bfc9a893229d3b1c1c55744bf954228fc0c88ab701060d8c1af935f132a28845358121230e12fc2c7896313f62a3c0b98a7f029a04ec758487b8e161eaa419c55d268222ac419887a897f020c043916f0b890ffe51f83ff1d3a29ac2578191156e021c04087b512c61eac2cb84bea6471d7c2f3858f25cb4d542a74e9d83222adc2ad89178f6a245a43dc7030102021497243ff94a20ffc43d85f1264521ee52883ff0dfa156c1de8087010212cc43d880d1d3a271438593529d3b020c0408e9d26bf0d8c99153538f5606443da8ab69d3b065c99143ff94a20ef451f8087010229ac2f693530dfa12ca1fac3f500420ffa267c84b0f821ce225fc4bf099e3a729aec7b50f554d6e02884c126b30eb41fb53578eaa19c29aac88f120d4d4e43a888b229229fa8b7c4af22de4d461e3934f955e4d3638387aaa2df178429788a91116151c2cb8962895f2a842ee8083010e02042c7916f0b8a2a3c2fa8a510a160f0c25788751116153a8b7c5dd010e0204455887722de2a3c2fa8a510a160f0c257516f914e22f42c785dd0c0a45ba9a5c6052693177c315534782e6486a9a2c889119219643a28546a6870f2425953418106021c2958539151e29fc2e3c60f0b8d4cee2fa87630c82122c2e9933b0ddd4cfe10e866ca67b1b2c8f6533b8e2618043d753378ea619b43358057075e0fda0c8c191266e29ac2f38aa0a66f04ac99b8994a6730fbc338533783224cd62f58aa0a6670bbc998c26d06b94cb630085d4a64f04ac53553198d821e0a0c8c19115414c2e32086eea60b0d9c1ac4191a63229ac2c8930503224c645358591264e4c4c5478087010218a4300930b11ee201c4218873111215243a4932d0f3e12c4528932f8bea122c2e9532d81060204042819706962654510932b8bee4c7a985d319261629aa994c80b120d4c9e295854914fe22243039325917a18a298cd3190256) (q (ReplayFast.packedGroup 6 0x4ea44b9812b274e27742f38907111e230449d85e70112022c4be81d9035617dc4ab497d8bce023c04486310c5618044dc85fd0bee275c4f5852f12fa151a4dcc5e7011e022c2eb89579e5227aa49fc2a31372255c4ee8ea713d6058c0c380c7017a022c49f893a92af26e42f5893506be1d6c15189c30e06227c47b895721b2161452c4957854624d44dc875b0bd60d7c4e18703113e23dc87d87a3108e0b94753836b0692058c4ab4a0d8e421bda4e1c08f011a497c06580c70116299c7538a8d0c3a058c3028f3e937317ac49a835f0eb6023c0468591136226e43b4917111ee23d444f90dd0df21c0c3798e71137f1c4c3d849b9a7523e5a4d8c08f011a497a4d5c89f11ee1e1a4b7c35f0eb623fc48390d9275124d64ce8935136228344b785ef06c20b943b489bf0eb6023c046859122e223dc44f86f9138626ac4dc88ed0c661bd24dcc08f011614ac29792d1137128363b48dcd137d26d6444854892fb129424b8e8c926b267415193a31d4e26e40458935025625bc0b18eab027626d249fc1f103be3c7a151c33d054625f449f8a0d133a378c4b78e0106c226fc3b480cb017a023c04485eb1b8a1be44e189ab09b2135c72e89b10b2237ba72ec3e50a4d38064b783610ed21d6c2ee8e0113623a9c2fc89b91356058c4e18e038f46211c8ef49c3811e02344e14e019c02166449a4e018bba37be98b8935150e26d26f1c99d0ed204ac4df89b11b9b179c2c8917111ee23fc44488c11bc6076431589350c0237342f3808f0116175c79489b89bc7022404581ab1b9b17dc79089b893871c0492f89c29b8b1d6c44f88f721f624d26e0c763277528363858089011a0c1415449778112023438793b6927f0cf415189cd12fa267c50c8dc512ee39547538a110bca02240468dc111fe2304182893f0552077c2cf87110c62143c502497d867a0a8c4be89cd1b9a28646e0812b11ee282444485e7147e28326e6cdaf0eb625dc1b18a190bd647cc6e0d0d90b0a28326d7c08f011a1c0c92f8a1e9b5715fc72f497d867a0a8c9d18de312fa0c146d58e6b0116023479380c9005a08e41c0838d1b8136ae064802d047209e405e808d1cba3b246d58def049e0b8c7eb4dab811202341228e011b5e36ac1c0838d1c063734185818912e53b2605e927c9cbb09e406480bd011202340458f311cb93a0e3ad836b21c539c61b589f692fb032413c80bd05c625f272dc7a3101a065a4bec97d0f4e03240638e5b1ea939b63b4876513f9397e96e88489cb702241c18e5b068a397c1828e709c0309141218e009cbf0a0413d8e8292fb4e8c19e82a31bc60c144be8e5e9cd7023416d8fa29b833b24735897292fb09e406480bd05c63eb44be87691b8225ca4bec08f011a497c06580c91cda25f438493b292fb25f40b18a469cdb1c149df8e6d15193eb606580c7011e022c30f85d69cbf3eb49d08e5b9cbe0c1472d4fad819209e405e8089011a022c72e83051e4e3cc614382e31e61397e044808b050209ec72f4e719ce209f47d653bb8eb64eea9e0c2e307353d561bf839a9cd702240468e6b03123d52736c089277e261c04a82db042239b29dfc35f0eb6178c9ddd1f31e554e8613c93a09e571b2c3c14de3817a006c88d80c9005a08e41af80cb018e008c0458f2b128a17f49698305071a0e0c1c8812b0f561be438693bb1f2e27c46f18a9ca7770324016823913ba299c6f1c2111bc53e5e2f38f96a607212497ac8f926113cae795870506be1d6c0958f911f2e25744f885991f4b4bd44244f978eb616444838849111e4c0a7c8c75b1296277453191f321f53cae2f685e90256298a4a2c35f0eb625144eb8a4b21f623e452688490bce04ac5224a4d811e02343818a4c9bc7023472d8ec9068a3e5c6f182491f593b267d28ec906163e42794c5931e4314bc2a44ea7811e022c2f98ea69b83058c4f548ef8eea23ba543c52d0b021522151d3a314523704151899b02c62a5c54385f31ca92a1e51493a31b820a8c4cd8163152e280c047808b0bae176454386010a5614e4538896b1e3b17bc3ba813b0b023b962b891610a913956015801b025d0a8e1828a0305462724095896b155629c42c98089011a2a1c2d7813b1caa3b441408ee49cb70224046808b1cb63c9c13e8f289d4f14e42ec4dc5860a0a8e044808d01160a8c154838d0f5206aa6e0c3052776371405e808900360234045896b22363c8472d8f2b1d4e3c9c6e0827d07020e0c0a98f1c9e43023c04682111d5b497c55a4dc5940627241b580bd0112006c046808b12d620ac1c0838d1d5a446c79081531b891a163428758a77b212c3e08732a7770dac50153b9909622e432c53b7843a0aa2480c31112021e0a9dac0cb0192023c04693b3a4da1bca48ac9150f61293692f8a4ca75f1da49d747bf8f7e246a9d8c29d05c54ebe188917112031f14480525582c649541a453a9811e023438193a8a75b149c26b53ab8c0a1702904c03b00e6482446b53a9a4be27da9d3c9dd0b2227c29d2c7c30a914e8e01580c702a12296452891aa743032405e82e2a73f1f04425530fa61e21229ced3550a8d4bbe3ad92eea7370b24100823aa73301440595397840e08243ac5395914e22f43155393810a0abc3f3539183f208ea9c7c61f018214929c6d22d09014e2e0818524a51f0eac9475389820e47029c3c08709d2) (ReplayFast.packedGroup 6 0x405606880cf00d2019c33a87212162404c8018677202942c686690b10cf242ca866c67b0cfa4332862c78f08ce41e2317c0d1019e033431793a70cea4efc23387210c3e1c5486253bf8c5e0334068861f0f1e4ede7cb9078a75341a433e9086a74f18bc3c780d1019a02fc4b086d50a4e187c83c53a380d2019c92ec77724b94c7e03490688c5f15e406880cf019a256419e93a1126e1ed44e6874f0ea2253c30f862f06ce0dfc8be891f118218a42ee85df0bd6254c98f892e8c5f256406680bf209e0dac49e8359073205840ec81f10c5e05cc45e8953114e481a9d0c77913993e8e7d1915ca6b308bc4b053579b96092c6e75317849a09547b052d38bee1eaa8b0c57122c2151a93ec06700c649f49698f9b9f3609346f352d380ce018c12382531bf149f603380631c7a402c1228fcca4d701a403280631de638540a98f72a41709241228faaa3e727441178a3ca34f1c3c10e9357060d43ce033806505da0cca871c06500c63bd470c81531ee9405e1228e3c9f7301a40318e15048a3ee27ebc06900c638547d2c249204d3e8e44988ba9f2f034405f85269f2311b403e4f558f9e21842158405001201ca798c7530eae082a793c1cb029501e61d084210809011602280789e3f012c8d344158a061052781c6470ded3b267b782491ed53ab61d684929ce30acc07087e28b9b17348ca4e6da32208e2735c05d037e1f9a730c0bf017a0eb402a80369cbb0ad41184e4f80aa0fe41fe855908ed38060d0828c80f303c403c4def91ee232432c4de38eca1e026e6c475241611e26e2c04700f536be2d491929563071c9a94aab8df6179c2c786c3078e4d12257c5e7095d287e0d5804d0165282624584d893fb18fc6e249f78cda19ac02b935893bb1e9c3d2848509ad275e2ef86050b7d24162f4890511a5275638880ad054d26761ee83ed006d259602880b691b7023c046926a878b0a8c011899d143e1ed446d89fd12ca27dc50486350df60224046936d0cb208341548711060e275c3a883c507921e544ea85a913b92826011899d143e236c4b289f70df628243da88c911c20a8c06480c706fe2a8e1cb8a9d85aa1cd24b2c9770045236e9d182a311b62594064899f018e02340458a8102763b8c755834506fe3bba511cdf31fce10947f448db804626741178773011e0224046870b0dea0a9c15486f30c660b5410687130d02236c4138256943f008c50f89770db5287e5118e6d133a008c50f878311ee23240478089011a497c38586f515620aa431986fb041a196a50fc99d019200b411c80230546023c0468a1f24be2a7437d89f6953b28240478089011a497c38589f7054e0aa416a820d0e6a4db452fc8c311c52826047808d0e262822511c99d019200b411c82a31572280c50fc22f1fe5282638586f2933b28244cf82a30196032406386bd13fa2a041bf861f1546181c4ce4a09811e023450487770d961b147564a098d960a8c35889cd00461b144bb8ab4933f0a8c4cf86b10d7a1b2c5118a2913c71ddc4e6c7b50f25267e4cf820d00462734047808d12ee287c37d870b0de61bd438986330c8e196c51188c70ee608bc45b8680933f008c044808d0e160aa2011c02313c628a415189cd0ed23cac504875b133e36bc47b889f133e032405e8089011a0b8c16d8e810506405a504ca190bce177c5048ea7142127c64498570850b17bc54340238046278c151828514be3a9c54b89c913e22954044808b012a058c7304a5f819602f404780890bf21c2426c8e5d09ad27c6095899a850b008c4f189c906be2aac14282e514e21d7c2f389f114be1bfc54e4dc58da619aa54ec08f011a1c2437a86330c8e43cc3b98ab894bf023c045852b0a5e4b4454b49f1819602f429289f094b319b43aa830693e30a8c01189e313e22aaa526c75f21d127c652a8a71011e00bc00d808d0a1e497c55a83fd079241624f5c2110cb9278e3da82a30192031c05e837f05c60e5a4e1c08f011617dc2eb49b99372394c24b8e4e9373126c24f8f02933b0dac8274991874e46ca4c0c13b1df125ce2878908850b26744f8828513d63a9c4ee89e327520d7c49ac5e712631d7c4984285850a25cc095893492df4d7c315493593e2177c4ce93a906be27743af89e312634d5451f428582c627c42ef85b7133a4ea41af80cb018e022c30c89e3240e180c4568d83120d008e01189f127460a8c49a8023126225bc753898b15121d6c0648089011a00b404585e502c60b941af8f331cc23aac14287a3108e0d2418582391e5925f6171839c92df008c4988e5492af43743d8494b8cb224fe3a2854c926304ac53189f105ca1da43ad895d0b3224c43d485dd0bfa17dc5258a890a5e023c046925f0dea2a7431983c90e971d2c49dc88f0a8d24c6531895d13e21da47d687851511008e49a82a3127e24ec0118ea706be1d6c047808d0256261c49885df21f623dc44f870324be2642011c2a312761d6c047808b12ae008c2ee85e70bbe252c52f90fb0bae176447a8a590c0214ac449915c80470d7c011897d0b2225ba4bec08f011a3e44381925f14cd25be0ec835f0eb6023c044896f118218c428390d911ee227c37c8705149a25162fe84d680470d7c06580c9018e008c04592d3128a1c147cb8f9092af0a8c49d89810bce16441af875b011e023492f89910e063e9249dc35f0eb6)))) (q (q (ReplayFast.packedGroup 6 0xfec38683f69f8b0fec1fb870d1c1527e6291870d0dc11ab64fc86ac954310742d946ad8d5a107406880cd154210ac30f93be95430344066806323e6187c71f4a498f022a8447a46ada7a63f143568135154e1b24524806900c638dc20e86e0949301a40318aa7083a38543648e3701a202fc2938e310a1a29243869001860a4d627e2c6ad00d2018c7e28507242a15647e391f3200148562838135154e01a40318a610b2a48548008fc6a42b107490a4fc5826a29a47e251f38d5a04d49e84fc5883a01a4033806320ca3ffc71892151f89400671990671f8b0c141228fc49f8f01a4033900123e63ffa7e2cfc7087e3f129ead3d5087e110485753d5a14a110c85453d38d5a01c44ac51c38312470a9e8c9590b422a9a9e3c1550aca253a9e1c86110be1fcc3f1800d028529a620e8f968d5b1ab428a841d01a202fc034806314d2149c7184de7884638aa534d3c30a2a1ab4534841d01a202fc0318527060a379a9e1c0d1017e107403186ad0a2a149c70c4a698d5a107406880bf0a4e29a27e1c63f0cd9382e012801921f204ba534c515026a018c7058a691c71382e0318515041a107409a92151c56108c71e8fc31c163fec9acc6e10dbe18fc3384ffb819e02fc370870f05c53f0e0318067048637e2356c515083a1ab47e19359084a04d490a80d1017e019c29382451ff54d6606880bf00d2019c29382451ffd3f0e20e93590a2a3f0c212830501a202fc03485271f893f0e356841d026a485428a8fc3060a4d627e1c0d1017e149c7e152d7a5ae1f229d1c6350cb11ab6356842f26b2145420e80d1017e019c2939007060a09147e546ad826a29a428a841d01a202fc034852721491aa6356874d0d513c6e0d88f1aa6b314549d18515083a034405f935900d2145420e80d1017e10bc2939064a747107409a80690b6a15647cb9240a7133bc40a98f70a6b3149c83b531f8c3e4172920d065084a4162488c029003224428e1c081007602643eb87d30fe21f7c1158140a19b1c4c80ac7630f5d38d624586ee955b0c2c15d91c294d3166c2ce8966949f173c30e49f9883a27e251ec711015a136a4fcc1350b6527ce1d3847c93d706dc9c447938be61eaa114c06900c638542148e1e826b0cf409a87b504521e4c3bb90cd12c24c7c03390151fe1264e01f807307a621543e5462f8e0627aa114c1351c6a18bc28380d1019a019c4ac82290daa1184287894313263fc48aa8618932704d49e6935884534f0c4a04135a79a38d451e878f0c5e04d41148993085610dc034855920a9264e71a81350b5228f43c789d1146204ec0958a37019a02fc03281f112f224960ef8eb8845b04ac0f842299c6a04d42d48a3d045227441168a30845338d451e878f0c5e1454114422d827638d43c7806500c636ca114c9ed149e29d209aca3d14d2264c71a85ad0c5e2ab471a878f0daa11849db93c7274e145c28489f3149e24944fc822d0452019403180591b66384c09c8135079a0f048d94a4f80ca018c09d8db2932718bc51e8a69155a38d43c786b10f6a15e42d686d5276e4f1c9d3850f0a5a27cc12482450df6264c4fc877126da231c464889311c215bc33e8734932714b406780bf00ca04ec78e822f1dce3b2c4c98a4f05c60a7487c5161826e04cc8d94a699c6a28f43c7806700c629a46f950b18df625ba534d0b101a2033430c85b71c6a28f42d6846100ce1e3c31780651dae03a406680bf00ce054c7f3806d1ec607c40cd81a5030e3cb473b925b020e06dc9208166947b1ed471a862f0a0e01a40318f17147a16a423983bd067a38d42bc87930ec21ddc866931f216229a480ac67b210929a64fc8a69153e29f42f3852d0276458278bc7790676273251eca3d0c5e01a419e90cd202a10ac8344a3d8f6a01a4033806513a24e8c19e87930eee433451e8edf1e1219ec78b53a3827628c271ac62f0a0e01a403280631c6a4f448c393a308ee25044e890cd146204ec78853a3a7a24f4c9d18940a7a7461c71a80670daa4e8c9ac90cd20193d6e12282491eb60e347d853a3867a4e8a9e8ce350c5e43349e853cfa79e4f0a9e8c06900c638fc21590aca79f01a4032842b1e0e054c7bf53c38a2a2562801c52d0a8d38d60348067279a1ed419e8795274643343bb93c9129e4d6471a93c30aca400a9e6c779067243ca556c6d1155a14549d352c987424b226fbc06900ce018c6fb8f999f32093c7ef51f380d2019c0318427087e37da556c6d10dae47ca4f9c9f3045e2ab29e5c243048a38327adc06500c63b446f481531eb53d9e033806500c637ec76e81531ecd4f269e493cb14ea167451853cb8b0e162c51b53c992b225042c1894ea78f29a411789d88c5f0cf431753c590aa0f429e1c06700ca3b7c9e1824d0daa3c5a9e1d3590b0e4e9e4f6822f153d4d669ac89369c6b01a403280631c7e36ec2b28e348c5f18bc86693a6a77f019403480d1017e149c85e8f0f214e10bc2b28a30a74f0194034806720fe41a477c8ff10aca4e9c3bb8779276f29f411789dea74f1ed43ca53a381a2033403293a3274e055c30f8ef8a74f0344066861f20fd4e8e06880cd00c6187c70e53a19c3605546d9462f8c5e433606880cd0c3d43160a98f788c5f18bc19e93b6a02b018c70e462f8c5e0334068861f218a019480a833d27424e8c4fc898114f942c6033833d1fe1) (q (ReplayFast.packedGroup 6 0x511e4708732a88b181447391eb28871dac38a87aea8834db439a82430d0134ae30286071a55506e2c9941aa87f16142cd8cd891cf14bc4eb443d91ce10f2a1ec60f1aa550ee2c8854ea8734db4660543785c20aaaa1ac5290f0d50ce3e39170a8631abc35386d5082550be1f38670a85b1474a15c3e909b550a61f8821f0ce1509e47c91eca84b1c549bd5423913e23dc8f654218df61e8aa0fc8f70f0125e61148978945b08a4516541d88ce113c354458f8b1e16442bd8ceaa837163c2bd8b0aa7e31614592533b8b0a397a758c76f1d61499606f9264a62f1c2499d51fd836a47f28dac1b923691f960dc87e494431acc51047bd89da1ef26f7c6b51bdd19fe3b5867e9eab03a47aa4ec9a62e3b22738c0811ce1493e072924e955f1db4557538f89ee4e3a953c503254d23ee07488fa8ae71d9c2b953158a0e4fc28c5c36123153e0e38593149c17010470549f9886227e26eacdd51f053ca62f08f28941317d450444cb81ee132a92dc0e324b53c762968f1ca833072430f45c78a66171a98dc5df26354b8e37e92e2a513038c94448f1807623c2a09c5f72825500e10194029f33137c7cc4a4f839e293aa0bc1cf1ff528f62fe8a3ca82b07140a54f27822e3c9a9b6c6b326d928fe2f38a3ea627178498948d781ba235a87dc75b21f54c2e383930a8b9b073c2e641a9809a06a2878c2c921e1504e0b985d6a82305cc2ea875706b9503e28282cd01b1503628092cea817143c314540983f208e2a03c6b704221c0c5285405858608faa01c319047950060fc823ca7ff1bec32c53fd8c821c1c33653fb8e724d943c353f98eae0cca9fbc2ef06b139760fb8e5ca7eb17849fa45738afe14b42b953f58bde17b45cd53f395862afc2ca8acc8d771b0c35d86c91add4fc62158f96a7df1dec31f86a4a7db1b2c35e8cfea7ab2c5435c8b1291cf374c473443d9ba638f421e8e409ba7374c9ea46cd8d9a1b2c67e53eb9a8e0f2469453e98d661b0c3608cfea7cf33f435c8cfaa7cb1bec32e93e394be1cd22e6c11f0b994b1607892c4a7c32d4c5ae83c916a94f7e0fd8222a7bb14e42ea53d7839e0a328c5c5e523154f4e3ac83b12793192c01b4a498ec629229c9c3ab24b13e661d1849708f91e2e1ae837e882b1a3420a44c38cce015c11186e105321e2c3d584c30a3d37967cc82491bc93e4607c8f90949f13f4527535f8e12193424486eea62b09b415252418e2a1ec448d883d11960c3c3a38680944318d49b687151441485602880aea3e716042c3858d1a811ef604180610ac206ec3de8078a1bf0e8427084a500864adc48187d70272217c20250978e0219626f7c7650c6a37bc3c14a61a12e29842c28a56a12f16442bf8a74a0771c04877419d833a02c281bc5e10a5e151a707c7af21be45c26ffcdff1c1e090c6f65027a6be18c27ffc5b70c313fee2e7817e84c3098441693929f93150c3ac4fc786ce4f620f5c81503d5148e25b85229f8b06fc2b681429f5f0e1c8134f979f2e10dc21d90a89f2f424c22090969db317d426b4ecd8ece15bc44d93149bcb09147d74aa1a7a63792494c297015d1e3624f80988453107406880bf0a4e08a2356c1e30fc508a6356822900d2018c3c68e151c26107c70c478d84521ab4550878d1251379e06880cf0e412a860348063154238a471884351c6d2a864fc8e2f083e38f2534c7a5200127e62148de68d5b107403480670d5a2a8421b89f91f2e3ffa4fcca6913f22a8421d84370d5a08a4494841d00d2419485483050f1e4d624fcc9f9154210dc114841d01a202fc03493df248127e6550843b0d5a27e406780bf00d20924122903b27623f224fcc929154210dc356841d0f1e3fec76680d1017e27e2766c069206d382e143809a95431ab4114892900d2415453480692126110484b878d8f1e2a82356c07104521094356878d0ada253a3c6c06700ca3bc476c8305048a3b32114c929083a00a400c82290ab20fda114c229125210742ac8e0b0f1a16c233fc7150cfd24460a980e51f8d08a653489290ab2018c20e8067242a08a470c8fed086241ec48882451f7508a690a841d1f8a24a4215822923e64f243d5521580d2485483253c98f1616d290ac06300d2485470a4fc5883a24a42aa87a71f89470e8e18e15087241528e1c42f0842384a81cc76722e1401e0128019025d3f1e08391c29253019c031892914d2401c7e390391c1a37ec18282431bd140e620e93c89f8f01a49ee8fc7207210fc81bc249206d40e603490391f8d4f3e124902aa70738341258e409253107406880bf1252149c803c06927ae401c217842b20ed401e833843f20c924a649486ac9f073e0c84a8443212d3e0e21c843b215d37562128431085e4272494c38d1251374e21793e0925310747cb83811ba624a49e4806500c6375471c8db90c4a2ab62b68a74925313b4033806500b210ac2178f83200e3c3484680e502a615b44948aac9ba710747cb80691ba64f249e790a49ba71804034806500c6374c71993831b6a158c53a53e1885610c485f53df8e12148a9eec42f0856019c8038249207940e61249038a7b7090c70653d98f8e47b27e2c02900323f129ebc06900c6385470d84271c314f4e1218e08a7a305540d881ea9c171564705855923e54efe2f08f20a42b10740348067085611048358fe912223ee28f9c0290032) (ReplayFast.packedGroup 6 0x3fda2cbc59711d547a63b691e90f5d3b962f0852d0eea04ec77255a58eda1dbc63855a3867a0e62ad0c86b10fd1d0e3b6860f0a661d0c3d7559fab3e17842f18d0aab3f34ec2f68d1cab3b0f1c66b559b87920f1c6675599968216346a855978b0a167c599533b8eb64ceaa6fcc831692537c6ac559598c2178463953c98c924f22a24c36728921702a6bd4d7006d564e0b98358ab231634593558f8c1e3062ac6c5e10a5e562e3079304ab13015c1fc8035044547a68f48570ab0f14bc982c8f711ea229c86e93050b8150ce3b19432a90f521c32d52f5a3ca4bd448d49f193e223d2970c58525c156164438f28ab070b6c12d51eb8bce18149d591eb22f956063028b3eaaff47e428c4261855e0982144c25d051155f62cc857f166155ee44988f492af255c46f55798eda14cc30787430f6555de48c8889150d242e48587b2aaeb177c2c3939521a555ce3a090e4aae30b6c3628734aadf179ca5c52438c0a490aab6c6050c0e2cbaab5c83711a155a62f385df1a6d1fe63fc88c4a88f297c39c4aab9556511aab3c22f0d01559620683baa8c7146ca315563806a150a4e7d53d2a410c5e02f8317139d537e299860329be481aab0d2a30835557e1e4903728bb517432e555d85a239b2592cb2519b2161c584457d8afa339c2c08b0ea1c343848b852e18ece4b82a25c5e10a5e512c338555baa7218a27d1cfa30c5122ae3e088aaaab3035429254dda9ba434aa8ac6ff0d721c54a8a55578b3e5522aaac9b52649554e16d8738aaa34e943c3554f84ba0a2aaa6c2db0e69552e3038d4eaa93143c365954785b64feaaa2c16127ed4b7630285e70ec6164496e88a912364eac8c4954382c255061b393f6936b14bc4da4597a2c617022bec57d0b2e2cc2592c5830b3a2c92813c50f204d54fe8bb9036aa7b22a44459036aa77181ca215539918223a2a9bc5330c06457218dc31b06ad54d61f6866eaa671d3c2ec55318f4a0e7290fc89f243d54be36986a6a293143c8a643c387864522a96c5072a571804314552985a208e2a93c63f0cdd36ae3b38daaaa4b180480a551da9525472a91c877111945368a69170aa4314bc872551f803e00d41fb551daa3a17a42ef8d02aa3b34142f18d34a64f18fc993551b999617a466e53ab8a5e4eaa2cac5910b29546637f92eeaa2f1dbc3d8551585b653b2a89c2db051149063b79240aa17179c2f08d60890713dc24184d0a87f13f430f53ad8112023c05e80cb2759250629688908b1f08a44a045898b12163ca1f950aa877179ca1d5511a17e3e2431290c6aa1b53e41ab45898b121654a86550f8bbe34ea2c4cd2d1a82162466e45958afe1654673550d99f215f46aa53cf9fde4f3c70d550b9a66160c671550982960cb272fc75b1cbd54160318069017e0344a825507865a1df2a82c52508e5540e1ac835b011a53e2a80cae10b0e307aa7fc08b011a0d6aa7ec59f0b0a166c58554fba9f616342d08ce6a9f72c3c2c48b30a9f30bec17e8036a9ef191410554f58bd2177c58d54f389b203dc29354f18ece1da463549738bd225caa32c60328ca434a8e3c05d238d53be303858528d24052a76d36723d953ae38a86b90e6553a62818412a8b31c34a2c54e78a1e3c3aa72c6070b0a2922a71c53328d912c6287809509615386303918e92df077c4b754df9152225c8ae54dd912e22a2a33c60528cd536e2f485df1a315366a6c85e30bbe348aa6ccd610bd23472a6bc77b0c961d62a6ac04d01ea02baa69c60f0c0a3552a68d4d11ac217945e354d18bbe17ac5e054cf9a3e178c6ae54cd8c1e3542a65c75506ad53268f79170a98f17cc29c855d075a01541fc54c58bd22f12981c75b2605530e13482a8a98353045d185e9178d53062f885eb1a4552fea5f85e90bd62e7aa5fcd1f0be22f0aa5ec6051152246c98d9305a312058498254bb9a7a501c60754b9981a177c60754b7a96e177c2f28ba8a96f34d42f58ba6a96b45343c354b38e06227a49dc93b119d52c6297852d1a9d52be2f794aea31b17f48c65475a8ea1e02a57c5e10bce2eeaa56c52f112152ae1e49344a95317842f685e71a2d529e2c88c7aa94b02547495485a90a233aa51c6070f5d52862f6884aa93f179c5b648b7916e23d28f0c6350eca4782990c6730cda0fc4990539d8ef60cca448c75f2739057e44887f902bd527602780b6a82317dca08549b8afe52662c88d50a92f0bd41ba8358a92b14ac2a4428fa1d20a3aa49c095120e21e42595491a922524c5cb85e91751524e2f585f11a0952462f685e70bde2e72a47c04f016152365d785f11a15522e16a82a6a91303dc0585487a1da1e1aa42c88f0a9d520e2a0817b0ba952062cc8ac0a8ff35ac2bd8d58a8fb181c4b7547b86ae07340bf5479845228da896d12d0cb551de05582a6a8eb23dc45390d2a8e71ddc3575471a1a62ceaa37c123006d51b630785bea8d71db430791d4a8d320d431445298c5614a43c054678c0e352a520c22914814cee3b3933aa8cb229c992544d8df65132a31c51d01b151860b581aaa5f323dc44492f8a8bf0ef451e545d911e233a2e2d0f50b89516e35c9443284f509c48d545987ce27f2a2bc7150d724662a2ac33128a7072c08b817ea2cb434c8b28a3ea8a30404293544f8d821cd2a26c6c11355512e1de854ca89305841ac5329a65206629aad3550a99))) (q (ReplayFast.packedGroup 6 0x574e2f4889ea18b3be48628e1caa0b414c33e9046a99311ec3775479a372101aa05c5e9281551060b19206a74f177c2f589848217042c2a453a585ca0c3a99fc0e503ca1f3403944b980d2018c23984b92a09426e212909aa4bb005c303860514e543ce303894ea16b181c5184fb38c0e277a78cc5e70b22532276ad3650f05379e6f9867d1c292a9e2968a9fa74a1e0254cc56d258d29d62a88758946f17b48014a1591ee27b6444900293771dec8794017802e29d403480671376497455349bb942a26ec4f64a1594ea019c03282ed0ef60cdc199401794ea005c3458a1513da0cdc8794a1594ea08a451b86d5154e26ee54f8a990d8a1bec00b87130ed23cac47e87c10e6a0b6c4dd8e83245e2854556c36725d12a7e53a8a9f0da651e254fca75153e2a9c31f80170e2624ac383933f13752a7e31f806900ce574a53acde7002f08a451b8017154e29d454f86bd026a08a451b8a75153e1c5403480651daa2a6436b8f19155a42d276ac229146e29d454f876b0e2a019c711942506ce3b549d3833d1fe93b56033806506760cb2711c6350df6246448d891d1192232c3e0944094eb01a403386d50d51005e00b8a9f0eca3cac47a90dd00ce019438a942506ce24ac53a836b13da382619b832c94eb26ec50a8959a5e609b4a65492b8d960b6c37f94ec802f1b2c1148a3701a2033c06680bf00d2019c00c80270d521b4c54c86fb23da1d8c47a90dd1072191c3578a750c3e1dec4f68e2329da005c3d6836b142a4bcc1718223137608447d94017845228dc03380690d521b4c54c86fb0d961d8c8f688f521ba20e43238a750d5e1dec02c89ed1c4653b438b871911fa1f0439c892b019e02fc03280630f66184c4ac8a1525e60b8c70480171da94bce38592f2802f089c37d86cb048a03a4877936b241a1d1c31b803f062204f400b495993da0b94188813b12b1388e4f680cf019a01a403182db13761c2c378826d06fe2854172836b061e1ecc18882490ada388aae8c3eb13f928863b58a209eab13847aa55b5815a5742a5bc5f72b6952bea5794b6a8531c44a1453398e1a4ce2705c0e11c1528263848a08a5c717a497155c78bee571ab19c70f2c6520ce2f98832a787043ca0a536f806a4dba261c45d0985437e02e90dea2c301748b052a183724a82858c75d2161244602e8910a37f01748df437383660dca26ac05d2785134e26a87a909a5592e21b803f00e54b1e0a98f5508561fcc46e8013000a4b1a4f5c08313d559260249182a9671d74a5956478c5220d43d9564585c20b7c06c56438bc621228c5c055228e04ba1e1c5ed078520262f2852f0a9220248c55641858e4de23e3c7c70f0d58fe302917ca86f0284a1b563d8de243c4357563bac3a0b8ab1cc089011e1362b01cdd51c5a580c72050ada18e42b42188e3eac6f190c1f1866aa95b1784a5656358eaa1d3419855b18ec656c2b11c69f0eb1546ea8d85e70bda33427e9c77b0d553f067e096231fa54cee2f4933aac67191410b866cac630be48ca554ba9a6552c6b0562fa04a38441248fe4ac5b00dc0b79502ac573f447208245201d58a63038908aa7b54f4473562785da4cd2a80d501185951962ef9464ac4b022c046835cac2358446a085e91a1558462f385ed1a454066822905d0f5a41827d3c08f2c213a1630e8a4f1cfb07541ac4e739ce6406474282811f6139ce739827b050e39f2739ce7304fa3e9ab11c7ad1f9d588695485d6ac3f44a435455c782e2571ab0ec2c1058e1bc2b0dc04b00f558661829080ac2f0d9c917561580ae19aa92dc04324b5584e1c193f6ac230eb401b560f845e34fa006c143001a1f7ab06c36b19114abe19992af065d16ee42188ed0b760d22ad8c76d2b61582e167823aac1350fc2ec49ab8eb626aab03c35f23bd581624384d0ac07108c719504da09a580683f87ad210557fe0b685d4abfb048487e55fb8ef60bdc3ac55f99986181c65a54fd8e0a0a42905c3ab1fbd40d681a8de124163e52a7dd4fd29f557de19995f582361d62af6d5ed20f157ae33686430c8a577609080369fbf0bc4179803685ef0bdc7ef5035abd657727fcd0cb21221eb48634fdf85f200da76acfdf0ada3b52713d0351c4e09247fc4e099c1215b46d855f385a208eaaf8d5f11612167c66e55f18b32164458750e18ec64382707c7631c1d55b63a085469a5734acab655ef82e21762af6d07d0f5a412aaf5c24f048637caaf4ce1f205e09247f955e78c02509aaf2c21d0555273e30289ceabc702b44a255e18eae0cbaaefc76b190955b6696860f1a69506eab68b390c1e2cc2592d41b164957767ed920b1c09576e3be8758abb317dc0b685d8abaf328c3078ca4abab044c08a8758ab4b1d8cad255d38da21ddc35555c5ab8a3f6c1268e04aba317f496055cf8bee174a505ca150c0e282aae6c22f1ad9572e2f1946aab9302840d555c78a821752ae2c24b04aa37caae1c6fd2775509ea139014a4e30ddc93855c182d60d6aadfc0a105c20a9aadec26d043a0bbc973830707023e0aaddc50108ed56e6adc857f0b322b5aadccc0b0b1a2b52adbcc15183e160457049a38452268aadac1730bb156ce3a7855cab631dac6ad55af8756105a8adc60f22b556b609d8ef6ab571dec353515b8a66456aacec3c92b3956a645c865cab4f40fc80682491c7d3fde8198e250492) (q (ReplayFast.packedGroup 6 0x2c9abc6cac3158e1644566578b860e5e26029812eaf0f2b74bc2c705163d5e0e3808ad2af0316642cf8d3caeff32ac2c98cc2aefb09541278fd0aef73af43108ec09eef3ddc6e881571d715a4e31a9692a3b303948ec55ff8bee57fabbcc5fd09a14e269c48e12a61b0e849865777a7d635babbac05707f9482606e9208aee71b1c6ad51c1a3821354bb8c01308093efebb78fbf1fe6091470f576faede09341238de0aedf3e541298df2aedb3fb47b18ff11dae3fa46f984e3153157a61ae81cd06ad4d5eae295e89d933b249ab8dd8aed74acc12857699ea609346e4531184a6091c6e54f93841a3e0a6ffc52f262216fa6efc61d1f5a03626eec11d02f909466ff82511f2637746ef571f8bce5c7a6efcdff04a23e4c6ef4df181fa01f2128cdff04a2094c1238df09bbb092c6ee576787fe40da717c42b083e38babb2c0fb00f927de4fb83f4aec717bc2f88d08a04f17a481357618a1e18c2bafc52d0afe1522baec70d0bf20fbcb1c575baeb6292c2ef8a46aeb7178c2f48a88a6ab1c049aa57478d965d1abacc089011a20aababc70b11b55d5638890f89e07023c0468f02aea71d443aa86a49f2f1ac42188f96ae8f5d1c3588f1724360a8c4f183c49f27093412a82531f2526462738990aea314cc2e0574793625d1aba7c70d275a0f9cb1c574da4360f12506c0cb0192023c0468a0cae9706240f357498ab20feaba3c6c51569486e046808b24354c863869320ae8b1d4418357438e1a19aab7fc63f2dfd5d06ba08b7f0bce2de2ba0c5eb0bde329a194c0330a7e4b4419485d2ae7f2ebc2f38bc6ae7b17ac2f38baaae775cec65b85eb16f95cee2f285df16fd5ce6a8182692a19540e01b817b2a055cde1c593f6ae6b17a42f88b7eae6709b47c19731855203d4058572fa266014cb84572d86c617ac44f544f8df6513ab95d23b07395ca616986f0ae4f13fc9125725968a143c59150eda1da4db2b91c0e925914dae37d936a913b216c44e572182e6525a918d2312cbd5c7e2f48b16ae3b09b48b7571b814a0aaab8cc85b10a5443e887965eae2f131c77f564b81d2592ab8ac6fb0dfa3442b89cd3f0b3e2caab88c5910b322d0ab87c76f06d60d8448a570d8e165c2e32386f0ae1309b413a8222ae0f17e448b55678ee6559ab82cff31df60c2c8285703838648a2b80c2cf233a080e11c8203060d5bfe10086aeadfb0b3c73656fbabaa00dab7cc32f06660744afb814aa7af4b449eb85d2adef4d14a0f43238eb21abc8c88322adeb1c4c3995237803e48da191c2cf064608e2b79c04d016d5bc68fb919b2ddf0bc418356ed8e1e08747e156eb81f207c2b74c5f907de1572b20c5052c81511ea23865ca827122ca0953a58a0a13f44264e7d839e39f27f1c22f27493e862fe85f71a2d37fe6ff8fa1049209147da4fa19f42093c7f14db580b601740308db4adcf18940f456e580b6039c15780baadc7181480a514f8ece180c8a756798bf659e2b70c0550ab95b7e1b582e5068d5b763b48f2aadb71acc38a876b22a15b66823867b1fc95b5e6ad8b4b0b02351ab6ac487077557863a795e09e6b02140418f34ada706cc07687e8a05f13d420c4fab9f563efc81782431fe53eae7d58251048e3f6a7d5cfab04963e52ab9c60521ba458cab987aeada31d7c2f7889ead9f1b2cb674ed59daa1ce2b67c6c50d7a35bab2ac03d00e54e869d0815902a63bda6d8cdb102b2054c7744db1ad9e36c26d6cdad02b25952b67c1551c1936b66f481551b595b3601783f8ad9700ec04b56c9820e050ab63c10702cd4e5e9cb8276ad8b13f42e78eacad8707341a992b4ad8306c40a9933ead7f16dc0bf56bd8756104ab5dd39722b146be15891aea727111c9c956b9874e139c20356b7807601cab5ac6ff0df62fe2b59c7690ece311a08dc11b02a15ac62b28b0aad5f025457056ab803a5aaab56c2e506910ca60e7817c86430ca41908394ad5700cc1fc56a99fd20c2c82356a790b21f72959c0fd25655a965c786051719495e0769256ad472db41178bc4840308041648238ad43502402480c322355a7e6b48d430b2235bab4ec4fb0766106ab4dc05310515a662538290a4d3109c934433588c20cd2b4bc4f109ca18a2b2bc7072cad5a5602e805f06255a4e35a8682ad23122c968568f8e2e182c3d7568d85a208fab45d27125ce48ac1cb53498c064d223e1c7c320714bd62c292f4ad1317bc2a756878a5a15fcaa848a5914a1eca0afc15f0a9d5a1627e8492ab6f56e4adb56838c2a059c3fe88b0ad031c5435c8e82acff1c5452891d311922a8e1b388e1154559f665f836b18f559ee2fc84daacf3435c2ae567786fa0e52b3ac8cd123959ce24885d2a3a750948e9936cace31a8423a4a79843a29e2b37c361113d59b63ad83610be2508ab35c337252959a602b8fa68a1712ec285531d917a246498e8628908b21142e055238bda15ec4699523200528562bf8a152611599e33e867920d51efe3b787bf22f959960e1817cacc706840bf566189da01e29a8c3b326a2191c20d565f89ce0e9c20252878872127c943420984ee0824377565d8c4606d4927565b822e505ab2cc38b0f55595e32086f0a7bb17cc9ee4aab8a2a1bec555565582a63b42b29c64725e53bae1248eeaaca31db43df91e4ac9f43cc83f47bb8f7608c2482c6fd12095936777856d208d) (ReplayFast.packedGroup 6 0x3834a1f85f714ee1ac48f688f710860f0c309854b15b50f0e47a90dd11ee22246478ca707861ffa790c5b70c2e3c827d0c7770b1215fc3698d3c9e431ac48f688f521ba183c8c490150a66224c3a8874f0d0a1a4c3bb87610cea456c790856f0ae216aca0e846d09de0c2c2308ffd1bfa5c8c8044e0d94ee1ac48f688f711121b3c0f487771842357469a86d30afe16ac676812707860b6c68b8fa10e1a2ce403d80711c1a4a0470d4a778ea21d3c342965314ed3c86299860f286615c4185900c9a9334f4ac68d5c94ef1ac48f688f51072437447b88890d9e07a4a36876114ee0b941b58613056a4ebc9ec856d0c1e2d0434887770da61c3c2d5908b20ce0e143d585f71f4234d41e18cec94ef1ac48f688f521ba23dc45388890d9e07a43a78ca7197e15fc3698c8f078656443ffd31719351b3e3ff8caf03d2354453b946d002e1dec3bb87511a9255ec1b3835906ae4bac0b782011e421b3c808c70704ea267493d46cf99ce16242d586cf201e0c2c7894f218eee1d443a786850da616242d5901106163c526a4cd2d0e9e1d443ff8caf287e35242f081e91aa251e435891ed11ee2224790557b9a5a55f487054798e9e1d44a1f877b0e264c2cb2b82010d52587ca2c91088fff51b43ff88f72db91ffea36836b03d2354469687771086049c2d7957d21c21c4c3ff96ed18320d7c98cd6df11630974b2b47ffaafa2cc43b086d319ce01ec0388e251c360e1438387ab0f0a17dc6a441e98ec207a447b9318856b0c442b1917c83d351b40c3875b0ec2210c44481e928f255ec172836b056a15fc2969309275e50cc87088ed11ea04fc09e860f0c7220e418782bd2faa5b7c8ef82630ffe059a15ad46d2af607a4a3c88432b2a51b41b582e5030e1d84abe8b3126124ebca1990e111ea04dc09984f10c2a20e4b4188b1061e0d348e781f783ee0ad413155959112178479055918a5a32dc64d860f0bc240dc2df83bd08f656d2abdd46d03d251e444487510e9e55ecac897d30ea21d3ca1f97cd19355646a1f8caeaaf755f4abd8d49136b17844da557baafa4c24a3687512af6183c61097d1196d55ee29688f511261d843a8857102762ce457f85e1260951e63b08d2d28f234d4593858d21b655ec8ad54799a5a1d443a7943f265b329c593861386d60b942b9c13b0b1a4eba0f4d46d2b2a07a468297cd078f34b469a95910ec24c2447a889322b62c9a0f4d5951112210ca36874f2f9215fcbea94b30bba07a41e38c9b0a9652a21e3c8892f925f54a5981e90afe210ca36874d2f9a0f1a2a5d60706d605849969432878f178465b96df06d609748708713269d07a62f087510e9e50fc296857f28da061c3b086750a960f1c1e08b390afe4c2447f87f711ea224c296813b02ba056c2b9857101ca13b4309947903d15f563d0975eaf9356544448d0f2faa1e8438497c91a923c86abe8f20afab52cc2f097cd1a91565636387032b2a34b42f683c92afa4d12acad1ed11ea1c0c444946d0ec25f4c593858d042243bc3a28747112620e43b0874f0276456c18885711a6a0dac300932b194d51b63bd8c6b0d9647b447b888928da31ec0958c612b2a5f4e2bf97caab2b1dec62a86cb23da23dc63597cd18c215fc4448c732b2a3c82be8d65304da1c4c1ab836721c12a76385970d054a1c4c54e546d8ef65f4462586cb23da23d486e88f7111231ac3a6874f025631841e18c5528da5d0c1de8a15262e5652a36c77b18d61b2c8f688f711125f44625812b18c20f0c62a870d0a5a229c3a8874f0d0a2134be4946cafa31b2c8f688f711121dec635874d28b21b4c62a97d102563182a36cc732b2a11eca3657d18a5a15fc2f68547077a0f2463d97cf8e0e19aabe6c7092f931d3cb48932f02da5f22be5c52d079217b42a3543fa65650fca5b57c9a74a187aa1fce7d287d5f1e385826d0de95f16245927ea9870854a61573f815e03dc8aa550fae7e17bc2f58d40aa17542ca878d40af871e9c3d284d109b25f0607b80aeabc71c44af157bfaa961ebab31c7550e9a0cba9f4c4e303821f7a978c1112cc54a4e07592f0a0373aac0c48e4c9f6b011c949480389c6038c24d85bd02ce200c8dd886f0fb211f400480989f533ea480d82811f693ea6143827d1f514a2e076928aa7cf4fa49f357bd8e4213fc37a57bb81125eea54cc0e515315eee054962caf731214bdbc70910994e662609398af6b07e49a057b38cea10222e4c5c902fd5ec624a847ea323464411d579f8096446abcdc2c12f354bc615987e2a38313840d88155084e1594978800f23814bc60aa84272f3d1a5622c869525e21062bcac4ff058e5e52bcfc1b10aca5e7a909c4e1083e484abd7c6410ce116861d585a0af5b040c940871105c55eae38582aaa70f06d49c351dd82064772b11c50528311a8e34d86a30eb11a6634c9622af53114492c57a789ca0afc3f157a589de19f420351dd858e4772bd1c0e52f43056403951cb883e472abcfc4d50809499e20f9266af3b15b4204579b85260b8abccc1d102a148f607f923caf2f137c1d1847eabeb0464afa400d910221f43f8800caf2b018c07d80d8af2706cc15887deaf23021415b87e2af1f13e430f5101a54644029a0c3b1268157c606180c50e411a1634586848b43112c20a459b8b3638b421590988b37107c2128e388b2b57c42ca85a10b36))))) (q (q (q (ReplayFast.packedGroup 6 0x15b426a822f0815135611584d4a3530a6c8d4530d89d2125c3128f992b4223ca8fec27d2d95425602e81bd0fcd148e27985229c6737ec9ed8de88b93073c08881a30b9138ae0aa91fc8847108c986459b8e9e4fe221fc43f0b3610bc21384211c5510fe719843f087210cc718443fa12610fc7144e339c664252bf1c7b52fc560de23584651479445e70d911720ed60d6167823eadef17a41e485912ded50d62cf9435231d127648394ad115a12742df58338c5216fcc18c50708f65de28edd1db06955d862f49760b05f0b542838738b05b1f046ec582b8c0e591ac14c83d061d609e09d949ab04b04ec786582391d62104b5658218f721f9ac0fc36b28ad60763b98fe2a8ef1c441aa947729f1606e303836b23a9602e09d980aa3df47bc81c58198c0a591ac0bd20703164d22c0ac7670b22179c8b888f711125d7ac09c72b1ef9604623c921d08ed603e36a89e2b01b030430f500983924022c05c36b05ca5942c04c713284d376637e8dd89c471c547119442b00f0b94477530f8ebe4c3a4f8c9f10f01165e2f281630b2d4d9e9b38782b00b1c54917444580e21112a55c5ed295551b63af946ca8471d6ca115803877a27f2c00c7152fff18d4ab357fd86c65fee37f8848a4ab1634ad650a585ca4952719ce332149544e37f9512aff32324444865b0f3a2a1abfbc1b503661f1a874c363012a17c487482909ed70b6c7b557f58eba1d7c66f567589164f5c2a0812f00aa0134504467f8c6a510cb3a867eafe71bd437782cd0e41255e4ab8732964b1c5452f457d964a15f466e8b270b1634b28edc08523b55d2602a9748afe31c54a1296750d015fbe11f82cf06ad5fb6303915cafd709d4105519186620ccc1679190afd30b1417180c11d395f9e7b18ed702a637cabf1c33d2fc55f9609d8eeeafc70c1c3a88794af5f1c1c29d853d21fa154cbd757e18c0a463abefc70921f15f762f58b54afb71c1cbd757d986d62fba465c8e31196559a5f8c50f17e15a9e02183d12d4e0262bebc6330e7e26fc37857d5af8a1d4cb4857d18b3e4c22be6c58520715f262bd97caaed3119c28f573f83aa5c8e282861ea58f138496357138362079ab88c6412f8a1c34bd78a09009e0a5cb9f55a38f6a568ab46c68f2d1958c61b1836117dd482e034920aa5cb1d7c9724a619f5229844b355ff82fa060c0e785d29e0326e47805595a546104aac8c01f006204baac6c031006a547c99083faab17049c09093c8aafb03cc05a526380a2498a205c4ed0ada102a44ec4ed0c461584202889d0b45535e2798492893b125c24e89088f9b10e4b2e87cd2f454d862749360a91301340d54991810e26429f3c70b26b94f8e176962729ad4e5697e9311843a152a900c11102fd405e0269488a01704440e1817e9fab03cc7e6c04d01613e7e2a0853f21f93d867ef87589eaf34743828c269ea7177c30293950b811aee35d93e69c6b1c2471a4dcf806a09dc166935e9b97193cbe24dc99b92372c6e782451ec1372e12782431b9537267ab8dc904923d4a2e6c3530b993e6e018801d044501ee024807a9ed71b1437f871527c6501a722c3611cbd37f697e866e9bd71c2c13682a89bb3143c39942539bb2094cbb48deb0c4a3e6a6f5cf9f049a37aa129d31104a6091c6fccdfd0c4a37e26eccdd91ebe3f543128fcc9bb3402c6ec82451ed618948094dd99bb21894722500ba02e402a12cc6cb1e56480412c4aa78eea1b1c2bf8aa6aaf70f2484b55358c7e1b4ca9a55758f4e136aa54c0532cd5526e3c3815b0fee23faa49c5f10dfa2122a36c5ef261d4dde2f78b8ca3e730b42878c089f5347cca3685990b3e34b2743d7112e2539fe04784fd26ed39d6301957484f73ea47438e7504f639faa3cc7a5072d51b68f98d5523e6164c69953f19a9a181c6af532da65a2d14596857b166d4e8617a9630a65b4cb4abe8b26a65b16449f8508b962e2c742c88b22a01344e430f4ffd8e9e1d5c1984fa1abe61bc27bbc0d304753c8671f8e430f5a3892719c59b086e38ca76ec6470c821b62706c7791a933c9c1984a899ae64ca252fc6fb0d6618d43998a5f0cb129de28092ac8fff4e847bb46cf86c61c14a49428f86c61c1404a85f1051d152e3878670878f1c4cb2b43c38a66562a186c70b0ddd07a6095946d0ea21d3c36783c7287e4cb43a7875128da1b3c1e3943f0ec215fc296930911ea437444981e922fa15c41b58a8883d31b3c2bf930911ee22243a787510ef651b40f483c7287e1ffc1e187770c02571caff8151061a0dac2a5869f14ee0c2c6a49459193617b4baf4d498b56323c3648f1294ef16bc57f813b1db9152e300830d0f5a51b41b583c72b8e1dec3a795ff02a21b3c2bf8751287e1ddc2d78aff02763c52186c3c70bee1d3c2ea81610ba61b3c2bf930911ea20e43a8946d03d250fc3ff83c30e9a43843898a770a9608941868a8982762bfa2a5d61f28b2326c2f6854a94ef15fc8708713261223dc42182e511620d323ffccbf0c262d021e3c6cf03d21dec3a883c71a7a3574a4d860f261250cc6a4967c878f51b41e383c30d9e005c3a687ff0bc252a4544870d2e860f84afe866c8fff1d342a5ca15077a5f3a1e1d46d0d9e07a47d08f210d6247b447b88430ea21d3c53b8e0d0bee50fc2a586d30785152e65f854b18510f0e3a7875128da1b3c0f48fa11e42) (q (ReplayFast.packedGroup 6 0x235a54cd08520d613b48358f7b20f63bec54c8e1e9ea32eec3078bb29e9b1c9c39890429d033d3474780ef1d013d3607080e320511b3636286cc9e8f35943028d6a9d333e3431390c2813b027403d4e7ba4f65c2234ace99213e127c84943278b9e0c9a344c083238d0c9e9d0835723290a6604590e71cce48020a0cd6b1ab212bc6a2409d860a5a84024911b01864e443bd80db018a02f48f8807524763d1c04e8131083a07e4035806302821a5436a86d30d121a3c41483030662399c19196fb21ae0ee41cf868f0d1219d430c8ea10dde0a6473d911720560c9c39590c8864f06fc841906705663a6a0a0c049223603f47a38141064e11ba7a3c0492d42446c061939108da0c0c3bd86470eb2154478b85ae9e6b13bc2044f258e0e27f2786d08d0e5640ca783c75d0ebe3512780c4df093614648fc809a9cf7021404080871cf53afe3bf8ea09d770e8474d4ea19f524cb274dc06109de4722311c6011d36188cbbd4e9b9e1a189475f4e678eb239462a0853f006d26e6c098f6c813b399cb5080492236030c9c8809d0d371b5478b409dad420cdc04e44d58772589a0a3c9b91e02051c728409dad42012488d80c3272203f405e814103f2018c04e868f0d4211bc176869921ae16ba04ec3272d42012488d80c327221dec33a80fd01b601d488e8141083a018cc3f882904f20bb426a839f0c92589c9b786a50a760ee40c38a3d2282393404e89b91e02051e2528f0a813b02746d58f0d028e1a6a6d5cfa921151a6e3eb87dd10be221420385191e0e189c75d44d5ad42012488d80c327221dec05e81f90c8e5bea193d6a10092446c06193910ef602f40fc869b081e5bea0a0d6a108ca0504176832686573ea4bc64327ad42012488d80c327221decba380632f6a191caea42f9972e2e8c5cc93f51b55051e27084e509be428a0a0c463089a44140a3832706560be40a090bf215215940888f4d00ea3a840c4812115890be60aa961882830cac0888105028e0c9c0d896a10612118c226841d02821fc440982f9215e3d1c31393f900ea3a6a17cc10503620c240a087f5100203b408a811105f207e427084d50cea10242038565001e3c9434c90cb24760acc82044d5a7363cd426a432bad420124195911a9e4b06c427091c1237e041c7a8432b83f2018c05e80c31e4a622a193d6a100c63dbc91a810f064e0cac05e97b49edf0c1477d4f258ef64e42733c10f23e2052a0a3c44d232e3e048828f8509c2118c7c4804903f2018c91d96a1223601d47b78309017a030c06d8e67272202043bd988b020a0be40878111022a3b0c79286990aca06dc7c782b3028d622e1819340b1131804a0558518dae6142c43c641310b6124bf958838aa64492c06d7c709fe4bca7c9c2d51f253c6e0ef8b849d6f0314c064ea99d5206bc0db8eb69d533c6c75458818e16193c13586f09f17055c7c5482b84da20aa8fac75b23e961fe36993eea59b499c96692b6a81f0234a07490d81062432c3ec56327b50d460e683511bb961e606080d50a4d54b68aa952d265d61dec3b98791f0961ee02e805f1dc161e63109510adf7018c02396fab0ef188ca8858758be217b45c458738d761b6484058718baa1ea4378548da91a17bc2f68ba2a183193424886f6a07b0d8c5f14c5d98ba40f4579857f15d140f62c0859918e131765738c5d0b1a319a394d0c10e5240f2893c0cb091e175c2ec91270ea61bdac37c0c301a607c289ad13527b561b63ac8115268161ae04282af0fc561a60818526b0cf53ec67c8587162948b64f9922d2cbd52162f683c9290a55eac32d4fb166e33ac2ce8d54b0c71d443aa86a6a42b135c90a84d0b0c3618469387051861618638187011811617e135820ab0bb122cbdb585bab2a1abac2cd6e90ea64ce2c2bd3fd07ce1b7a404c1df0b262022872c75d0df659ba1a4c843114e0d243a490e495571b0c5555855936a23dac29c50f0e7161461f3927aad9b16449df401b80365b32c27c7650d7e1e0a7e1c6d31f85613627f8492b0970974b8658498e3e2132422c8452d59611e64d85eb16ed611638a8dd8b08743749bd58418eaa4642c1fcc950b22326ac1ec045220a3b6215dc6fb163d0ade15d82b71fb160ee36086c919220d845c8579982325e62affd5ff0bb115be299860f0add60e61b591e4af3b0dac8be54658a1e51929fcc1af27f152ae38094aa8cff1acc33f47cd807e1f32bc7c1d52f1d528e276979ca38303b48e04e2f8eda528a6ffc5e11bfd10a62148e2e8653121c19456938eca5a4ab6dc6fb2db547660d891d8adcb0214b72535189f64d429c2c249270927ce27389f2af2b125cbcb526789c2499a8bfc29722fd5d2e0479794ad6f0374b5b450b89e6142ab30c5612cc14bde2f992f69fab06947ea500b8336402a93dc70724f506160e58184ae2f03dcb8b536f805e4dba772c5811dc9130e0fd84c2ac93018cb244dab8ebe36aa3a5c75f0e95437e20f90dea54301849504e8589fa3a12afbc2f92bed0c5e02e8316896317ac25855498e0a5522a18c777286124460d8891086e703ac1b9515b8eda456aaafc7012abd555e37f9556ac0b17d4b0253018bd24c02241c5f509054eae2f093aaa85b027ca1656c999ca181c67644c9888e13220cec0f30339460e0299182a7f3037cba553db836e5b2226ac23d04760c2415691be8817) (ReplayFast.packedGroup 6 0x4f649b894f027a3c3447b90290eb6248c00b80d1019a15b42b4914d263e1384033806300b20b9c6f9822f0456472a173c3a109c2016401f964b25921f2431a87b705ce23b209fc06900ce01940318f751ee237447b98f631d7214a407484e1074204fc20540b1802e282c0a3822d017e033409581f100521ac425c85790c463794032926b016227fc4b89141124902c605f80cd1416051c116812b03e2445c311802924d60e8400b86b10972119c87184e100ca019c03197e70a8a107402c822f0456484c42e885f0faa2154058849507a2000c0368db31ba204dc35640b1802e034406680bf003202c4499861f00c637dc5394933802e03440668019004e088c13c92b70c3e398c3128e92845b051c0148a0b019a02fc032806308c224cc11687fe9267033405f822d12ce005c06880cd0c3e253c2c28e248053282c31180d1017e01a4031802912660f942928e4e926701940a3806700c64d5c5058fbf0032009c3118223053a49d4196829325ce4a6c06880cd00d2009409584750c3e05f42bc93dd24ba431449e89668c47051c50583eb234e005c06880cf019a02fc033806500c60b8c9ab86b10da604ac0f8861f0e420e541b384b90af2119c31190e3218a18944dc462392ce515c4b044b980d2019403187ff106611c44b3894f12a64e9c2838585229d094e1f597da828f282c12983050972033405f862308c2119c1168579066e005c06880cf019a02fc0338063004a006430f8975028e4f7409580b102fa37ac1718dc912da077c4b389432a9224ca4b6c99712f655244b64147819a034430f8017017e0194014801924ba124c6eb8aa103be04ac4c1897112f602c409d81469543259c4a194f5205245224bac0cd01a2187c19b801722aa49746eb87090f56136c1c2897512ce253c4a990290f0624f429985df05de4c124bac0cd03be04ac97893f712e9188e05f80cd14160c1409581f104a6005c06880cf00ce0194031861f0c46117429288332f5a49745508dc9215e4f1c6dd8eeb1dbd188e19b80651e323ecc8798623027636b42cf8a829e33019c0318dd71e323f3c71f82452019375e03380631eba375c1228f689e3301a403286271e1e4f1c853425384a6282a25cca0b0d62094e033806327123c6403480630032009c1c69281097211cc1f5932d002e0344066806700c6187c1294f1981a202fc034806308ea11dc1f285249e1b40a43c04a0b9416401a76dc3bd08e2141c879914c8997033c05f84cb0f5537de034806700ca018c6fb82451ec60394bb64df79eb23ef43128fba94e7374470e86251c31132e9d8839c8973034406780bf08ce116c26584b905c64b042924a6192e2077c49b4a5d8fe63d5249ec93d1d6224da52bd0dd2f3925d64cb89711d6225d2512c3610b2d282e5128a0b1bee005c06880cd14c216bc30f8a5724ba5c847d94a57a15e0e3483f4a259bee076400b8a2514ae29b42c9801701a203342d7861f15063b6c303838d215d295e00b8df703b2282c512876f21f6167c47a88ff112623049a585af14ae497452e8a7294af019c0318173232a584c1c393ce944b1dbc4b3894721e63c62505cdf703b2005c5128a0b128e43cc3b18f189417289400b806700ca167c5058a0714ae50cc75883671c12276252bca0b002e181c52b4a0b802e28946fb81d914161d8c78c8fb30c02019c03283370b364ae42ea925c9417005c2f38a251bee07643b48f191e1a0dac5054f0d802e28942cf90e10e26180406780cd06120dfc78685af20993c3651280170b3e43648708df703b223fc46086310a0e033c066830906fe0e342d78f0c944b37dc0ec801712ce29b451285930bce3b6c19b89ff0ede0dac485860715053d6e11786bd24813b6e536801712ce164c06880cd0b5e187c541860720fd00f601e96c09b5b36e46d64df79bee16bc7ad4df980ce018c76d81531bf13b6e03380651dbe189476d53158f5a0c3a84dc3850f553d9e172822b06d20c3a7adc01701a203340318a610c3e3894182909b1b5a3d9c6dc8f5b1f6638fa84dc967128e60544a74e2580ca018c3ff964e9bef005c033806500c60cdc1968367262a1ffc4a784af128d37964dd86da9b63019c0318019004e40d49ab866504452a86034806700c637945508df694bb04ec2b885330a5a29726d6c06700ca018c1828dc91b62426c6d64db980ca018c1c683811ece0c147ad8db90616389218ac06500c60c546dc5389860a0942996c29d04453ba62c09002862b019c03283151dd147be08391eea62b04ac2d751f98b6e124a8f7c5b702cd3e067c08970a137019c031909aa3931b6c12851c78b0a47ba8e0c0ad0e220aaa8d6d1ad27b5427e38096f68f8715fc3e185ef213d46561779592a28340a48b888ff1182277c4b8856d231d445e03280632711439e3bb8794a1875c2497350af80ce018cad350a99c6a1d4c997509f8afe400a84dc2432127093c6fd46598c6a1acc32c508d83de5722845c7571ca2420e13a835ca0871d641aa9396a0531d9c3b489de9c7b0d7c1b08b60885310a471e909b21513e3e3aa87510eae1aacaae975296a30d7c1b08b509c6f1bbc37a82cd272d2f3e06b837e88534c542148e3696c72f3c1b18b629f1b0f9cba149fb8dae0fac2d487910f4a1e9c4fd4f858e9a1d3c2d493069f0317bcbaf4f6f8c8a07e43364f6d8936))) (q (ReplayFast.packedGroup 6 0x17ac6254fc79f8e17c42f58cd09f8f2e3c2f48b869f7741ac74a908520f63bec05f905e9f731bf437d8cd29d1f16f49164e8b9d1e3ee424d84971d153ee682b84a51d193a3e747906f093e41627d9c15303623e9e01f933e9f3f038cb534f81b05e28f23edce95007603743ed4f698bbe453a7b0c6cd210124964928c929ebb1d4c3ab985a97172e542bf8b8a9e3333a46268b1102761b843668f12816b03d405a4017802e422a786c017281d0a6600b82989ccf005c7334e51802e3942778c01723053bae00b986c9dbf005c8934edb802e5eba73fc01728ed389600b90109bfb005c6fe4e09802e3e7a6fcc017272937de00b8e7e9bcb005cac64ddf802e4f226ebc0172b1536e600b8f609b6f005c9f14db1802e5eea6d6c0172681333e00b96689563005c8ee4aa1802e5ce2549c0172bf52a0e00b950294fb005c97e4a73802e377a536c0172cf129ae00b950c94c3005cb224a59802e5a2a520c0172c8128e600b962c9467005caf54a31802e3e9a516c0172bf928ae00b9270941f005ca374a0b802e3f7a17bc01705ed281e00b946293ff005ca7c49e7802e4c824efc01727a5267600b899c93b3005c55849d1802e48aa4ddc01726dd26e600b93789347005c9a94997802e4da24c2c01725a9260e00b923892f7005c87e40d9802e036201bc017006d25e600b90d6862b5fd466b831526a925d6362862e92e308a4979496d8a3e0fd44a1ccd7062a250c67c49678bc217b46674965919e223c77449618bde17b45c3495f8e12122c2fa94f322a9254e95a85d69277138c28c47418d821e841e4893d0e7e1d0449d93fe929f1c449ae49478bda0f2484f873f0e8224ec84b49438a1e426249ed4ab283d24de323963c926717849bb492f8bfa245a493c8c30e8a196a492c6c11921248e1af836117f65d545ca48ed8e2202b415446ad8d82313a311c5e12899163e01895628ad309b4a6597c6899702dc4b2804f2fb512e624c83532d211266384848b2f8a1bcc3239260878f4cbca098753078d102e00b81732656049c84543c78bea122cbe296c30bad0c56671959d19f90b9e00b8e512ce600da116c7590453005c92640d1824e03420eed86730c9068e12e83c683031b1467d41478e1245b209fd5391bb104f60518944826b21bc24040d1802e504499582691ca1033e1ef883e819b0d4c0c040bf8ada4b32033c017024e5772031c2352b550066afa814a802f006419e822900c6005c518406380324f3400b8019026a018c92e40658d6659fa031c0190f6a603c4a780cf019a02fc033806500c64edcbf381f10bee1eac38582e31b61005e00b80190c0e04d2058c47308ea141c2bc873926ca1e02057c3a107a101a62c6982680b314b49874029843a1c3c52c40278df65b42012c6011f8d00660148a41016200a400c8a2d0b3208a401289d10b6a08a41168a30803300a40588229002e01644d1813d01a202fc00c8527004e555c51585f907de136c09580ae80b302c41148029004a274400b90fb11fe23042cf892701a202fc09f852700b228ac1f78a3d12f242d48c740598d9643ec47f88c111fa1f042cf822900d2019403180592816376437e850f2ec2180427893fb03ba37e49498249045e217c6db94a31c6104fe01480b1045228e4363870b004a274400b90fb11ea224c3b480d1017e149c37086fb027e08348778745146242d48ae413f80ce018c7df825124fa0e3c2879273145504f63838027819e02fc171802900ce018c00c802704461b841284025816200a409e82291462163403380651c1208a4066802506ce0dd4a1986010c1e28cc9ee812b02f904f65168599045228c481c88f7111228fc00b40b18b1e00a600b80290bba04f409f85850ece5f3447b88ff114e230405881470bf217ec2f98943125e254c30192e121a64d248a6818b09324cea0a3c0b1027e04f400b97cd11ee22243b38585005217740348063128e16bc76d9002816304fc09e801701625f3447f87f711ee22242c28029028e068c2d7822d13ce27642fb8f80845b019409d8ef71b720c520d1c0170bf617cc4c289e703be04ec0ad4147af9a23fc46088f5112616143018533231e4574c0a89710bf6276209fc13d016200a400b80d1019a01944b389ff0b0e04ec09f8a930c32180c78885570b5d04fe2f985f7200d04f654180b10052177400b8025003204f409f894f0b3e5f44a1988f711fe0d9c44488c10c56051c2f985f7025d051e0ec80170b3e051c2fd85571b5a29820a3c025003204bc0d193f7028e5b344ec8eb1140d051e4f38eb1141d04fe00b8147027e43ca0a3c029019a02fc0f885f724b904fe00b859f027a02c401489df24ba36b42f985ae827b00a42ee801701a2033403280630c3e253c2cf97d111fe230409e925d14d6431209ec0cd017e019403185f30bee16bc0f887fe8163005c0338065066e0cb44dd836701622a0c4a78a7d0b3e515a058c0cd01a20cdc03280670c3e0cb41b38029002e02fc031813d12ce02c430385fb03e2431209ec065066e019c196836725ea005a058ca6d095e2a0a014c623028e282c00b80cd017e01a4033806500c600a43588de5045a04ac0f884b90af2119c058896712be24dc4a7892f205217ac09f81db03c204f476b8db31de63bd4778822f09c24b2209ec93700d2019c09e8fe92d523ee47eb83890995) (q (ReplayFast.packedGroup 6 0x275410691e1146928ee3d0879f19c228d4a2f9344946b33843a08cd492cf1b344b34a2f945629aa4b8c70b04da594cadf871d0e3e28acae080d892cf47b4013897112ce5ad4a118a2f02562e442f58cf4945f16242d8924b1e3125c601391ed12e2337c4b38bf906c604ac5c849718f4247b4626802712e22fe41b18b91146a18045174a3585de23d486e917d06ce4654ac38cee945f2c4451d876308161e146774971804e47b44b3c96712c233ea4b6c599153d258613689612ca5259e47a90dd155a50924afc95f04da2586389961725cd257e1778127266205bc4b8493397ea310a1a4c36106d658fc302816306922462492c1c7233e07c2491c363296523be66e8b0f0f0a33b23dfc35f29651ab624886ee862f5b24302860f19cd042e05685fd0355009e013810b19fa313c649875d0df60c5c5ca83610d9e33cc58a8ceb0b7704ec172836b0b7623ba18ac36b21ba210418a917c8c4704ecb2845bb90761efc42183158c020c54b5643478276183c3df431582c24f72085c6cd068e0c5c2dd810b004e0dac18a86fb0c4615e435685390be60494aff848b298d1ab637d86ad0c451b3e0b185e51c051ab6172876923da4f64a1188f711ea210c86e88392d5a0ad42dc8ce48c471da43c087c725de23dc30088432d5a05842dc93dd171a17ac6764347862e042c62686ad15c6311c37d87631fae4bba085c317021616ec5a8836117221b04b408e8317261c4c1a345bb95ea40a418b892515ea47b447f88c116ea323c8c7860719150d1eb86870b109a1b84100961e862f04ac01343159622184c674410b804e04ac18a4027afea042c18b802719c633f46278c930df61dbc1b585bb108e477cb6f816104ba0d1c5ca85ef2e1e1c4c38a8cff0c8e5f5437b970d2b3a335c23d86cf17f50d1e67186fb0ede0dac2dd88470bee16241a345bb92421e8c3d894250bda1c4c67f985d19ad0d1e1b5876f23be5b7c0b0825d068e17b4bea8cd6868f1bec8ea89070c02223c2ea8ceb0ea65f2cbe28cd6804f1b341a3831702165fd401387630c4616ec66f8c4506d61bec491884712421e8c3d8942530ea1c4c670985d1995248e5c491df2dbe058412e892330ea5f546654923adbe09748ef81612e1e212c389871510ee338432386f72faa5c3423d8ccb17e612c466e45bb82160d1c18b80270afe33a437d8b8b0bde508a013d7f50b761e1c47b88431246009c6228b892dbe1becc0f966f04ba3384c3a86472f8a332a013c78711ee009c1b591990e261e1c47b86fb303e26acb688b9330ba2582491c84319be31345c891df2dbe5b440b0825d2faa3ee2013c02716c916ee6488c8916ea1bec2f789aa868f1b342c4834702160c5c2dd8923188a33643098b0892471e1c47b88430df626ac2f38c4b23be5b7c0b0825d2faa546a2ddccdf189a257c1b5981f0dfe466467d89ab0e2617b43238e3519a50d1e18b8c91191224941a38c350ede1bec97785e7191d0c5e2dd831719260d845ca43178b7660ec2dd831502160c5c1b08b891722259c5e843178f421e7c6488c890c461d0418b87868b77042c2dd8c930b121b341af8bfb189e0dac4918b150b6a25b409080ad0e2217dc2458a092bc660f4c3c81512c42066c3ff49238dc216d4848896d070a248a2ddc6cd021616ec2c4835f0bee257c51a8a2f188a24cc5f94a358f0e23dc1af87a10f3e4d141de8a3517a30dac3e3860123321c4c3c38763127a23d486e90a919a260e46664a3598862f440568a0892bf17dc51d8c4d17f224ce1b591990f8e1c4c30098812b8e049c17345bb992232241a38c350ed21e843cf8787127a0c5e47b88ff190e4d1446083bd191e1e848aa952d12be1d4c27c8e348217042c18b8c4f19262e541b5836112650c5e36683170b7526d637d9422862f042cc1d810b062e188c1b08b8912cf16649f9462399120d1e2cc8af4862f042c18a831706d60d84b5287c6862f042c18a87690f020c5c47b4315986a0d845b2410b8d9a5fd4085862319c633f46278c9319e61dbc37d82e506d614bc2f088eb0fd6437442086330f620d1c389825d0de21c2418a4623821616ee2c497f5136a1da43c08a350c460dac3b4878111ee210cbfa96ad0b76336c75885b9289916ee17287690f0223dc421834704ba5fd47418eb10e26259c2dd968119e2194e323934e8b771e0447b8889206e17842dd86532845188e6448623191928d647b888919be4efc67749b5afea313484f944c8217042c6278c9319e60dac51a89190b1226d251ad63f19f126d64da8ce2821747b447b810b146a2fd491985992c192fd6622859915c528d6624836b062f222464493bf1919042e2c491ed11ea4374852883911ee22243d0879f18921da4857835f05ca0c5c9d7830f044a1b8486b8cdb17ea28d49a2810b1d623f8c7b38227245e0ef41e683c12b3606fc678871309e246cc51e95b50d52036c27d8526a1af47b447a90dd216a58fc66e50b5b0aa47b2857cc8d2c7e323a624c889188a4efc62450a599223134677836b2c7e33d2499d7f519c633f46278c9319e62e5449986fb2149427e62285e11891259e47c88f72fea3ee444f896719b6590c6654c43988a1d046214b8b97162e22845c71d0e3e036282cc75d277140a62c68c8a988f313c2c68c46a0231ea415550078aa204946ef87589fbf141cb7a4fd796ca) (ReplayFast.packedGroup 6 0x601c55d52938aba49f629d8b64a057092c8154f4da23a5caa394cf4d0e5149c628395e2a4db2f0c1b18c28a4d749ac5c0836317d549ae1af836116b9498e608836317554976a4a875895932b241b18adca49b565cacc52418c92103c1ec853f2da932360608c8ca4732c5c2c68d00a467049429d897aa4570a6c96f5213a60e190c5b2519f829e243c0e283988b2f14cc30785969f1f5d1c3588f8ea1af0884a9a4f8f9f1e103c50550afa1ae17c48574ae7a33e16442cf8ae685f34fd417c85f10bca340a8b6d16d0bce17bc5e2516d9a7e17ac5d64ce98bbe2e72621d16d2ec633a217cc7a127ea310c17c4f7986c21b3a7bac1df0c613dc63b3876918d93ae67bc8f751cc63dc47b980bf1d71482e1f284daa3f71aa4a0e86a7272656ca649d467192547769fb92e702d609cc06c4cff8ffe33fa8e5c1792396175c3ab8e7ca39705e42ec46b58d6a2cca8cfcaed0b3231828c8d3f119231814a1e4a35946a324468f518397920d8c617516daec62eb25f6d16d16be0d845f6516d86c60d7c5c1516998fa1644632515d80660084097514f839a0a328a4d14918aa17b463051498bd2179c628474b87921d2a8a0c307024e282a87cd0f90bd617c462a5091a12231842f58b68a1fb43f418351278b322ea288bccaf0b1a2bfa87ecf9b2f1143ee1bc92e6a1f32d9c2f48b6c91df5cf44778d3ca1e717c4a624cf799ee0a92874c7132dc50fce1f983e3006d438e38892729f2f0f8c714c2f116c927e67cb89f91c5210d471850d98be2179462950d7977a178c5cf50af8bca3462852c70d22d9427e9058f8ea12317bca4f41779ca205dc9684673843a19ca814c10f2c693fe6ab794b90bc230827f1c3e12e853f5e15482a501ea3f327e9d5d5025d029605284d68e4717ac3914fc78c8614ec8a54fb98dfe1bf46034fa19ca2174a673cce71a4217b469f4f9386f60cb27b3c70f2bc919beba386b10cde33be3218cee84771d343aa87532322043c0a580d303a208ea7a7c5af08f13c6606180d70a493b669c591690a493a8e7518f4f03123e1a701d39b1f413526ba386b1133a29f4335423b8c8a08ecb314cffa83641fa67dcca30b0a329a67bd48f054d33d6b358cf1824a25ea677c64516c933b6241861e96272c4ca4c8d2e99d317b45d04ce78bce17a46844ce58e02344a670ceb7242933761ed8a0e99b71c04ae94cd1806a00841114ccb8c0e4532649d4cd1ab932462f68d3c991f4f0c1964c8d83da17dc0b68a1e99171afc743420984121bca644c2ed066e59acb4d832e990f59aca548222989b0bb48fd4c4b8a7217cc624d5ff02221762623d2a50665310e2f18ba6986b14e43ac4bf992f22a4a4f6c9ed12312fde1f480ab09a52fd66959014937700844dd4bf39e4e4fda5b2c12d16c92fc630f8bd1839e176204fc5f51db2174c04f8e50972b0bd46a483589727181c60d4b9189a2498c26b4b8f8ec6177c302914c971b13d4aca4b8b83aa03625c4c11103052e1e17a837528aa525a5bac70521d12d96092803696a314b4a364b138b1a15fc5944b11874e3a6a57ac2351fa52b8e2f38607150e222498e47238c0e1d6c3914a358bd2179c68349d38dfa409a4d2c2b127d126867288db68e474c74391889e8e5b043c19947238e5a1c8ca77496786fa0362499c6070b0a383a477d73d0bde2f0a0cec6cd03391656088812e833b009c90d91ed11ea43740ce96b512ce24cc384859524e616cc096812511de44cc1c292e704ea00dc4bc80ce91df1d8c10693df11dd265e24497c291df43bc97385b586ce5f5a2cac8ef0dc216d42ca90811b8a564418289719c8258acbbe91f7208123be01389330e1247b447a90dd0bfa43e4370812b0ec60cfc2da859521024a041c283912082424497393f7232a3e2410092eb30f6403c78988ef06165a3c4e9837292670674b5a8933284628d47e34933a3da23dc0ce89670f42147c49986e10b66077485f897112462e1c5c79557157d25c65f88bf6926704ac0138967033a5ad437081870a3e0cfc2ca85b5126642fc84089710e261cac8208381232a185c7fc49718ec64d9c9179427125603bc158837109c626944d0982092bf1244be3419d92be47b447b8967004e1d6c37d819d113e23f43e089711f8e265c5c985eb19ed2a762cf896183be5d820cec9670df6257c8f688fd0f8223dc013870b04da25c40ce9323132e1b645c98cf712c20bbc97392732bd22c4c0f883851477077c7bd499784da4c8c38596532eae1c4c38e871f24da513c515848905aa0d5c73f835a92c309b4991870b0f4233dc67082ef25ce4b742c893452bd20ddc4cb8cf1077a120c1e3419d804e09b44b386fb12be47b447e87c112c2594cbab8a9d033a1c4c3d3944f245e509c16a83670c0220ac1ab835b291e013c17d82fd01820b9c0bf4961804e259c8f688f7119223d486e895f12e2258428f870b0db2335467b812d0a1e5ccc182907a833b09b437d9653153a1c4ca27922f05aa0d9c415835b0736013c0ce497191fa1f0447b88c90e2a4db47c9944e92c309b4385896125ce0d9ca1297d719c255ec66a495f804e259c8f688f712e21d6c37d889f0bba257c51ac12b2a35257e38593ad12bd25c60958589004e259c8f688f711fa1f0451a975712e128d651d82d5146928ee3cf8763289e3b5438a8507147528d63cf826d1f06)))) (q (q (ReplayFast.packedGroup 6 0xccc84992252b3a16243ff93cb00520864320870724f625041ca914f22b2497cb2b912926b627dc27f97c5096e4ab47514941866649ec1de87070c82424c2c493732c3a497c171912913ee040cbe2843d295e2b4455f8b0b16121bfc1b18940a79748941999093272f16247b05343a132442cbde864d2261489619990930b61444e3008e22a1331bc4379808f0451424e19e85ad22410cce1828333213216c43708665043a086476e86df2126162488986f1233b61bc13b51138d1e4f3a84cc33321260cf43da8397038e16b48c387950e9e1d443a6877723ae0dfc8899225059619943785093871a03fc9b9839321261b8436e87770b5a1e52849c21d24f2595a199c3331c5a1b7c76e9397060a38b42c485b1072a46749e74e2d867a1ed41ce4333a6e60ccc37086df1dba0884b2b868b1fa50cce19e87b50666461c3ca874f0ea21d34a67821d22250cce19e959d0f6a1e247168333299d38b63c4821d04361b743238fd28883427484c84411c593ec619e974513993e768fb9343073537a67ce93cb1bd209247d84f9d9fc2424c7ce55e580aa3f4aaeec05507f538ce0388e32aba71d4487e4ea3a83610f47518abea54753a434e92a2ab9309347f48f631dae3fc47f6856d258d2446252891085033e5473b82811fb157068278ef906163fc2ad9c33d22414e5e19b939686670cf4a5482ed06660cc4ac882230da2582aad6c3610b2d466e8cd919d072d557684e8e412c0610dc81790bea9df0fdc28f83ab08794ceea548595292d3e26720909d2c0610dc85f851f30f253bc92c814f2aba3e241948f132676431aad5c43724b242faad3c6cb21014976180925c9c8b39141b18aceab3b492c176950cab2b0bb4623c77b065e0df4176877b188d483e90781f0aac71a4495191312b2951ae370821d2556035cc3450cb957e2c245858ad1161a0d8c3af946a93f3558c20c843e885327e421442a3866e486c15146c39c825df4820459d8d863d1a2c5c58b0b3a160c59b458b968a162c6aa47298e52432c820872b217d566e262927292fb035c4be55998ada41b24bec0c5227225f2acbc7550775563658a8ceb249656b46275397a72e1decaea558b8276320a66ccd330276319a212c42520b531165848c4502763362ac3cb371aaa077c5dc556f827631faab4c5ef0bc22f02ab1d86928a20e728ebc0d723ad2f3e0ea8bcf2559556eaad8738aabb140420983290c3154e60808524aa1b0c1ca81c053223153e61f586d3060a549aa7ac71520da3fd433d9088a9e704ec77350678c0e388a212ce1b084a419a547c52d151e4c3a7cbc6671f2d36f69258dc51b7953be89c9450a9b704ec76b5007a4360bbc0969006a8db15648d349278df61d7c1b182112ffa249ca364ee79dfa3bd43958ee6a99f0e74bf483989197232c6ec54858d6618d4a4248b7916e1e0aa66c5e90bc617c45dd54cb992e180c64d54c796aa17c45fe54c5a98a17c42f18b58a98b2d4c2f28c00a97352e42f885e316f952e664c85e516ed52ce2f285e31739529e5e285e51abd0bde17a832905ed528e99a8ddf15254bbe3b3858525dd436686c8b670bc62daaa4fcbd50bce2f6aa4ccb6d0bca31ca61bcc39187a30fc4a38c36a92b529c631548f82f60d724a5c8c91112252a8d8c50f0dfa3764bb0940b0e725a5c15981b5236151de2bf893ca5f314b497c546f811a02241545467ae36036217cc79d05f14b8697095690bc23572a31cca7127a326aa2fcea72eb5515e6ae85e5178551562f68c02a57703a40394045808a4aec155544d8bd23252a1ec21d12ee469c18383dd07da282aa19c2fb04d2507e1ae95e924013f8e7f1897b13cd50764ce854aa4675d74c2c92332dd12b165638585158950461f58df8a81f1c341f09604a7f7282c1834f979f2e0c1a9f9c3ef10654fc61ec93e3a2824f5e10a8066a7a732542878ca6a79b1b6c84053c9a33a080497353c7947a28c4af153b98bd626aa7c0cf81238128ce4bb870f14654ce69258f129467049c5194cefa6725d746774ce999d22e6a6fcc125025a37e2943c9770e1e58dcb198b6493870374943419d8efe0672205c9c3081503464e180d0928f16444a3456f8eda15ba711c76b1c4547f606e91fc9bcb00b46f24f698b0a3da2934c0ed24d14dbe076936ea58f039496349e79fc6279a031c64b00c503360e680cc8cb31bec32c4f858dae3e129dbc3af31050ca62fa83289fc7190c7f14f078eb63c1a9d8c3252f314e9e2ef9832856b1db415a52f98bce4be2706c33b1c194e862fa9674932301844c8539785da5e2a006c05d0019296690d8a58a50f010c943539583765a0a86fc0e321bd388e3628e229c4b02347124de5803e37929c4c0eb2f254a2e0da928a900706ec4014a83a9fe2a0a9bcc70b2e654dde2fa93d6a4d31384934536f836a5b9a258c70509613b6e4d88eda9bf325dc6fc4aa1a9fe2a82535d4ff14d54da65169140a6cb0154937503da6ca0d8481e536596f20d7c5aa535586c22d3267dccfb0afe166457d53538b1a328a9a4cabd0b1a2dea7aec74f1eb94d061dd874f0d554cee0a9941aa65b536ca67532b9d424202990c3b1263f01541fe531d8bbe17ac5de530796de179463a52fd9852179c60852e1aad234f296fc36b300d409e0ef9026a5ab26ac8fa87670ed253c42cf8ae8a5830f6c5b252b596ae) (q (ReplayFast.packedGroup 6 0xc141f949f99d860e3477646d1a17e1676583850f161d0fce199801b0b3a0a8c19e8337024a05341f986d08b670ccc09685b30666006c15181250a1a167401b83ab1dcd16ce19985590a191676151833d1d461b82286c01b05460cf419b83330a1a04940a6859d13f21b4400d8333054649f42d985b1107d16ce2ce801b067a0ccc151850d024a16cc4fcc12d1bf91b46366867b033a313c675813b1da636f412782451dda47dc77045b3a4fa16cc36849f784222dd23c9c5f112451b46199855d0f521b42372c36b05ca0d1a368c01b067a16c40ee851f1f8d16c600d833d0b651676286855580360cf4bed86e08a1b0c1400dcdc5003510ae2ce90ad085a41a21f1d49706ea0f16793832c8477185c0c0941b217904d609a87e8830314542868b1c80370ccc00d812d060e0bc43aa87510eae59ac899812503024ff411d8a31078a38dc3d290a51f7d0f162ac855b025a0c1c178870b078a334c74a423b803644ccb3581811f624ff401386cd17e6006c0c08fb10b65060619981810dc226c47cb97da83030ccc18382f10eaa1d443ab91332cd61ed4bf190a50ab2155cbed93e726ba1b740118b65030244a434686f704ee5aecc3795a283031d543ab83bb0dca51ca00dc33307c615540c0801b00463bac11d80570ab256243668f9b19a2088c9ef87091b9608a437a89f703ba39ec30d842a80370ccc2aa81810476015c00d442b9ba6390211dc559224106062aa833324f60604366842b24f633442d981dd047620cc72086471cf604b46ea93df13ed10ae3858e0503ba42020c0c55524f60ccc1f1820d0f6a273489089e32e0e466c28f874d025a155c9f3935d27be334405b86f913ee10a42158e8b0dca16c433b81808aab0f8c19987930cce1b8436e8cd50da215549f3479386660f8c9258c8700461e4c3708edd0dbe3b6c10c866116ca0eec244849108f61ef437086df0cc21c1c76e85b303ba147c21f8b0b149a1ffa3dec2012d1a595a3c9c3e3190e0ccc92587b52e0e466c36886dd0c821c1c265879312fa147c20c8b0913f2185c18b8abf0ffe61bc9ad900b0e421ef255fcad1160e529455f4b0986660f8c64386d10dba1c1c5844b0b960e2c3c585946516191b463da919b0c8e1ddc66a86d1200e33444be9431299e24941cb80ff24f1321e199870b043a1b8436e935d0aae33521f1c3332952321c86590e70ab2006c89189b107c633d2891d4a90d9a5a6cac4822327be56543848dcb0c9e56bc73d86f50c3610f200dc3330ab20494385821d042a1b346698ccf03ba147c00d83f91c8208a41d58dd32f8e312c73d50e78666321c865927b21ce5a6caca85b30475439e17694a906661c2c10a8e050476191cbab89bb17f1432e17686e10dbe3b6c9934c8785da461c3bc85570aa21d6489593e70c82321a852d6f12dfa0e5a1c4c3891be5008e90d8022a13f0b8c9ab5093966e183c59f4fc7a6b21b342208e41086e42fa7c4c50f2ab51aee30b843f2bd5162e02b83f884771aec0968303043208ec7e3858a847708ec8a5874f12f25be406493908b175d345b241dd8b160772775c2191d470f8c5b243c5860e0bc4b359133078a2d9475197e30dbe00a435d80272b5e3b9e1ef851f08793a8ea3685b30dba3ec274ac7572cd65f8c2ae86e10036427a740d86f07291aeead986bb106639ec2c5955c9cf7077418b8617218d381658485b299a7156c6694cd58f6a439a669c3df275a2d925f9cf890b1753ec2c54b098aae4d720abcfef02ae3b5a212d1c3084927de89494e90ded19ee0ce8b148cef19dc33c867b20d919de7f486771fe916c683d905f094a3a52215ccd500ca334a199cdc50665105e9ef909886670cccb359591082e16c42c4842b27fa12f636689708857105c37083332fb610ac25e8edd0dbe16242d895e512831a4c6f444bd8666105c37097db26ca1c1c94084bd231510ae20b83330dc25f6c76e86df26161a2caf24417866616b4bf143899fd210ac7f6433386660e2420b8305212616c499d93c900a604bc08893f7070e432a1c4c3050666105c84985890b624cec9e482ef243656740299591025e1ffc08893f706ba4cc41b3972f1cf64f3c32087071dd6462c1c4979b0f561df485284bd2f6e040c2ee8941087a3a8a4a0d2a326e91a46bde86f0882f0c1420b4661a2521a34985414982922fca20bc9410cca19843338221043a0ccc20b86df2b3a16c42c4933b025e3f4c9e481110d224fdc4fb8a4da6b64f3a4fbc5890b621ac43ff93cf28d649d421f85dd0f132c5458596871611105e19989410cca19843338221043a0864368935d1c0617744fb825d04e656740978fd300661e2420b8a4d26b6432a3ded3cf1dce38747028e131b86385474082d90f793b9e0ab8ee6a19715f49e74ea395a21bfc8654a4d841a38b43ff92ab087e2b4455f8b090dfe0d8c526951293ef4b9cb2b83772f79250637086dd0c8e1ddc0298fd286670ccc84989410b6227dc2c49123043208748ce8ea2a2470ccc84989f70b1225041c683370b621b3472090410492403cc37940893ef0ccc84989410b6216249e580290432467493d87070c82497cb2b912913ee13fc24584b7224610f4af5c31720fd4d6e07f963aa44b0b3413b4941860a2502751d27b0e0e190492f912913ee5f1425e84b7250210f418b8617207e42f439890c69283) (ReplayFast.packedGroup 6 0x2d2464198071ab1312e92686c125a931163608b12980b1bfc37d8c308dc7193c3714bfb8dfe1bec56e4bf3a5523382371c2290dc6023484c4b799ca2175258ac71516952c3e0b985f70a7e12442ec4b0b8eae565a584c64d160f373c32f46e384521ba437180c90cc11926324934095a31dbc3d898291235279e4f387010e062ff255fc491077529a61d9840d2fe52936b9882a493f34d1447049e798221c1468349dfaad234ec2f28bae932f1c2493f92250ddd25c65a591d31691250e381978492831bf437d8d2685771bf415d49378bd6345a3c4c75d22591dd61ef899724e51b46975890f06b11b365d78cab182a342c69d8cd9012a058c72346c98922312a361d37326851aee13b86908d471dbcaef467b8b3248e2334cc1f185a2f7c3ba982a8b6716bc30b85b28ccb430493082e68cc7323c1ca46618c9a426489887208cbf122493f4643ac1217522d9d54b20fd16c65d683631825156e59a84af165514360b5842a897b1e9c1c981aa8883387c7bd81531df510f637f86fd0df63012215c37927ed0fee2c6859f1a1d0fde244925e87e72be40ef8b78866738f4b188b8486432f2c6b28cc71ef2320a18bcef520960c2c7f6423b860229f43ac41dd86c60254a7e40719d5a5fca01ed66b22660dfa013cdc50036009c09585ac804f006c013833d0f6a4484bf19185249604ac2be803d0cca4d742fb81a70c2e33fa01ec027067a335436e9120804f006c19080710bfa0c5c01383e12e9e4da2013c01b06420c5c09581dd0476015c1fd802f00660ebc0138db730e5009e01383210476015c00d812b07f60eb41d583af03ba00f433d843d30f20cca013c23b0642006c038831702560774925805707f60eb41d583af007a1ffc0cd92d121020fcc01397372fbd0fce30b86c908550cce95490ad2b9e506a18bc3050477006c03885fd007a048411d974f13cd08ee00d812b0b120c8401e8de52cd612f2038c03d0642006c038812b0b12451ca8f823b00ae0874667866907ee4cdc017851f29de0fcc1998db7062e11043ff93d50da111060a592112ced0c5e00d81a70336176430b831727da431a199c3f300360c84095803d0476015c2c494ef228e053419943f3860a08ea199d5a70a3e143211dc01b064201c4095803d1466162411d855b024e53ba11dc01b064204ac8a3966b029a162401e851f0256547c09394ef07e61b2c4b8407182560fd201ec321003600f403885fd0dc2199c1f0974f228101c601e801b0256147c0ee86b100e20ccc0c0907680e300f400d83210dc2199c183875100aa04ac1fb83af228e547c518966b029a44cc32f86630ffe069c7ea929b1ece38da01ec01b06421b840958589007a006c33185fd0cce4a0419b87bd1bd100f619086e10cc6006c09585890cce1b7c8a380710476006c19b814d007a1eaa199d51b0f1100f62fb8187034e0c5c30b803d1f9d01c600d86e102560c842c486670dbe01c411dc38f024e0c044a0929c80e3006c370812b0b120c8433187ab0bee0cdc28f951f0dbe199c18093b7034e1a147ce823b0bee185c03883331c650c86220832124f514361f98b14887f191432180668643006c220843f2cd652a41768337043a086433281210dbe5654ab1868f0a1a4f0c0a59211064114363bd8c4d06ea24da21fc01b025614342c484410b62469c01193690b661e9421f97792c0a44a435d45b380361104489843f887e006c095850d2a3616c49258441234e1624358905b1dee563483b855b188a5acc3c087ff11ee3f544448e912ebe129466645b194d211042d8934c87e733ac62783f3304900f630b83171c7e3c4401e8f868b631ea4800455b960e2c54587954915a110fe22086df0a1a198421f450d8036147c2fe84410e1a1eac800801b0a3e17f4ba7987926d2156c36f44c5834a1362220c6e1003604ac2c4850d0882131419b8f60898b16240ce867b0b6613146758cf9189e338c2968607027647a48aa87271cf5143600d812b0a1a162437087a50f4e16c4b0185070b660cdc9cb45b38b12067433d8ceb19f2313c671852d0bce181c7d145b18a3e44a427a84d90146149a2adc7a70f4a12249af84d90146422a2aac4f50a4d143628697df0035143600d812b0b12147c3708441098a067436583372101131628f8942888311042628435086e3902262ce39087642fa1f9ccd70a1e33e2199c3811e41006e6e2801b060a155428684c50666006c19b83f30062053419e855927fa1b3433d819d189e33ac09d8ed31b7a4ce4127815913f1155628683f305e2006c19e83330dc21b7c10c86630cbe154c2ad855903ba15543ac450d898a0fcc00d850d060a006c19b8031029a00d400f82a3067a37f436680270cf606746278cfd19d604ec7698dbd049e08447768bfb07022a84a19450d80360fcc19e86e104325f6a262c01b060a0ccc00d83f3067a14342ad85590b6216cc35192370d9a131494081dd0d851a8e2d893fc8b6716c4199801b07e614342ac855305e20cf421e81dd2b5e1a8c2d986cd2c5516ce1f982f10a1a0ccc01a85590b6210f4ad785530d46104c06280d72c660b8c12845b18666006c1f9850d0ab2156c2a9833d0dc21b7c33181dd05e200c400f82a313be155694089408a1b0fcc01a8031003e006c151833d0aaa37f436685b103ba4274b0195ab1c810fce00d850d0b66))) (q (ReplayFast.packedGroup 6 0x508c62293028b735bcc0a680b10b72178c311859730c20ccc6db847b29822d3c3668abd06d642f48f98668969f2b3467e8b72957b1b3418a887111d61d746b584b11a4d1b366388c5b19062bcc63f875d0b0e409a311c0b10b721b342f18761087a1cf43a587a116c60d841af82e506d62d5c5ad8ac50c4642b23a5cc4b21f20c5447a96dc8e7b10f43ad9117261223dc47f88f911824d0436386cf28461cf4bfe8e4517ca53845f4473d8d9e2af45a78b772aae4272367d735308d178e9fe86d3003516e60a696f30e9616e419998610642165e6208b85160a331c65a8bef194204ec10880951c910c862f1832117962f045b98bb917461d741b595ca86435694190875d11d620e43678c710b2e31e2367c2e506d61b3c7e3831086430c846418d651e8e1cf41b58163108916e63a585b8959f442435445b9887a1d8c65285b916c63cac47a883911262b3c1b0835f256916e621e87631b824364a6290af29721b043c188f711ea20c442188392d5a4f6410882db283616e414898071d69329621e8763194a2d8c79588f511260dac567cce126920d8c567858d17c933863d08ce11c8a0d8c5f3915b17c9338655e8b7b22b62df2652c43d1b8243641b594b88e9702c401394f9060d1a8eb2b930b04ee035c75642f98dfe1bf45f040b18efa0be43668ce12642009c1839591029a04bc8ae823d008e02c4a4686db2d9e32946e686a30af20944751874b071a37b2058c7632b2208f4013877d0db65b3c21e80b099c31df417c93d50d9b04b467042f983065bcc7cb86cd004e56440a682f8a72f2ee465a834918e11b36013812d1f2e1df436d8229045a29d429d93b7272d0be6097915d047a011c02a82f90db65b3c6e685790d9a5b3c36d843d0efa1d8c058c25105aa4884ab080b09f2f1df47cb8253004d519609082ed042a019c6d684d52b693f861268fe0a8c70304aac5457854a4e6c6f44f978e0e19047cb49f18ece27c2a19ca0709b550c63479670a7db465c23b53d58c825794bed53cb8e1608a40468a4ca783034c9525397a72e37329d6c9b112f65f6a85ed0bd2a01206e03a923b054d07de40d81f68d331a64af95397a236031407e956108dd4806900900b01824f029cac48501b14de637f936585b60a2a9acc6ff20b54d565ad8b591ed22d5a214c2ef283d067688494d7085211cc0ce53438bd2179c5fe5341993a32fcaa48bea87530ea474d522b809e48aa99dd4f125554ce6a0395b6a6574aac63d513199324cac89889472a6e325a995cca32a6e2be298ecd3f127a348296ac76928c54aae630893d18a94a8e3b496dd20b623f45f4982d17c14a765f18c952a92329a6e2c9ab1b8a47d2893d78d0b3e449a949c787135623dc1b0916916ce52ac5b74c3f960232fc2cf8c3e92031da4172890096c72d8c1af9354a50f504436f9286a4e708bc65d51f784ba11ec92f50a5a14a34ca8f4c6c5198d178e8f48bc10bc62e8a8f4c5f10bca34723a0cca30e82325a8e1c6d32dd930fe65f8c3f1702327458096dd03be23fc4609760a2573a9c9608832a22f44ac88b51a7995e0d845d9519d8ea63824338519b98e22dcc1428af2a1cf08f4a0096ee958b2b142cf90e6a30b51fc6a2516998c643945b4514b8ea61bba898cb0129562bda1f9cc95194e0fccbb04ee7940e134a76ed8572fb51a8e3518d45179635bc6ac8c83169208bc17282851dba221c41c8312994b32d46558b050b023b9a64ccca5195a51dc64c512d860e08545b2512b8b3e161457d5123b02e2bec4b08c96a2432bf464c896116f9439e2c68bb2a197307c04a8d14a1831c1c11e87bd1edd42fe9dc8e5f0bd22d4a74ace951aca331c0b18bcaa17b42f42cf858515ad42f656d858d183142b67228aba9ebf403c7e8962b0486479c8204ded84223d7c76981531bd942961e48d149d6b343404a8bb08d9b1d2c75186cd2962152444688b91d6a18bca0397769d6b2f2c6b28cc71dba3ad284ecbc316b641de3df8b7e882f3e6c20b505b85b64d9a75ac1631d691d2e3a58b48a00f1bfc37e8c08a0034c74a2b413f827e5d826ebcdd724b936f637d8dbc9f9309b4a0f4fc79a9e04ec59f4f9d8b5e11d27cbc3b10ce13d9e5e585eb1ad53d86a58854c9df7070c2ea4eedab766042775cbcd0be234a255fcabf006d391e1778e470b393b9e6648ca1195652146634ee1982a342c04a8bae8e972bcc58282e515e62c8c5a58b37165a1dcc31a852d0e953b76ac58d589d8735142c98d6a9c6704940968e329d4730246198c15290a30c266cc2ef2436336274acd6b29be359273dc2ef1c8f4cc40d08dea9c83532c64c459da6f201346f54181830216721d8c3b11f910f161e283589c7b16bc9954abf9ca22afa583c229160e00da356d099011a08a435680369c730494096803707624a4a364c6c916c938de06995089c673a9c6704e0f8e7e1e22702c6350d0137f628297f29bcb1bfc6174dd58b7e43446e9c52f1a5d373e21e9491113d37163b2876922d136f637f8c289b6f14e42f9812b1891345e360893d12da2bda67fc5ed194d1dd690d812d16ca1c243ba4c4b9896397a67ec5bb177133e6b4b860b1c1d33d6083939499d71c043818c0299c709740b097d499c308a461a4cd9824a04b466bd27d0459334e1f2967a999b2b342f58b4498871c546214c8f8c021c4c8544c87998e) (q (ReplayFast.packedGroup 6 0x61c2bf8323229254742f085e702422c740f485b119363a0c75886132c0e0dac48084f119e916c6177812702e6005c11643238afe1d8c38190ef0e8a5542107d491064503ae8f688ff11820cd43bf95b7041e279c6078bd517fa2b549a18cf9284616c40758be30c26302a075c187135a26bc60791ed11fe230447e87c1067e1ee46ec940b30a65d8438c860d01d61f9a2d8cad517fa25845aa420f8efe56dc3b1893d18062f4c2f3820e8a632b4c5a985298b2e2ffa288d1ed11ee222419a8b130a2214a469e95491a0d14a68f688f71112144419a8b13146a14a4298975f1a2114c68f688f71112008c05883350e0a508c1af954903d232fc6eb91328a5347b447b88890a220cd45898a352ebe344451a8705284655249364511866a30a46088a3f1835128e56e8b5d0b2e306a1e0c2db30a509968f688fd104a23dc41882db1256551ca89825b0e2e1c6413288f3110a20ba1dfc7ad13e10c8e444892329021522107caa717fd02de1e4865c816302c43bf80230256006c09582ef0efe1df466c8e3304ea10a2058c3350efe5b3c8f688f711920cd43bf80b116264ce474340b18ec647b447e87c111ee232419a80b70162083c98e8b2b1a12555c609420fa976501cc228bfc8163008c013841d0162061c8f688fd119a23dc19a843d1bda0f341e0820f22926004673420fa3da23dca558323067e22242a48dc50e8a14c48778211041e26a44d387b706c90c8e464832319ce301c3df8c9e8647501c1918be0816f0cd405b8d3d1a0e552460840b7866a28d43b191ed11ee22242a48745066a02dc6b48c2f1a4a555c5a340b7a3da23f43e088cd016e4cacc228c56847b2f74b408bea816347b447b83350efe006ca48959105de08f436896f30162449c58989232b6d02c6a4891ed11fe230447e88cd11ee232419a84a30162279c6e28ded0b6218d4a5d940723c233e49f08ad517aa2ff44d78213041e077cab383bf0c62526c38d851122c102c6a4891ed11fe230447a883911fa233447b8889066a1524a55854f0e8a1d2405890ef0422300c9f08ad317a63a5460340b1a9220cd44a18ceb0e0602c432b93e1180e559c1178e691d8e077c38d969321be18c2251c4a31a7a279c5d592632771128ea4891ed11ee22242a496870a9e1d143a483a5094637149368ac9230647b447f88c119f223d441c88fd119a23dc3ad8ea32e5a263c4c68b6f2ace08bc38d8683061e10143d688010a525b4c8a64ea3a3da23d441c88fd119a2d7474a8bdc894747b447f88c111ea20e447e88cd1286128c5cf8d2518ae347c74ac22f2ace4c54a1a44a38e0a128c5ae8f7518513916045808f0bad38e61b593d89bdb37b46f78ce69bdb23249a293a30cba08446094943af0e250cbc14dcd94623e826dbc0e31e0133f638994c899c31c14a114ca58a724ae43214c878ea66102625d16f292e4e6c6254c5d8ce211943364c4ba8a60cb2119c2330d2119ee91c857f8cf615fc58c43ed87da0f7451c4c4586d658fa39ec8fd0f8223dc439873c969f1bfc37e8bd2957b1bf48fa4a758da6549a4bbd6df2971254e1b18c02924f2e6c5cc90d317391f162458e350bea5f1cbf9850501aa254a3a5c48b1c6a5fccaf884f9242916ae23085aa8e7b234c6ec854b88f619a219ac77f0b7204ac75080710b7228cc4bb843f0a96009ca1e91c308c2119438783350bee4a04a2b43358b7204ac3bf807112ee10fc2a5966b004e470ca1e812106020cd2366c7bd30bd19a6389930a8b735f6c038802728220f9cb35877f0b7109be1378a2e80e301c4311c02706431c1c7e14071afb659ac03883210b771dfc1d8c12b1d410cd63be83b080e30c84011802707ba4da41f6812114fa0f9c9fe87070f7a0cd42328de924420e3c969807086374e6c18d4321acd61dfc19085bb2fb5178e2d78de88b77009c1f385b886430c8489982ef00461dfc3658125025a009c53e83eb29f219c43d287a90efa29d461a8e39283e09bc2dd8367245e4f6438a91908b7748049fb432180461dfc00d8285804e0f9cbed40b78e2a559a058c7010e062f4a00dc0b7016216ec00d83331e0e6184a468907111e0a143aa875706663c1cc30948d120e223c3d188470f8a5694190866923360dacb6f91df23aa245412e81610c021c4cc384285970a32ac65a8285160916ee05880b730c20ccc2f1875d1692320c6ac8cc70b763a522f1d4c111d6241c46085e306420c545a78c7115e6165c63f45e3970a2c1465a8cc30b2f161ca7040b7816202dc2f14323ad022f4a05bc0b7003602c4013875705e21d8c3aa875106022d94096840f1f1e1e0c39e88f521ba0c8c5b1836106be2d6cc1c8b56864710f43b185970e96400487c94c51d060dac108871306463eda05bc01b01620bc411e8301025a02da2cbd1f51cbe1b1c92640b78db63efc8a18faa8163006c17982f1004e2674bed401b803602c4311801d016e043c2dc85968c4702c42f185b9afb64f549fe918b0da61df2058c125003702c42dc86232de60534097801b0b2f165cc308f07291a0ccc3d1889f10921f1448c88c30cd21b34adb8c5d06d60b9464382b50d8a429431746cd80b24b948528d588cd32cb469992df18cd006ea9a801a8c4716e4058812f004e435c2f1c763292210f42f1903d24d61b04795968711ee252c1e48b190cf62e644938bfe8bc7) (ReplayFast.packedGroup 6 0x1c04106876323da40ec47b88f51192437432e83c9120209b42da87e693cf2f541b18b68935f2944c2188c6935b5cbc21447b785f61eda4d3cc6d25ea31ea4c6c021004915361e4854c92ef1c4c37749738e023b54250936a92db2d6c28793549287191c54949278e2a1ee2480c7a122d230e2417cb6d06c230f240bc2db13ed1fdea6385ed0bde2d4a3f3c21d21851ee635b97fe8f6f193cbf54793a99a33a20bbc01d02ed178e38385e28e83177ca594723843a28ca32fc64d0cbd033e29d80ce8e373e144fd42998eae0a62367c76d0e451a4e2c38ae28d131bf44b946838eda606a032c6fb00c9027e05e809e8caf16045a846438bde25b20bbc0c702ed0b9e72282e6897312e41e3460d836e1a222f1c0d7310d16c63b6982a8b3f031476f45758c0261da2b8c08b1cfd14c616d8b74869b1614a054025af8e6034249401b804a1b1c00d40eb9cfa187a00dc02523da23f43e0834d0e2615c400d870b004a14c4a1b812b030e0d34389922f06ce509c30091ed11fa1f04b35876304f25eacbac82a500ea029c100826b02421bec39980eb211607b41cd87a705ce54748fa85751d062b9c6e48625255515d63dc8dc9102e4dba298c34d0e26006c8f688fd0f8259ac2b8859d0e26509c300922f0e1647b447b88f52f560a9496286eb0df615d497b85311d0643e4a1190e506822db4ab98b6a8a6347b447e87c10e261baca13860125ee1ccc47a88930d9e508c88b857f0a1e39021a6c01b069a6204b35877f066a009c29882d51cf604ac38591ed11ea224c47b87630df6167c76a85070b62178c42691090b5e049c09091e7146211c22f1d1ed11fa1f04a27871511ea43743b18e87263a614c68d8c4518b116c63bf8c371d4244c496a459f8242049c35645318256620438597ab2eb201d40538121045200dc37783ad0766142c2d78470869b006c3858fd7066a006c30698812cd60b542ce870b23da23dc421825d011a1bec1a686c90bc61d8c76a91ed11fa1f0447b88a71192167c8728531109a2b1423d85b1124e1294c29909717763d443a285be8a6347b447e87c1289e1c5429898531789167ea1191ed11fe230447a889311fa1f0447b88a70c86213488b857f08f6614c2cf4643a3da23f43e0944f0e2a14c4c298cc0869b47b447b88430df623d441c88fd0f821d8c3bf9491289e3b5438c87170c864394893929306d60b9475893af069a5a540df8083020e195c05d91bb02ce16dc3028f508caf144c28b8b9c8c871d8c76a949128461dfc9e98ea10e8214b468b460d80361674c40870b23da23dc42180272cd65eacbac82a501224b1412e86fb0aea0494364812d2582405c9e586ef08f6442423885790b62178e3d0897721f116c68f688ff118223d444988f7114e21cca1185b121ca249c9808bbb234e2db48ad8ac68b6315fc980859fa242448c493457f996e469c61e915b15fd15d6100877f1d42178a075c3350efe03aa2b8c2d5289d14c68f688f70ec64d9c38a8c9f21ca2e82107d1ed11ee229c3b18ca32bae434464c415d8db611ca075d39b23910346385826d25e657a48458690804b1b2cb3591ed11fe230400d833501d6347c012812b0945009619a8d1f18ae47b447a90dd1a0e03440128c9d30723442012c02525ba3462068c33518ae47b447b8843173e167406840eb82ba04ac075859d0035057619a801b02ba2c4c73d8187146a47b447f88c111ea437447e87c104f21bf4a11820f0a6215c4649940a8ae31c2cc298dd928160b5438986012f566204ae380a70d5914c663d967d16820b942b98d50841f1d8c65f8a1d14361ee4c29968f2ec20b6416e97f70fcd05762ce80eba3da23d486e83350dfa03acb368b6f178660e45da40eb866a30fa068cc9d06c23a0cb4096df0e26612c692402585de034401295928163383c8fa40698bda0f24ab6893c803759ac36580b101d604ac092814d2de6083c3b1875b23da23dc00d870300d25cb4562815d15822e645b382110c0e04ec877874513e105768f6870311fa1f041e0406982ba2c7462a8d0f173a084409d80691246063c724415d91921e4c5638ac517662db409d82110c5e39247698ed1094a5da4767401ba3da23fc460812500461dfc095801b025a377cb7982ef029a057429885118efe42f48f688ff118223d4449833f004e107433a87010bd242fc67c832315762d345ab87b90276181c43185710aea14d420343238efe42f48f688ff11820c8c255c60728150c8e4b08ad682bb1dfc85e91ed11fe1fdc47a889317b6300c6758adb18322d6c09d915b00d217c40ae8c21284630d40c68e491cb209143498e4a841f1d8c19a924d0f0623fc460820f06465524251cb1f173e165c6884323a97e347c9368ce0841f128c61440eb804602c48f688f70a2203ac10783230956314458b857f0bba5474646859f192a184c680459f824e05cc00b86428aff341458b859f0ec6314452191ed11ee1c0c10890ef0c7218dc47f88c111fa20943bf87bf19f2325417786d105b624acaa3825b0e32145c03691610b5e3b42255d1ed11ee2324075862f0e060844418857f0f4212ac16d82908aff47b447b80eb06461c0c47e87c10f7e0f048f6802303d2329c17781210b6234d41e18d2c86471dfca488923224e2ea4aa48b96841f1d8c381821121de1d148f688f7119218bc42183c9041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd045bd47e7a3da23d486e8b6b0fce2df4c1c8bb092c3254cb71871325e61c544fb495396d6249c5df442980920a243cf8027033a0fec8f688fd119a2db44c58927178a191c3f38b7f06d63d449ec43fb891617d47d683c705160fec3a98c4887f75f141fd826b1ca10a2e05583e914110676013804905121e8438491ed11fe230447a90dd11ee229c0118429033a0d8c1b0828b12a6191c4b086050ae650d42998ad692c32b642cb8c1692a747b414487a10852009c011819d06c60d8414588f521ba23f446689012dc61814a1a871515bd24065ec892718490a2e6108be905de0f0c60c419d883a1e7c024870923da23d486e88f7114e23240ce89010c8e0a2c2b987450a66196c1088b568517191c8f688fd0f8223dc41888c90ec612545ac892b0c5e0b6c10887130e7243bc9a785170c6e09741458bb1302a5a9a480c7a10f3e23d486e88f7114e222446488f90092254cb7186050e264d7c48087550c9e2d94b66896d260a40f2480d6e30e264d7c384877f0ae625cc2958e292bb506763d091ed16b60d7c5bf82ef033910a6011802700920a243d091ed11fe23043bf848b0bea12644b0836306c225f44808e350e2624cc5f291cb0851240601395b7120125f602485f5091647b447e88cd17b62fa449391cb1856191c2144961804e126424591ed11fe230447b88c912c225f471a8713126624ac5ab497d804e1dfc893890092c32d6c4b0892b0e265eda4b9d6e30e2615cc377852f08f640f417794bc92db1d14297865b04222d524b0cb5b280e2f124a9cb59280e2efa3f3c26d0cbe1c241e592f313fe1c4c055948b29d915ceb718cfd13ad10a62fa87090fcd0f2e13692ed301a4c8c5154289809247b447e88cd11ee20c401389b50ae615fc49382892e760dac1e593d90c8e4642144c2ef1f921e742c6842904220b6c144457fa93217ac2bf45738bba1e74024870923da23f43e088cd09163eb424c9091124e45b432397b72f8a0f2c3899741284e1ccc8e582750c0215ca24cc48b0e1214e41f292f72d22073c67643c784da4ba424c83c6920318e4245875326ed1f9e3a597c507f638d413a8e51285a422a31cc7530c9a193ca9684b907d22a0a2c6c58d0bbe17945ad458d984217ac5ac457f8bbe2daa2b9c507013e422a294cc2117ce60e460b45118a720fee71a932f0e26579a1e5d1ed11ee210c74196df04cb1c4c12e934e80931b1c0244025804a0d74248806f82f600da024c06f00360834132879f23c21e84328821500921d743b191ed21de23dc47a88ff114e437446083f30b1a5d5c28883fb0d922404b37911707950fee3ae8651009209948f688f700de006c106879f0ec643bc47a90dd07e614443d0874507f659bc64a983f1a2d0fee8f688f511261d141fd45118f421e7c5ce966f19350996328801b00de085410680490df602c43a0949128be1d8c8f690ef11ea43741f986c9126e2402037c6c70ca2006c1068049087a1d8c87787830e8a23d447f88931182099403783fb06c614a456943fb95820fec5b3432386462f841b18b7684cb006c1068651087a1d8c3c188f71192197447a889321de18e43a28049016243e413285eb15820feebf68b9884cb300c58e8d0f07f6184c132432386be0d845a9406f92a62e72024c6c7009201bc00d820d0e0247b447b88ff118223d444990dd114e1d8c81d8633042a47841f983230be259b4a11899f0d92445c2bf83cba2464482191d1ed11fe230447a889321ba1d8c00d821506465d5c56286c90a2253341e58abc8a23143ca058b8f0c0e2ec21e5cac5105e469c2bf8613158d0c8e50686c913ed01be38094912846006c10691ed11ee232432e83c9079623d486e8763207618e431b874700921f9c1f9949123da23fc460806f2cda0c8a1f9c70b05de4bb413685b486472be49a983f280df47b447f88c111ea20e447e87c10ec61dfc5d4897f1586449c67c8dd930a6502c38c82dd0f5a458418840498e0247b447e87c100925334a11806f05de14442b98363064515ce1e0896c8a2323d4449877f033a0d8c56d90bd17b630648ad8c20833b2eec1e18bb280df1c04a66942323da23fc46088fd0f821d8c3bf806f078225b492190bd231e42b2037c701299a508c8f688f700de59b41b18be880df533483b896c80931c0400d820d0ec60124a1185e90be225cc16d8b5a8093006c106870123da23dc464865d23c21d8c81d86370c720f2c1e4806f00a64f7c1828633009223d441c90dd11fa1f043a3819d25ce43ec1b3922f27b25f5c27887a512fa296406d8961061e0c4415e8573078214422b9c98906c62b6c2b98c18931326248b08ac692c347b447e87c10e0225841b1832317b525865b683c11699067600d80530a7217cc5b1819d0f4a533c8048efb194906769ef91ed11ea437420b97d70e260dac9514049877a006c668949d0efe43cc36d942317da0bbc4b0842927be01240ce91910c2e3a9424f90b892c31df461a406fa3da1d1c3a288f7003608343ad8dcf13ce47b447f88c100de0d8c6078ad52b7225824fbcbc516e22efc6228b82920347b447a90dd16ce2e6c5bb836b22fa183c5cc458d974259bc64f402585de09b499880252bd200cc0bf43bf975a0d84654406f8ed21e0c47e882512fe2d54561935905b61c5c38c825b00de2e948b0858d077e15ca3f3c21b0e16) (q (ReplayFast.packedGroup 6 0x2b5e24683db2ac92b063848ac114952b561f480a914112b4e58480a92bba2822564cd6d0bd234a2560d69102e21b8a55ecb310bbe2cba55dc7530eae5be2536c75d0df629b24f6c9ed1c5d2a9e38a93bc8cff181c33f4a6d8ee21c54303921e94d34d0ca2a8c0e94b314cc7a94a4ba65e38d4be296911d6e073c7864741a99a1d02521c709265e122c1fd481f8eba207a519c48b22aa28244cb801f2f8124de1de8a168f27179cbee47418f261d0449b4a1b941245fcbe24a178e12122c8aa851b2fe61d4cb48932f039e4aa2509d08b269d28361ec809093ef5c6405743df842a0f7c5b2499587b2197c244829704ce3b9a39fc73f132926260468089054d25b638584d51099249e09093c687bf17e432f83df09120a5c26c490199ba29b2478c70909120f64bbc47e7845238d231cc5fd015250aa2ddd6cf279916d613588ec8a8705bc1ae44a1961e2c221fdcdfd0ddd0fce2448036851305bc84c420f92da1d4c4a940918e1217f4b1c95b509124f8a034c6c7009204ac3bf8ea10df60a24385877f0122006c2d7878711ea437447b88891192086c10a820d004e012432894870cba18cc3a283f3077a1284107806907f6150c52587e72676184c687454391ea437447b88a7302a15cc68644a18efe17dc7d68e510682180475b938f284e446c23c871308e21b6c35682f30d0d083e3bf878711ea437447b88a70ca2547430b8d2b17ea431c9ec87130db6213423d85bf041e0dac62f43418bee571c1734289809216ec024812b0092150c0f680910efe006c1068651087a1e1c47b88c90cba0ef444494870e7e33447cd80270b5e0a24034834107f612843c388f7111201a432885b52656343c3098c9a8b6b60542f387bf192d150e048877f00360834328878711fa209447b8889087a521c39f8f9b0b5e0534144806906820fec294806b2b0514a618287fe87f72c74c0a8b1886830fecc0a8bfe85131dfc32880490122006c2d7820d087a1e1c47b88c90cba0ef4a43873f19a23e6c01382890a1a0d04250c2ef0efe1e1c47e88252a8e0b6c283825b00d611e423886db0dc21a1c30f840b0a850d065fe83fb0682302c2f48cca8513024400d820d0ca2012421e878711ee232432e88f521ba20c4a4386370e7e009c20e8187253a0a241af87bf2a8e0b6c14884a11f3d0a261fd8bd53072302a048c77f009202440958ea102561c442fe8027083a16bc14498370f5614a494d839113aa08049e74529815a09e40c389892496386c74887ff11e10a264c49080812301240958ebf051247b447b8831119214a43238703009217f43178211077a1c24aa382db1256141c048452985121dfc32886db0e061dfc8f688fd104a23dc46480272a8e0b6c31782110a0e096c1de806b1e9d0a2638491ed11fe230447a90dd11fa233447b88c9004601242fe802705121434294864712e6030c051851d285a135ca19812109120ef4518819d27fe09d42da452980460124294863917b630ac37d89f68c73009c02485e725ba240431c89528a532f544938c12851347b447a90dd141a284c1448bdb302a2f5a144c36b1d620a2429492432b1d284e5f4981517c928366078bd517c63ac41b5860505123032048c4db0e260244aa786f093f714748c649f78e1217f48f087b9041a1c4c899812726be279e84d819c8d5f1abc22a86a693af1c4c8a849b58e12035c2428209133f1c2424284f92ef1262e2078a688dc31b8436d841108e12626388897f8bfa4a0418291c092fb1e941cd4973a11625824b6c48b296d2586384934f0dde09cc9ca49538bfa122c71a941323965c8a49ec709091638d449e908b2fe524f62fe848b02da175a3f3c78711ea437437d8c9b290e09b43f3870b0b6920beadf8a2a8fcf47b447b88c90ec61c2c73d826d12b20834adf835b26da05ac845931c8c2323fc46088fd0f8223dc43992e323610fee607893d180506760ce8a388683143c5fe4329a5d6054417e8358854743b46f14289a332323c3e3419d84ea29aa024c6c70091029632387090bea0f1c145848b06526124bdb97c504d600dc0bb908b140e0292077d1551412147493b4049a3da23d486e88fd119a23dc44488c900920a243cf8027033a0fec1a0836101de1f9c31987550c9a193c323865b041a0c1c1518b651f921844b7196cd0e2a0efa3f3c0ef05120d041b08049004e06741fd870923da23d486e88f7114e1f9c46d8429105e18142b994350a662bea417c70911b610a41b091ed11fe2304656859715f91f9e077828906820d840248027033a0fec8f688f521ba23f44668a0d08521844b7186050e2a50d458146119876249c65d40ef85120d041b08049004e06741fd91ed11fa233407787550c8e3f243f340ef85120d041b080490f3e009c0ce83fb083a1e8438491ed11fa233447b88a7092a254c46d8429196e20bc50b8a1301de1c4c426847b29c6469a077d1ed11fa1f0491794270e6653b41b781c10c2203bc8864953941a10a43f3c82f124e3302214c2ef07950d0602482890f3e009c0ce83fb23da23d486e88fd119a23dc44488c908520d0431987550c9a193c323865b12a60834b71830705462d94b66871517590d06214804905121e7c013819d07f61c248f688f521ba23f446688f7114e25841a088db0fcd0d063b196e30c0a15cc38987b30a662134b29847b2636) (ReplayFast.packedGroup 6 0x35b461983c5190a221c37f8899199228f61af8a3d0ebe16ea44cc0270e1235b41e28c851572083c2868d67169622645a68d6f024e013c1f38489090a27ec5bbca2b03392d363628b4c91332264a9b8d5a969b084437f870911721f04317865b18960ef4319871313f6258251ec6831ab5221e6b685e70b7704ac6a343c5804e2ddc6a38b4b078a35b4b6b85e70b76359c79486050a5e300c44688871112141c45c9163117a2d343d2940b1a524e9c51e83e7077a30cc6b796cf0c5d2d365bb8d471ada2d2c2dd8d671e52221c86e96d717ca0764302833707320d9c5a645bb96ee351c6b685e72dae0f1419b85f70b761eac37c8a8f1ab516ee5bb96d7078a0484a54833705ea1e943718c490b5e16ea5bbc12b078b0f1477582f519922f34b358b7b043a35bc87288bd16962ddc6b64b7bacd6083419b83c51a522f3461996f3012a35dc29843c585ea33245e683610e120f146b7875d2cd652a44fc8d6d16f630cc9ef8223082e1c0c6e5871311d6359c0b1957296f759ac1068bcd0e1227e41e28d6f05ea33241b08ab907be5b3c37d8b7a878b1c2419b83c52cd527e62f58d6c8f27194409586db0d8a38fc3c989f91cf6332271fc12b0e2217f48e096d7250242023c9cd471a5217b438093eb2dae1e4a4fcc7a10f3e59ac642836b05ca19440958d470ede4fac4fc830f10765b5cb67934493f338fc09586c527d634a43d0879f1a8e35b4b6b89f930a538fe09586510496090cb6b86db1fa129662c38a588e5b0ce43bc8027301e30dc3964523896e148c91b96ab1cc138ce84395991df938a646d908a87eb199c1fa4e278d1e0b449c84e178c0e51a47174e0f8b9e5a125c5c4f7171518c60ef85eb0c61306653e9742972b20443fe810702ce0f8e2db861686eb301490f41ef83de036217ad16f04ea0bd41ba8c1907c50fee1fd85d286eb1dec1ba8337172938360ef91c696b70dd419b8b5a87c70cdc1f14e07acae4c2c88496fe9c071e84b4c4c4b8dfe55321fbc71318950f2e320942904da0fdc4ff83ca9beb164c5f24ded843a0cd26f1c36b3039377e38195709baf1b2c9ac4dcf91f25b7210fc21f042e00da6e4ce111fca09348284dc586d633ecbbf8d349b0b39341858e769aeb5f645ef4d3586d62c12695ce271a5609541268fdc9a57381c1258df49a33054cb254d178f4a55d23c8c7b50f2133860ec95a2989f27640d5417582ea10aa5edce171c3a16f46e14aab9ace08bc63c4a5f8b0a51d2501cc670bce31fa241cd1709062dcc1078c4114062f6c5ef4a0399c231fc69583bd1a2e120c5b98c8309161c2450195e30a0e297c64298491a6a319c55585e7189e3464aec8a069a6b12640134d2b9a2e120c5b9848b2b6a2f7c1078bdb1881345e245804f004d120e6418c7f1a2e061c6708d191a56120c1de8659190a191c5254d2b8df61d7468b88b91186212cbfe836117be0f1c6204483ad224cbc0e7860109161c2450184832e2245545048c830a0e03dc06c98492db6321268cc53918ce31c4303857b1c5e27b448f83bd11824bec8aa474b8bea1c243e2874a9a2f17ac63f49298dfe0d8c494826584ca43aa682d1c3004d178e92f85e326e133e66c2957d1ae924a61b18b98809f0f9cbed864128b21c34bf9925f2616031428d899f09a6013c4944cf59c5e24644448a3e99db179cabb8e2e99d71d7ca504bdb804e0d7c37f8ce119d62f6c64186c51ed6553464288e10c8e20c4be2825d2a252f6e501870d28b20f9c8ce8bda99d7280c1068211190610fc674c70d285d3386389871530ba321266ec6471425336e66595a11f3115ce47b88f5114e43742b94cd98d1a4dd2070c0e130d508ce9cd82331c05332e26f849711e532de3f6885b0ada13b4bb88fc4995b00fc039964b01ca3d92652cfcf207e090c80642a984ce0aa2651cf871c7e054c7884c9f81824af264cc05b00c2385264bc4f109de41a264ac4f90e412ece3838bb2990f119c2694abb8e9e2aea62fc551276e11c262acfe909da3fc2625c6cb245d312694a87071706086462281210d76034ca84915905a6595a55fc98b157d0f1610c8c450c823124176837518320f12624cc4927821aea624c6bb17063e4a622c21d25290cc617687790e5a04941989294987f1d346434c398e3a595a61bc5a9230d30669cd960b06ad2d5e5ab839898171b5c78b46458e1e191410b867098071814aaa4bffa5de53942c2872529692ff62fa894e97cb2f949a54beb83be2cea5f2d175277d2f863b597f097b719045214bd7ad3a4bda5e1c20d2fb52eee1f39710976719043484ba58a5e52b448490f7077a60c25cec7131737190471a4b978dfe1af438a8b9697331bfc5cbd39f2a992e1e30388358c5220d4a214b8383f2380a4afc64d12bd2dee3c487450c6a2dea4afc95f1f912deeb6b930f1a8d2dde2cb8d5a96db1d7466d4b5b98961dec5c34b57a4520e5a51eca3d2bc60ef423d953c8e5b0bb45ab872d042a4a52448ca3f22ea165a3c9c8910e8a41622f7c793181e17bc5ad4b5785da2da45ab48e59f360cc695788e527220cc4069814a96d30bb494a8127024220a49574b678c664d3a5abd5910e5b2d5cb05872d255d2d5e198832f1eee4a92332c665006d2d565968d4103be2eba5a9c2f506ea3834a4b4b51985a2b840ef8b60969b56c43d94ae787f64bda571c4852ef1))) (q (ReplayFast.packedGroup 6 0x1c1c19e8027301e339c0228071042e09e40908c8d02961e6c51a872d0c6a501c8a490e7118e0b943b9822f0fd61e4c2dc85ed0a5a343a2dcc7930b72536c69647938bce17a4b8f94db1a011ab603880450d5a24bc2ee804500e24d7410b8279191a17bc17a8173232a0bbc1bb833d0e0e5cbc3c546ad808a584410786ac882f2b545694071842e09e42ee84172cd61e4c9ae950b00d201c497047938e12547220bd51d0e12177420b935d0d96542a20bc20d2a3a085c022879d0f42105c97086452a1647b43b188f71062416c0d1c1a32a2519163da8912882f177420b935d2a15105e328821704f201a4a5491ed11fa1f0420b85bb8e26377a10bc0450f26205c10b85710c8a16eca8592e1066e4a54106876326d60ef404845bb808a19143c98217015a1c442ee848b02e22824af18fad0b7613e496988992f8a5fcc476826b00ae2682322c793042e01142ee86450ce3122caf18fad0b7613e40568a0902e21c4496988992f8a09ac47680570ce20f6401348ed8e22122cc4295e3015a4704a1b84bd130624f244cc7550e9a193c3748dad11d916ee0568a0902e2122c3888e3531021bcc3a987550e9a099cb4885bb1b5a5eaa322c0450f26085c2b888172a1601a49704217902e1e4c0228ff90c8a083c10b8899293e01a497e8b9b0e260bda44cc337008a3fe43c9820f0bba3eb494a94a90242221e58381fb1b95211e19e980f004d205e3c987c5925e01123c9ca690bba4f9cb0887932a3a01142ee879d1f5a37b4b3594a9146a083410a812123c22684673479380d237b451a4723a3da5842368cd450bce35aa356ccab0bce330a338ce512bde00da334c6cb27b1191660a85e7185905c60b885412d2117be2f78cff193517be2f3944c8b735c7c59343f183a64aa21f0c3bd27c9085e5f185e717d10116022821711de0124a8785dd122e524217bc76f0f420dac3d8891910865b7c67191de842f524438685dd042e4d74a874217a92252bc5ce85dd008a424417b836b2e82085ca578fad202a1804a4183e1004225ec2dc43e187c21774a579491008a424417b836b2e821c3410b90150c02520c3d58fad14fa19c46f6897b090e5f0a1f0d4af2922011484882f706d65d041b3876f07c20fc45508dd70bdd16aea4197110c825f1413a83f105cd0bde02290910ede5244a57821722fa323c3d84217808a42446e7891a808b011410b86d111dd085ea48804522da1e74334950f0d961d943c188fd0f8253ac28394af1bde0ef48aa40458cd2543c3659491295e1e7402288ef2cd608343b1936b21de0ef43198a1a808b1dec334950f0d965244a5785dd0e1a5d3ca2c863f0d5a0b5416d85ef28520bdc7338645042e08d4b1985ab0b1201146f446d1a92252bc320874a8d5b5244a57879d29da1c4c245884c8cd33c5c33488ef0d5a1b5401346ada9221774356894f0bdd1ab67b5916c8cd31774a48870d26b916ee2fe95e31306174a2b8c5bb0ae1198636b80268b77023c05e80cb2bc656d41f385268ae31c3c10e843f0ce20f9c0134569ad9e1e221e2d2ed04da25642b4865f06b613fc8858570862b1c2c13689590ad213fcaf8910b19ed094638592ed04da1d5434840b5816a1c2c18a8cc90cd20ddc05a8251024e0bbc73d933104da08540b786610d21094618a8cc905de02d497683c5306a16ec3568d6f062a332405a86c50db62d2c3668381060a0aac03a82508d9b0bbc8998f4d0da24d5c1c384408d5b2f346b786c50db635b43348385071628ec5a54669862a332417792ed016916ee18a8cc92b7a02d21f7c1df1be90c5605a83150b760fbc5e689f906c20f14642876f06d619a448a87a30e26211c98c466987de2f3405a83150e1e0f1464286fd1a5219043e28d67069235b22ddc75f250e351a1f7c0b5062a1c3c1e28ab9004e08743918121287a10fc18086710d9a267218ac3151ace0f1464282e506d62d2c1a38d5a862b35bc3ae83c5190a0fbc6a38d6d0df616ec5e68361062916ee2dd83ef816a1c2c6b783c5190a2ae42a28d6d0ede0dacb6783ef179a19a410d86ad042a394456046ad8df61c2c694850f12ae1c4cc40866f82421ab2334c0b50b5e1e4a1f7c6fb0bce0dac3b7875d06c25b44b87884b07de475448c87131172211c30096df2152097469497d72af50fbe49087a30f621ecc2f687130c0242a469443158bd60d2447583151acd02d66b683ef1a52143c6198887179a025433485eb004e2d2c16d81df0dbe35bc1f5866f19f2484405a92291ae519be16d86ff06c614c4267820d0cdd1b7e3ae881687df221c5e68d6d0bd630cc1f78d6f0eba273a1f7c66907de2ae493d97db0dbe013c2448cf08cd3221c5e68d6d0bd630cc1b183c5190a351c3af80270ede1bfc42588770f8219a469489cf07ce1c345e685eb0ebe241c45686412e2222646b349cf85b61bfc1b18d6f2d9e08443c48633125119a616d86ff0a1e12c41e0873708f619a4b6748998c0a239c67e921e910f0f14642876f110e2b246948d6d18662ae444c8cc90256351cb6b89cf1ade1c1c51e8d670bee4654587909b26d128f651e816127ee0d9c2879818947b18149d588a7117a502a4e7c2ef159234a46b68d4727d65b5c51e83672b260d646b38161139d28f61e28c850ede28f46b3840b0c02143cb234a3daece58fa44cc3c5190a34a43828a3c910f) (q (ReplayFast.packedGroup 6 0x4d5c7fa809b1fda1684bca8fe685ef079404d8fed01b6146424d84971cee3f9c07a8fdb05660bda213c00b1cee03d42138fda87eb10c448683f52fcd10c602d888110fa0c74945800300e5109e04d8fed0e561cc47fa8ff30d1a57c2005c09b1fda3fc427181e501b60314040800b1dae01740df87df0fd221f44278519092a129424d8fe71fd644242db86150ac60a469678fee8017026c7f68ff109c6036c06280c3017a002c7b180f9247a37cc7ed805b0522105648683f59e4e3cb217bc7311fea16847f9429183ca026c7f680db10fa14643959385094a3fd42d08fe684bf37cc01d805b1fb6020404d8fed09c6079406d80c3093636dc28c827904fa21f481a8fd9121a4fa49b88f2d06a63f92005c08101363fb47f884e304be2144945800b05223fac24d847e8523016c6f991292d3a115c22c8ff3223e1b2c552425f83ca026c7f680db018a1f2443e8519094a126c7f38feb259e44a47f7844d1be600ecbd041e581363fb4062841d03ca3fbc21984271fce5af47f44231903a3faa0f2c09b1fda03140f282311fe610d412f423183ca107466c81e5018a3fd4118825fa59e3f9a118c09b1fda10dc6f980fb0e563f6a0f2c41d01363fb41c48fe9083e586c7f34101875a1bac1fc8fd90cce07d47ca409b81b6040c07b810101fa3f6c73b8f631be6020401d805b04be3fd439c809b049e01cc7ca841d0f2608c49c293cf03ca3fa451182910cce130c3ea8fd90a460abc7f584e72419079612f8ff502063f6c07e8df301ee39dc39c809b270a00ec06d8073083a336204dc25f1fea03f46f981011ec603dc73b81031fb6036c3e487cb063a21443ea81e5083a1e4c1188fef05ee3fc404d93931fce10ec7f9868d082a12fc1cf8feb093e13a423f409b883a37cc02d803b01023fa45118c550862156402a938901c23fcc7f28fd901363e54705923f092a061c0c4914726fe3cb204dc3f50cce12549ef827901350bde6f982311fde00ec17b8fe9144610c402a8ff32ed21254705809b1f2a09e413e866727be3f6217bc2311fde1074a068fe719b210ec7f942318872110c2178fe71fe616847f441e582023d8c17b81e51fde1f2c3ea87c910b6097c7fa80fd1be603dc73b81011ec6040c7ed80db018208c42508fe90fce205c22e8fe72cc23fc440e91fd0ee520760c381891e5a04447fd48178f961f5418e8df300b611d430d86eb1fb261ac8fe8c550312173c79647e782063f6c07b8e7701fa37cc12f8ff50e7208c43f384950a3d1f9e90487c584fa1dce3758fd88943097c7fa80fd02060ecc3e280fd020611449ab42319fd612841188fe8894307947f787c910b6097c7fa80fd1be6016c07b8e77010204047b181031fb6139cb2f96b92712158433a8fe524c23fc2118cfeb0f961f5412f8ff501fa37cc07b8e7702063f6c9c285a109423f9a0f2c7731fd607941184773820604047b180fd04be3fd43c98773089e0ecc3e2c41526ad07960808f6304be3fd43c980db02063f6c07b8e7701fa37cc39c87cf102a1f2402d80c1270e0ac41578fe51fb207940c381891e5a04449be4793836a06cc7f8978f1fc91dce7f487cf102a1ce412f8ff501fa37cc02d81011ec603dc73b81031fb6036c060877309ce31543c98fea8f37293c7964793949e4a3479647738f9202049c48fe52f1e3fc465b92a51dad1ce607e81010e4703042dc46d190ca5f9a12fc25f0461128616d92ca84bf04047b181b501ee39dc07e8df309e2040c7ed84a11fde097c02d8e71063a09547f9846701821ab451190352f5240bc1da83030d0d1ab66f985efad6e16e695297e68943097c7f381031fb60acc07e8df300b603dc73b803b010204047b180db08725e8c3e484a11fe213c40da87de8943036c07e80f71cee04047b1825f1fce37cc01d84392f461f3c40a8159094213be7968189035e0792250c7cb0faa1f2412f8fe702063f6c15980fd1be6016c07b8e77007602040808f6301b612849c487df1fca06c476b811709de127c7f585cf2cb606140c391fd06a63f62277c09b013209f40c3937f1fb112862758feb0b9e44f212fc1031fb60acc07e8df300b603dc73b803b010204047b180db27263fa4277825f1fde10bcbd187c90fbe0bde0d781b105733cb47938ed684bf4e4c7f484ef02063f6c15980fd1be6016c07b8e770102036c22d825f241a1f5481a829180764e14333974919a209e404d84950ab20fd212fc1011ec606d4118ceb71fe1085e7b7952880e3122c38487a106d60bdc38990a90de6180412e917d23fe5b7a022c0710942085c3d0804500d2452451a87691bae5b7419a871311ee083441888b12a250116038821705b61284365877f008a061c3ce87a106120bd4391801b0bde23dc47e820d106220943e0951304b60a4412b8c4b0e720ae412f80e90076380c04c87d7103a1c541184417866e2da2038c5b9008a01c410b8279041e12842ee892b1f5a1c4c0b884170fcd16e60388b9d094224ac10b44a18d5a16e4b08802709420cdc501836b0da251647ad80b48da316e42508337140617740388fad2c221ab419f821704f20114384848b02e2105c114897705ed12862ee80710b723eb4b0880270d5a0cfc10b8279008a128405a9459248245047cd8417110d12862ee8fad2c22085c13c80451ed61b4425093688b731ab42ee935d0f8a) (ReplayFast.packedGroup 6 0xa0c6f98cad0f9221440898f63001e3fb40608189103a3cb47f5811d02fe16dc7cc40078226097c7b1800f018203c473b800700023f9c04d8fed01e239dc089800f04be3d8c066925b0fa61fec07d93b106a244f476b91ef1e5903ee07d825f0729044e12f809b1fda044c07d8fdb0e563fd4b9f83948227061c0008fe7001e097c7b180cd03ca37cc1418fa6802b059c0838ed6800300546f9800100833c7c7f74019801e03040c3800783124af47964001802a37cc0788e7701f63f6c007825f1ec603340f2809b1fda036c06086270032061c0c4881d1e5a3fac1188ddd09be36dc19f83550002001c1308fd88033006400a8df301e239dc007825f1ec6033404d8fed24ae2064442811300820eac1d68fe91fd6126c934411381363fb400c825f1ec6003c066925710221f5431380151be603c473b80fb1fb6036c932809903fa126c1d68fea819b06cc0d88fe527623b5a020c0f11cee003c3a88757017a01047ca81132c91006612f8f63001e1d543a880c102aa006476b401584be3d8c04d8fed018a0304035805b05060abc76b81b1019a3fbc31382b31fd20eac209844b03ea1f243e787d1102a221492782f71fd6207400a42f781363fb406d808709be0bdc3ef42b38aca4b1a066c06b04be3d8ca068fe9019a03d4035800f060640d2157c00f01820a1e08c82ed02a10a0e12f872283fb003c06180bd04f20a1c13e8f951fb207f402b89ff04ed097e06180c501363fb405e89b91fb61cacb118ff48463003c3aa87510eae030c13c827d20863f620facdf303ca5adc00ac0151ced063e313815924465e8a0c2d4191ec5033673b8df30076076421386d10fae204c43680cc81c33cb4b628fea819b026c7f680db227a16dc066849b1fd6173c27740cd81b6030404c89f304610146b5b87cb10aa1f2442d803b094a4a2495b9267015e06340c786ff00b1012e0798f6301ea3f6c0788df301363fb47f484e100c2079406d803f259201cc33a87c9063a21443958ff524c23f940d997912f2a10d47ec401581ea4d5a007ceb701363fb40628ff1001e18943108f631fde03e407f8df31fb600547f4938508aa336420c8f5d0d0d005606080c3018a026c7f68ff10c4a3d8c4c28e7701f237cc07f8fdb0c423fbc00a8feb009612542528fe7075a4e1481a866708c2162a025c0151fd6030406180c501363fb43128f63130a39dc07f8fdb009609f4159404b8182030c062809b1fda18947b189851cee03e46f9803b00b603fc7ed86211fde138c0f280db11ae1f5c42f9385206a0b64481860924ce10247f386750cce118436e401581363fb43128f6301fe3f6c06080c3018a261473b80f91be6138c0f283a709360b6c7b687d70fa6217c428965f0c0611f2007c09b1fda3fc40f280cd1fd2003c73b804b1ec603e407f8df31fb600ec00a8feb04be0b5c6db401581f237cc07f8fdb00a2026c7f684e303ca036c00a851910fe1f543e288d6802b03fc7ed808100c2026c7f684e303ca036c06084a50dd63f9c7ec82af002a473c416920d1cd606ec76b8f2d022e052a00ac27d055e018413181f503e600547ca8ccf030a03840dd81bf1e5a045c76b418590be10142b68101a7863b5a025c0510102018404d8fed09c6079406d81b5030a4a2c3f1920d10fa109c8e785191be6125424d84a501f63fac7f38fdb00961cc47f9846502010616028809b1fda138c0f282831be603ec7ed82b1055e3f947ec843b110221fc42f886b0dd63fac1d3849b2cbe4d8423e856d1e5a16dc76b8353030910ee0f2809b1fda036c28c849b086b1bac7f54283836a0144389809b1fda138c0f280db018a362c01d84270fae22044598519092a126c25384a9094a3fac7f38ead0dd616dc7ec82b70c2a1db448a8283031a025a213c06b03b20794060831d0bdd01467fa80511fb603ec07f80610e32109a218c5b71d59109e7b1808101363fb40f280c125161f24356405181361cac7f6400f819a3fa47f8809b1fda03d47ed800f00a21cac7fa40519fd603c46f9809b1fda3fc421380511fcd109e665887f07eb21acbca40519fd603cc7b181b501ea3f6c0788df301363fb40288fd9055e0fd447d405180a203d40789035052e4f7c3339356801f03cc7b181b501ea3f6c030809b1fda138c06d800f063a61ac159c72b0869003e0798f63036a03d47ed806101363fb427181e501b60acc28c87310e5612547f98ff50dd63f64157986b001e217c213400f81e63d8c07a8fdb01e237cc03081e501b6003c00483a1241a5e8c7f391cf1fde01442308100884f026c7f680f51fb61cac7fa80f11be623641fac6752be10ace0798f6301e237cc030809b1fda138c0f280db10fa0acc1fa40cd9fe2109c0668feb086239dc159c0f5056510c67f88427019a3fac2188df301f60ace1598fda886303347f582b31fb603fc21842b385660abc21ac7731fe910c60668feb01363fb427181e501b603147b184310f9e1f4440a88850a32125425291091fce1c64b4e92cf1fea1a5c7f785d12cba10ce0c48f2c886301ac0f280c10bdd033604d8fed09c6079406082f7110221fc18e886b0faa03347ed80f501fe03ec3568e76819b026c7f682b105660abc7f28ff51fb210c473b80cd1fce16849c284331be503367cc925b0b6e16f40c380cd1e5910ce06283ab089a104a218c2d501e2)))) (q (q (ReplayFast.packedGroup 6 0x2641d387d310a211fa07cc0771fda116c7f3844f1fd20e842338ff3083a001c7b180db1be64e147ed80f903363cb207cd7471fd2025c73b80db1be6037404080771fda001c7b1838703da3f9455881b91fea19dc15f8e9a81b7001c8cb8f62819b185c7f84097800e3d8c0d280071ec600040f880751be6016c03b8fed2e2e3f9c0038f63035a070c0e481c71e5a3fc47f28083253e3f547ed84950976039c1588feb074613a43f0936080ef01dc03a80971fd2001c7b18001019a07c40e28ed703923fc42b681c31e5a020c0e38fe5035a44e4c3784e100c201dc2838df3071203a48de8fdb0e560ac47fa87e30e42217cbd940cd80ee001c04dc1a51ec5025e03b8075004e01dc0038f63034a000404b81c503e1025e03b80071ec606946f9815708aa4d5c8e88fbe80ef025c7f380cd00ee035407d8df302ae4b3c73b80071ec601dc0e18f2d03923fc47f480fb0a0e0e240668ed70ada036c7f581c71fca026c063804b01c603e47f28f2d0dd64a847ec40fb812e3f9c000979e81b7126c7474077819a3b5c04d80971fce39dc0038f630002036c7f781571be6444403b8ff3083a113407d83871fc903ee7f485652e8e012c02e80e3010206f407d8ff114823fd433b97a710be3cd207dcfe901c6188407c974b1fd6126c88740f98f5a3fd206dc09b000e3d8c1c980cd1dae000404b8fe71e3e37cc1c38fe5037a017473b80e303e2061c0cd91811e5a041c06d8ff109c6200c8da8feb0dce3f6206dc0e301020004a068fe909c246d47ec82c11e1a37dc7fa8feb057e47349b140cd800e4f0c7b1409b8002025c7f3979f1be6001c7b1809b1fe6009c23080bfa786055a04dc001012e3f9cbcf95c4812f000404b841d086e01f46f940979cee12941de8507000e3d8c0078097017e0e1c04d40bf800e3d8c0258df300b6038c04083871fca033413c92b70faa036c91481ad039207149068ff11dae055c15b80bf05263fa47df8455004d036e0038f63072609e495b87d31fca012c06d82b7052a460206dcfe501c602043ef81bd03720ae2066c0071ec60e1c7f2804b1be6016c0718081000203340c3925b0fa621441719211055a0b043ef93e9037a06e47f897951dae3cb47f58117064e4baa066c0071ec60004907409b9fca022c046808f29fe3cb47ec84d3068a281204bc00f1be639dc7ed809b10ae003c6f98fdb1cee025c04dc4a50fae21b446b872b04fa3fd47ec86eb2f2e3faa04bcfdb1be6129402180071ec6217c9c28255049e025c7f493c302ae11543958cd91fe9025e1d084e1080e02bc93383d30ee218d4bfc88d50e563812007c047001d012e27284e31fea29047f840078002001c00cd1c51be5003e000911a800f076403581592fce3fbc08786d11fe2001c007814d02963c9c62380d51e5a4874b4e84191fce3fac22785bd261a3fb2007c00700d607640ac8fef0da23fc4bf38fe918aa003c00c804b2a1a15142ac8fe7144600fc0e88fe51e5a020c0da810f01ca016c9fb8307041a025c8e8921126e639dc13c82b70312485a04bc3a1007e020c0da80e500b601ac7ed82b127121f8c429885f2b8a02bc1ea8405080e1c042b3856b029a207c184834306e5012e0e8810f025601060a685af0ef20cba00cc06b03b216e2007c06b03b23c9cbf3400b8eaa1d442ac95e4800f01ac0ec97e705da492a000c0c1001e002c0038e7701e203340038e7701e237cc07a8fdb00023fc40058f6301363fb406d80411fb2006414b9034808306d431284e303d65b9200cc0071cee03c46f9805b01ea3f6c0008ff100163d8c0da809b1fda1894271800f0eaa1d443ab80db0186081c13b9043069e3cb47f28083235d001e0008ff100163d8c04d8fed0c4a138c0f280db000e1464441881526de002c00c8f62800f026c7f684a51fce001c04d8fed018a125424d8ead1fd5002e007830301f203fc81a40078b6e001c0058f2d008239dc0c48f6301f203fc02580532069012e00785b7000e002c00093dd030e1d543a88fd28083000400787570b6e002c2ed80bd009a1244505400b801e001c0c38c9e800f026c7f680011fe2138c00780db000e39dc040800b1ec603e407f8df31fb6016c01d804b00823b5c08996c71e5a08c407d80971fca26943e941138076016c04091bb0fb202ec16b809681f7003c0cd8350809700047f8800f037606fc0e08f2d1dae3f9419292ea80830464a0a400b800e39dc04d8fed00023fc4271800f03ca036c06081d90c4a06d40058fe500963b5c0798fe701f61854427881903ce5f9c0aa804081f700047f880c50ada158c1488fe881e71294abf925a801700047f8809b1fda001c73b800b26dd033614397e6801700047f881b501363fb4312808109c6079406d880f1032221428c87ad09363fd47f586eb056e002c3ef80611fd1001e04d8fed00023fc4271800f01b6030407880f501e637cc7ed8f6300b6001c0258fe505624dbc20a880e809704649c0400781363fb40008ff101e63d8c31280f51fb603c46f981e501b6031476b97e72e26204c407831d196e32b40fa8fe90e563f9c947868d1fe9000600781e504be3d8c06680011fce001c6f98283007e4cfc89e80fb1cee097c026800f00023f9c00382830096079404d8df3195a1f244288fed017a16dc7cc8feb0766282a07dc0011fce079404d825f000e) (q (ReplayFast.packedGroup 6 0x5a67f680db083a01dc003800102d23f9c02a8463089211846f98fe90382440c09791191fe2041476b856d14ba3f120e0cff32e8e3fb46f980e9000e061c0d28e7700765adc3e587d501324d8c24a8feb075a4da4727416982d2465c6f94169800e000402d80e92c961f243f687fb022e440c0f88ff1035a07140e181c709c63b5c796842b1fca4f6c08391b7121a0da457f860302d1045e0038187034a045a0dcc8512f29045e9448e7681f7001c7d38df281b7036c03b857d1fdd036e03b85ac817f001c26384b71cee045c7f54097a372597a03ec0071eaa0acc3f98f6327b6402c7964077804e005600a8fef00ee3fb42a2841d00fa036c7f38833017e3fa40d9809701f639da05fc00708b237ccb2587d1110a02fc6658feb2d3a442434684951fea139447940fb802a036c4198fe700fa10747f780771fda151400380fb1fd211646f9964b0f9e228405f85a281f7036c7f3841d002a3fbc03b8fed0a8a001c200926708e2218445085a30c4e18847b18ff103920694b7540db80fa107400a8fef00ee3fb42a2800707ca0f6c232844b1be63fa406d8e771faa3d8c31381b31661036e00396b70f9e1f4440a888501b615842b28ff11dae4f0c7b1862727f249a4796849b1c1e3faa06dc0072d6e1f3c45087c90fda045c2d18feb0c4e18847b18ff12786383c07c8ed6812f499c02184a513ed01f67f980151fde01dc7f6800700fa036c1f581b9089a025c07d84110382189c3108f6328323fc20e0cb410d822d1207dcff31fde001cc088eed01f603547f892a50ac63b5a04bd11f012e3bb45eb41b9802a3fbc03b8fed000e3fa40d98b190a1e2cc20d9c5610aca3fc40c0c8651dad036e7f78fed000e3f9c419846f22123fac24b8b1d017f189c3108f631fe20724280861880fb00544578096802b01dc7f68545000215642a88fe700fa005424a8019015f036c003803f2c961f2c42a80af07a20f5c7f4839f074611547f58ff3011e5a7439386551fea3e54953869d1de101f603b8fed00fa125405f407d80ee3fb42ac8fe701b61514003800100fa37cc01f964b0f96215405783d11fd20e8c8948fea81b7000420f84371fd23ed46f940bf8ab23f9c00084a51cee04ac7e640158ab23f9c03b8fed0a8a001c05f841d002a3fa41d08181001e37cc01f80db2c9506062ac8fe7083a00042528e771faa01347e68f63030e06847968181223637ca0c0c1af000e3e9a00ac5a9083a15647f385510a8a001c000845708aa37cc7f9803f2c965d1c3e487cb0ff621540c084a5092e39dc7f58fd5009a3f3488483b32d3a3d8c0c381a1024616dc4a18f2d27ba4a0c0d780148303001c59186c107ad02fe03b80bf1fd9036e9e287ca817f001c0c04077817e01dc419809680ef01dc2a88557012e036c97b407780ee055e00080ce812f001c30b8096817f01dc00080bf019f13cc29240bf817e117c6f9841d00ee00042648fe90ab23fbc2a28feb019e3fc427b852481b72f4495440cf874e001c2b0889d022e3d8c066cfd51ced02fe28f807780ee02fc06d8fe92b3613d406785f900023f9c41f88330e9e1d4c3ab8795171a440420d97a91be651647f991fb2e8e033489d92511fe2578408940cd8e9e1e5476b859b02ae03347b14157a20e3fc4089d54b00d2324a06dc0bf1fde12542a2800701b63d8c0898fe7106610841d0889d004e3fc428d8619035a07540e781d3065a3cb476b81070aca050c3f787f510aa228c1e780690b49044e06d8f63017e3fbc2a28007096e3fac1d38113220a37cc217889d02330fc47f84117885e039a089c4b71fd6036c7b180bf1fde12542a280011dae044c2168ff3085e44446f941138aca0e9c003889d2cbe48b47f888610b6e13dc30e87f3039e03e69ed8f2c81b702fc03b959b01b5039e91896b681b73fbc0038fe71066441c80593c31fe23cb476b8563226a598205fc4950a8a001c95985591be63f9c01f80bf01b63fa451180af10b21f44b5b80731cee039c94f8fda81b7113c27a9450817f3f9c9598df3000202fc7b140778f4a12542a2800100ee3d8c06d8fef01f244141f284b71be63fac08985551fd1044e0038001085e0e9c44e91151fe103e67f785f9000e3f9cb1c883f10661d3c3a98757022a2aec0a68ed701f203346f9804708d6114c60c8ff30f2e3fa4355856501f72cd435a8b36819b10747f784950a8a00fcbd187c90f961fb442a83d1002623742b180cc81f33fbc0038df1171a3fa421296b081b7151400092b30ab237cc7f380bf81ca02fc06d85551445036e07280bf007e001c03987cb10aa02bc1e88fe9073e496205fc03f000e107422780731fd21f2c42a80ae80ef1e942fc84950a8a001c03b841d07ca3f9cb1c93c31dae02fc2348467089e37cc7f98fe9007e02bc429885b196e108c7f882551fea29047ed40bf800e22bc8838097a8363fc203bc5f9000e01dc2ac84b71fde3fac92985530ba63fc48058f2d0b7a2ce45868583165d01de3d2945109e6131489c4007800e3d8c06d8df3017e025c73b80db1be6037402d808100ee3fb40038f63000203e40f89103035a071c0e28ff11fca3b5c013841d08ce113c22d8ff31fd231547f3856d0742101442f87e305620adc7ed979b2edd03e603b8fed012e39dc06d8df300760374000818701f2149c28f84dd09ea13cc24a8fe91fd6) (ReplayFast.packedGroup 6 0x21c20e8089001a061c0d281a11ec63cb407297a30f9a06bc3e48ff10fbe13dc0e982ad01b100360268077223200267f580051fce000c06d841d000e000476b800d08ce11442358fef1fd237cc2b2803f0012039cb2f8e7710c220047e687f30fa212549ed97a3245a3cb47b185b703864bc2006ced71fd600347f78013008e00ee0298fbe801b000c06d841d000e4acc2278df31fd200ec073965f1cee21849ab8fbf0fe600348e8403b8006036c2278fe9256637cc0028fe7083a15b47f884f70076061c7d981848077000c27b80db089e3fa427380051fce4acc1d1841d0002003c3e488512f621492009ced70006036c03b80130ac615947f88fe909ee114c01d857922ba3a8488f841a807737cc2bc8feb000a3f9c0018077000e061c4e18e770352068475086172a661e5a009ced71fd600147f3800301b61074003801308a63fa4b2f885d10c21f543f993db1e5a00ec0c3819b03423d8c73b804301be1e3201dc00701b6107400184531fd2597c43087f327b63cb403b859480273b5c7f580db083a01dc0038df30012003c3e487ed27b61654796400f9be6001cb5b93571f7e474473b4009800a3f9c01f80db083a001c0c389c31cee06940d08f631e5a46b4bd140058006036c20e800708b6117c2238fef1be63fa40028ed70aca00247f580e72cbe39dc43097170fe600360d080f8801337cc7f48fef1dae159405f8156800b000c0008005096e033a002c077021e015409780db00064f0c7b184471fd23fac22f8df308b63fbc20e81870232158404b965c80073fb40018fef000a189c7b193c31dae3fb40018fef000a189c7b180411fe200347f380db083a001c0048fe90aca003c2328df300fa3d542db87f327b63cb42e78feb245a039c24a80cc801f000c7f7800901b63fb4002862727da3d8a004cfed000a000c7f786271ec601040078ff0800b00347f38fed01b600149e18ed70012138426f8fe91fd6112c226808f00964d5a004c0411fe200140018fef001215947f4800f8a025062004c00500823fc40068fe71fda036c20e8001001e3fa400481bd036e3f9479681110336402c95c85c9282e16dc89996591fd60a84916849b1ced003e0208ff1039200347f380551fda036c00380010756112c22685011fe637ccba380e901b20ab44f58f2d02224ae413780368013000c7f78fed01b61074003913700121f2400792bb1be5003e8cb8005801a3f9c0018fef1fda036c20e800700023d8c0768005089a48d47f48ed70aca13840d88009101e4f42004c85b0fda10140098142800b3fb47b1800d1fce01540018fef01b610746f980050012003c73b400981da00047e6849509823fac26f8519110221fc18e886b2f46002423f40059be63fb47b180411fe200347f380031fde036c20e8007030e00ec73b81a11e5a06bc92b8005172a3b5a01dc0ed000e00ecb5b87cb0f9e1f5440a809926c64fe424a80e0800b061c6f980411fe2000c7f78fed01b6107400381a11e5a06bc92b88131022205418e87fd2f4600140b385b722763fa40d98f54808300347f380031fde3fb406d841d000e000431084e30082061c02c8ed7246a37cc07480af1ec6597402888131032158418e88851fd25adcb2a8519089639dc7ca849524564d5a057c05902010146310841d000e5974409881510d23d542d38fe90d96014202cc0031fde158c0578fec80833fb40018fef0c4200347f3805500ee001c88c804080a3112c7f940419dae158c598400f80ee001c2ca8433158d00360018fef1fda036c20e80070002003c7f8862109c601447b1800d1dae48d46f9964b0f9a1f440c3888500b223ca006c1b501da138c31080070ac6010430a85b7001a3cb4083987d1c561fd40c3888500b21462006c007022203cc02c817f0a320734440800d1fca1fc41b7814481e7061c0d080f31ced01060768007116a213c44188190a320104b894051801e3fc40018fef1fda014476b8563015f18840038b3080a300040e2923500a1003e0078f63232e00040078f6303923fb4028cdf3022e07c2007c3bd0006036c000800f1dae074c91a84710a02187a007c051001e37ca028c1b11fda000c7f780ed01b6107401f818e8083061c02c40039fda00040b4801900063f9c7b180ed01b61074003964b0fa22214020805900a23fc4312893a80a301440c04059800212542528fcd1ced014603b915d000e3f9cb2587c910b6036c2d7805124ce3fa4c07929080a306c47f380db01f6014402c8e7680a3001cb2587cb0faa15e420e805103123fa47968501039e187a02cc0771caa45747f3857901b60114000804d1f9a04bc2ca8a0b092a04547968307015e062c8e880590e5e3f6a07dc0072c961f243fd807715862b1c9448e77009a04bc2ca81051e5a059c0dc91648083001c0018fe700d63d8c06d841d030e4a2473b81a11e5a06bc07d40039ec6036c03b846308c207040018ed7021e3efc18192b10081000e06d84491fd213842318c991be61184076841d000e06c40e887cf2d6e01cc73b800326ae3efc05d82ad235107460c3881523b1070606d84491fd213842318c991be6118402a8f6301da107403b8001025e16540828115021e3cb47548ed701064b1c2b68ff10c2e16dc0e091bb02ce062473b8eff09824b420e0cdf3000e1f3c05d82ad2d6e39dc9ab91a91f7d))) (q (ReplayFast.packedGroup 6 0x2ac24c818f00d102ae2bc87630d961e0447a90dd23ca0d9ca7287190e2654ec30381b311ee229c0ab8617036a01a4184818101562cf20dad4e50e322c6c0c0830900d102ae78186470af217e49af870900d21dec357823517f206d4233920b015632220dac77b210a1a9418c84010eb214ac76641b38af21d8c365878111ea437447b88a702ae2c7c59994e52a761c4c5a397b7093211eca38418f831e2c7437e82f515fe1b2c0d4418f8af21b2c3c388ff118223d486e8157163254ec590818f031606be1f58f2482af15e437e8156831f194415d818f05ea1b2c58e8aff035359b40958ac6831f15e4365878711ea437447b88a70612055c58c89332a761c6459081810ef6191c58d818d85da30d20abc6cb0f0e23fc46088f710e6502c2f4850f0c02506c97b847b25fe17a4365878711fe2304bb0940b0c0e26ac4a6818d02ad062e5a08b3309562c7a0c2d2250d4506062c28f69240e180c29985090a2e18344f8417f85ea01a20b4d1772f91059e3dc89c52745055e2f48610828b14e499b4143828613a427890a28287428427590b28233585433641178be21c14424410196465abc56640fb94560d5a07cc211190503ce1b0884a81cf4b6415340e1890631e206fc75d120e4164447893e81b714bc2b940cf8ece1b2c7b48a5f0a0e11ec8ab40bf8a0e503a048c22f000101de02b83f90b525dd2021c6fb0dfe010c60886fb0dfe30a4c0a8c1a80871bf437d80431a0e1bf437d8d1f302a3442021c6fb008601dc5948763017e033c04883bd0df63cac47e88670d96299c067805527c600d401983d9278e337c2838444819f1be44bf4077808602fc3ce930911ee22249df86fb00ee033c1de8a151a95033e37d8a8d019b56d42448091060a02e62da806680ef23dc44480ad0f3a153c1de8a08808702e403b80bf261223dc47f88071112230406686fd0df61bfc3ce879f004e10740678bbd1aba18c40ef943b0332010c95b87dd10b215241d283d2819f1d8c3c240cd8df64c2447b8889277e2cea05fc6fb162501de37d8b291a6e2eac58987631e5623fc460877f2fc201da05cc3c7274102be3b288b70d01026ebd2867d0f76218a04cc0a7054d01e671082492061001e0038077181e01e419c8c450e59025e6f38e2080f3318403c960f00ee0cf4044d0e7000101f63308fb080f3211c03bc0771a7a350402c806880ef35040038ded181d01666a086cb000e303c53180590f3e5c746538361175237b419b966b05da4f8c69e820d23c238f469f896d1c4e311a02cc007181e350402c86fb1bda34f202cc6cb00ed001e02286ff000e0bd4653835f00b2001c13c805186761de4013966b05da211c60588e4800f318459380511a82211c19e960f21ce001a028cc6100a20d7c653876f06c62ea401386ff00d21b2c82d8d3d0e261c5432083351a7e4f240f4952e80a3014403c86cb1a8101e635e88471a7d014637f804500a221240138c610eb61d746a08d3d108e430436b960f1b1d014663088f92dba3504423833d2c1e439c0284077808a508a02ccdc11a81014619e800080973b2c6f081531eb101065498e6c80771e94a9892bf073100762ba8e992a210066b6c905080274e0c6fd400f80b64694bd1400580b610e407291a5000900365f88616801304bc0299132800b00fcbd14003a87a0b8a000c0070002036c20e8003000a3f9c004800d030e003c24a84bb1cee010c0098df32566114c91a8fef1fd23b5c2b2801901321f5c3e987f1196e4f6c3cd8ff08033036c0018007083a00340c3800f092a002425d8e77000a3f9c02180131be6114c7f492b31fde000491a8ed70aca02e406f80791ec621840cd87f301f1004eb5b80dd2509003e00181570011003600480030002003425d8fcc801b000400c8e770006002427980051fce036c20e8001001a1ac42288fe90742003c2928053041a036c20e80072d6e1f2c3ea80dd000a3f9c0218077008a362c24a92090132264c13c83630ca21c0c9ef8fd904fa095c4118848801f037400380011f2a149424a92090422264a006c0db1cee000c00484f3001e003400e803101b6107400380050006002427980010a4a1254904827924f6088a007c06b00ee004a006c41d1cee001cb5b87cb0faa00047ca8525092a4824705827905023f6c90889d08013000c06d8077000200240879235001a3fbc233800f002700ec097400f800a3f9c0008009246a37cc01f8feb01b610740038187001e39dcb5b80dd093e4a12007c009001a3fbc7f5800301b6113c7f484e708ce3fcc00092351be600147f38007034a3d8c07286bd259100360028fe70002002491a8df3007e036c20e800d002639dc02097a30136003a020c0131cee000400492351be600147f38feb07461f243e78851102a01040e981c503963fc47b18f2d2cba4d840c384951f9901060098e7700ee0024020800d0002000c0049235000a15e406d847509ea004c73b8df31fce061c0d28f630f9a187c7f84041809a4462009c00d1fe6000403b8009246a001406d8df31fce3fac1d1841d000e270c06e849f030e264c32a95031f2900360008009246a37cc0028fe71fd60e8c00180db083a001c2288fe909ce003473b96b7093e039c3e4856110a23fc423e84f703a63ffa006cfeb01b6000c2288fe909ce00147f38001001248d46f9803f00b6) (q (ReplayFast.packedGroup 6 0x1bec858868303be2baa198c331117a165c5a3875d0df656b459e4331865e0c9c1b085eb114e0c54a208d6286330c6c384832f064e0d8414085eb016a191c19883190bea122cc2e8a4b0e261d3c3ab8539172216242838e1686330d8414085eb0c0e0ce445e859716921d7437d95ad063233ca198c31b065e0d8414080b5064e17ac0c386070eda0cc419c88bd0b2e2d243ae86fb2b5a2cfa19cc361050217ac453831528823592198c70911b6617424c80a50e263c1c1ba432f864e0c6c1b085eb0e2a54ec5368919123e009c45388c12882165c67a8b3b09322ca2193c31b004e614418d802728b20d8414080b50e2a33d4a2c8361050202d4a9d891f1182165c48c88a728822cfc59680bb27e50c6e197832706c217ac0c38607004e0c6c198979d1232247c18a88c109450cc62f586070662161c0ef90b11a4a1a6c62b433196421b5478b8ae4865f009c193860706360cbc38d8d0918162c8478e8c58865f0c9c197871b0662479448f88c10b2e2c5a198c71b06d6302c628432786c20a041938027063602d419781af1a150cbe1b085eb0c0e1db42bd832f117a246431487af0e4a24c2197c8892da2400c37c9802864f0d8414085eb1a4e0c5445e859716450a062f5860705022ffa18dc3612a76246c48f88f911820c6c2cb8b230e2a17ac1b08a6d2a76247c4608cf50b2e2c5c0c3871b09450c6628a8318864b1ddc703431b8eda161414087808633160c31442d78b0e3e8a0c0c2d7108e060216bcb0303720c6416b81b928862464444802701762be451f8afa862b1d7486742d783020c543da82d68633181c57d4315ab66060216bc027067a5f8c42386d7041a2c0c0328b00831b02ec4804181960a1b2c18c87151606191c18d877b05ae2be40c0818d15f90b5e18c87151606191c389831516020b5c47b88a711122bec58297d315ee38d4bdb8afd08f6183c1484181960a0b5c18d830906321c6447b88a715f606040dc431b960a0c540348b0086332c1457d94e503710c5601382d711ea437447b888915f60c54581953b03710c563838afb160a06bca2c89fd15f233ec57b83bd146d0bde2f1833485af47b458242bf842a0aaa15dc36b2a2d0ae619c83308567009c157cc0b0e5903eeb1280fa85531da46eb4217ad1a085a151c70b05510a8629d8ad6852717b42a642918bc24a5a143c64b15e906de0db96c682ef00c40bb42838e3a5ee2140c5850d9d09f63b6869284df1af446542619c8a373212fc6fd078108c618c831a843f5e0476142078c9a262a0fec6470dc507e690d91dc83eb573463f41f1878a0c520f5c3dd13f9079e245985d1fbe578a0f2c0d70925074637f8906839b0dacabc41c9ab7e1ea484641c182561dd20dcca190392330c3b181c1197e01a436382ed2cd647b410688f7119250e437d877b0c8e43bc3ac87450372072ea54966b066e25e40fc8aba8383072c0e48cc30d960bb419b81c117d21bfc19a820d05b648140d9822519822aec99341cb8392330c01381cb198232bca2c8c9b0da630f40e08be90eb62bfc88b90db027623e408b8b7f0256492c2d786cb1e25045e1b18116839707246618c3d066a08340e08be90d7e08bc16d92048393009c423833d1982072c65f8c0b0391072e4238cc1067a194439681c9987a071687380908383009c6f6821d198606f636b93fc8373001c0228cfb153d06d641c88c683671c5435c94ec8353432c5dc418f996a2c1409d8c4082af55bc6aa40f981f22f7a098d4dd2a6d03be303876d11d64754ad6916306ce2c14aa2920681db08341de80bf8d8a197205dc12b017502ae05585a9166e181c5a240bb815616a459b8b450c0e02fc05585a901762d2437d875d199a2b345a28b370af203b4570836301de5c94b1440ef87ca03ba076c0bf015616a405d8b490df61d746668acd168a2cdc2bc870b01da2c141b089090a0e5c941f2915281db2d246668b45078e16745919725041a502c45e88c926da02d4b2987131c2d02fe05585a901762d2437d875d159a2d1459b8b3f0a66180c5128b05017e0d8c57080cf85de3f2205fc0ab0b522d1459b85330c0602ec5a486fb0eba15e466690f7121211ec28397250bf20f9438484d0817716a40558b45166e02ec59f83eb199a2b342bc8df90c2e2b8437f836305b602fc59b876d168a2cfc30188bd1232502cbdf8b2328b22c5205fc603114e227c9038d9329aa48449148d7d0312362205dc0ab0b522d1459b80bb117643743039443035e02d205dc0ab0b5233345a28b370af2094c029896b0432049401b8607281618a405f8b22815715e40558b31207223dc46480bb16821bec36080cf168603b432d874502fe2bfc0ab941b0f8e27c4758836702622bb43bd8c4c82af12640d48b1c81db02ac05d8b41041a59ac03440cf8d820a8c106945b0c02506c29c932f003502ee2bc80ab166240e447e87c112ba1b2c19a87070c8206bc5a1945b0e2a1804a0d8c4b27ba2b9c2488adb0222087a055c0ab07d615e43b186cb0f0223d486e815724f61b4c05d864129ca54ec3898b211c6a033c59e40bb96322cd424c941b28b502ae3b185790d961e0447a90dd2d1e23fc46088f7114e055c0d980ab12a22c644a6806909321c24a0d8abd165e2924a21862b296a1c4c38c8b3501da5fdc42680bb08f60bd440a931b15f6058c8d540ab8366) (ReplayFast.packedGroup 6 0x23142cb8a8486a3185c8c89084805700ac019912d1f350d2e24a8fb885730ae405a40b18a7a14e429d8331025200da049c0690d960c243b180b10e0609e4328834b2cd6009c19b94a905da0834b4d8223083a47848778c47000207cc5628bb7178a1d1431b89330c0e024c766434b825601a413c86512cd60cdca54820d2d364f7c8b782ed0d9601143818763267a508c87791e111ee0d7c3a2888919f615246238ca8865f17f4384977909b602a419740b18422061c02486cb06c61c0c13c865101620d2c2f885eb05da0cdca54969b044607fc022804923c21b2c62394a70a2234821a5d66b00910d2693e915d2249064e0c988052ea10d161bd8e8086870dec4b3433b8e2a33b219cc71503c1039e1ca953101cd0cc601a870b0c9e09ac193432f811e0fca193c6f1309a1bd218dd39b0d321bca18ccc1f00d2306a186ca2b06b10a96100940505490a4eabd87450525062619e818885d74354a0197ee85d30dac7ad426386ce3d6a0c4c263031233548c381c484c75f8c10681890f6a019438a8799004e1b5c35887950e9e461c6368c7b2a76073c48e8c630f82464c6ec8c5683c3245444f8aa283b717742ae804483a300047de82451c3906260ed81d10f6a1e543a78cd5230e009c0c4919318ca098c003418983b633548c3818918b2348492581e116410626bf1820d0f6a1e6401386d703b6074466a91870312001c63e8d6902561d745e2924b1e9a2d0c298813b0ffe30ac80482151df244ac8c841898bd21ed43cc80270dae1e54bf18cd5230e076c0e886b10ec2181c0c48c810df63194287812b22a2492c5788f4d0e26161c3ff810d201258020c4c1db03a233548c3818904c7492c0f08b2a83131ed43cc80270dae1e54bf18cd5230e439c35887610e9a492c13187010c0e143c8a887130311098e5a381e18276161c77b41898a1e1bf409585e9041a0624895883303f60ef437b865d08f6233c43c88d28313181c30b81892b8200141b3810d135a06020edc1d10f6a1e543a78cd50f32461c69880272fc604ac6d7924b166a3d3436b8bb71a261ffc6ab86df183a08548958d53201244e48c8850f2a7241e20e8c7b50f321e543a6874f19aa461c0e88c6f004e1b5c0ed8d131aa6290c49789ad1a9a2edc1a48cb283b71ed466a8799004e1b5c6ab86fb2fc6083435887950e9a17b41e4894b0cba238446788791aa6097c6ec88d3183a1c4c23d830c83a333540e887b50f32009c36b81cf1ad107463da8cd50f321ac4bf1820d230e14b437d81d103a631649258b210276160477b41d38792517414941d18df61ed466a87990d62009c36b97e3041a073c296875f03a219741de8a17125e26b48c88d5f178a28940dc41d18a8a0114467888f150e2d0a0e7ca3f111222f42f3857b0c0e12bc0cbc62b06ce33820c4cbc517422efc565850f0a660b5a09ad835280a0e5a086c5870b6104260958044820b1b0405a40f78a1e0b5a04dd72f26e5024e15e809a80c30d7c0e8400982224ae40cd800880b70bb44dd912c8023376c7c58ec4801f2f740348bde800b0d842f586070eda0a040bb84950dfa143c18c87150e2e1c6402d86892b5a4754b3788eb120e1a0c8b9857b0b0e160c1b688951082202c43c81e125c60184002851f001e05841a181890c1a0424980852b0a6a11ec24085db10de1fa452d8a91186e2792007c5eb02ee1bf41b0805b120e202c0cb86070bd605dc37e850f0eda0d8424a83190e2e1c6402d868923aa1a0c8b9858706da23ac420890710f2078497187150b06202c03080052cde22544248187067e024c04a800f002203dc08281090abe04349618dc721fe3d12086cf0921fe36ea084c57707521faa082c6070d12160c38c87150eda1d2417485771d76264448240f78a6e0bac086400586c2061c19f8005012a06247a592c31e1e004684a91bf105a004408482630695001624a84b51d3e00149628e3a80c312540c3833f271e3adc030861f09fa140407b8189096a0ef40028ebb0d2a4b1471840f781ee04149618f4916223d0a082cf0b16223c1207bc565237e3d0c082817c80c312541b081cf03a60184757805d237e065c0088109012a476a030c187031218347e68e5280b70d840bb84950dfa143c18c87190e2e016c30b938f0b6e03dc0ef81e103b60184956861f1b32073c0e9836b1b0218346bf406189fa14046cf8d9b010e01841d3813481ef016c0bb8495271e143c0c390091b0d016e1b08177092a1bf428783190e321c5c38a86070bd6368c28f841d00b636243169539117a13d427988a71b3a3684a2083a7271a5ae202dc51f083a077c0f081db00b613d42798d9d1b420e9c0438e9a80b7147c20e8525271603f407b8d931ae235f402d96b7063a39c218cc5eb0c0e1db4717921f22a2247448f87c111821cdc31683191b52368c27c852501fa09546b84319830e4e3c75b8da50a0a187c0e78d8103123f346bc4177865e0c9c18d81870632009c19c83310e1217d42458a170e960fa43a981fd265e05dc5fe8bf286730c6401386d50eee0c6c38488db0c8e061c19f8339014a5f148788a330d5611243c843398632009c36a87770c8e0c9c2f5833902c651043a188a90e26225c3528401067615ba19cc6d50eee0ce419dc5790f210ce636a85eb0c0e1db478b833918ea0dac5f5890a86730d842f586070eba))))) (q (q (q (ReplayFast.packedGroup 6 0x1c044b58b452e4a1c2c323817f1cce2cdc37795810eda275a077c07102b2060469a8b37168a0a64b9280050b620ec456640ab810e2d240ac86b70c6a02acb358af31a6a08bc5f040ab810e2d2435b807116461c041068a51117202ac59688cf111e2d14be48b36815701c4591808716921c043ae8159030204ac56685f101e5021e0388b23004e05640c0808715c21c141af8155016a2c5435e8c4b11be1f0486e8ceb28862cb4055812b07d63b6c26581db10662b3408080ee82ab009c36993fd004e1b4c0438ae100e22c8c4b5820d04320554596875f0a622b3493d81a1824226720aac6d321ae02ec4bc9212810f009c0ac8155030101c60ac818100e22b345a28005166d01c6013896b00e20cdc0d093f1010d068603883372cd608340d08b490d8a1beca54812b165a1d7c0ac818115c2088c1af81ff053209920d0c15912d615c4584936880e304ac596875f004e05640c0807128b215c414c80b5162a2b8435e835f173101c657981a1167e056469a812b165a1d7c0c08b490df61b140ee8ae104220d7c4b8864700e209920eecaf303422cfc2fe8670834305640c082e51a6a1dbc0958b2d0ebe009c2db85e10a5e1c245a295812c7e229448c8633114e0a4423d804f0dde2d2438986fb0d8a1efc4ab927115c103be5a29581167e2cdc30b8d7d01dd056614c82cd004e44cc0ac8b4903422b847b580b503ba0a0c384864704220b6c362875d12d624a456685fd024e426c0ce81f90a3a23c2166c1a103ba1c240ac8b4915c23dac05a864704220b6c362875d12d6334401382f5168a2bcc14c8929159a04ac2fe820f0a1a2cb459f897322be50b40b0819d06ce47aa132c2db04ca2e6214cc109199907760ac8b4915c2084416d875d16462dd40538acc834305645a486c50df60bbc99892ed02c20d9c0bb820d12e2191cb298b372f8e1c4c3b6847b0f62255c48c88a70b8e2cfc1e3972482ef0bbc976826d227e0e04899415982b256f4570415982ee2c8c0ac8623041a009c18281a082b30b6c0bb8b2302b20bbc4b580b5162a1af439a88df21ba4dec1b392e706b209d40ee820d2fb6009c088899c83bb1af416d873511c2237c41890dd03ba510c56686010816424a0d0c70712d606bc0f58b2d26d21d7c0c8c531159905de4b583cb15c205dc56682db0c820bbc01382f5168a3334674804f1f1a516457987bd041a122c35880b52b023a14494822f1b1905de320870d05de25ac09380270a1a33a402783e70432122424289fb1472268c07d415992d61bfc37e8ae107962c8a0aad43d238602d4174833715e5029e570812b16462cb41e4821116461c14b9282db0d8a511a043c96b01990216008815502b236fa03fc709090a267c377406180c201fc795876300c1020e4ce8abe81032c3c4bd407f80fe23dc040806100d2210c04389f50106029c50e40838106021496d40a791ea437413680610ed24ba41b387b11eb61c4cb868190810f01846f6808180c201a404089c1066a23dc4538083010e029c4db931b1379029e47a90dd11ee21cc05389a925c626f2053c64100c22e6c2fa97c50e260b349b8820f2a4a16aa040c8f710621bfc040820d06750206030806911ee210c47c8083010e0cd44fa82a92c0e006c3898715143a06441778a9b30ba52f4545407f91ee232405386fb02ee0184365807f0106021c04094a9066e0bb4b358215041a294432d81910c661dec3ac817f1e763a340d0829882ff1decaea84d5006d05de328806101060204042817f29520cdcb3593df1cf23ccc70081a12345029e47b88a710e620c40308083010e05dc6f6966b041a0d5417a82f71366171c4db80a713790d5637f833a82ef20c404080852cd608349bc82f5143a59ac4e08a79111221cc043808115364c040bb8a3f131e04ac532433b810202149b241cf85de09b4385933125da172c1b389bf0de507363ae9420814f4b8c24589a88143028405381fd0dde1bd41358f0d068105c6c06870b04da20ba030c061067605c44b4833b00c205c45428061067605c454a8083010e4c6c45388bd0b0e165c4cc812b262629ba0b8c1890af2009c19e88470566439c0e785a9032205c402281cd06aa0d5c04889e886af021c098931313b50736041895512a2073449c433b95520cf442382b321ce0d5c0c84061867601820e7cb530312009c19e884721ce16a40e74357812227ba1aac09113c10cee0c487b5004e0cf442382b30b5204d40e7c191067625244a881cf12b50cee04889ef13b60cec4f041718122272a030c35513322aa40438081004e05c452985e9260221d443c883d11d20d5c559812b14de1d7c1b489c70242018412f8a270d6238949a34369804e50f48e195bd066e06445138de314010d5e554817114a6021c040835513324c0443a888b025629bcbe48a8482e30d544cc812b14de009c554807f02e22b541148e3512d21c4c6768a8486ab2aa403f8087010a061c0138355138e0d5c1b48ab30d8a122c05281910db61d2c38a90210dd242ea1b4c027043a470c76e4357830e0d544e38357004e020c043808114a64c04438884106d22acca1e95bd066e289c500836123bd0da60438081260221e447488770bd61d74362884b1bb20d843898715144e594c0c8435786ae1bf45294357804e1bec5dd8ab286ab0d8c2f58083010225a40ef8195101a) (q (ReplayFast.packedGroup 6 0x56f402882f516d602bc1dd8bc106f609661178166815f0144ade8b59004e0b6c17a8b6b0f3e0cd415481b327921c4c1bd930b28b21b4c5674051ab7a1e7c1b182f50e0e009c5ec8051184e0cd4106806d06f606bc4fe8c0d077a1f0c60b406d8ede08bc0d9825905ba2b64036984f11ea20e447e87c1045e1afc3b7945b0e2a0b64a7584e3015e0e843a3863d06760c4a028c77f108e0dec1b18c2700a2059c1178bd887770eec1b18847184d0eee4238bc086f730941b18bbe80570cdca5486f9276a00ac3238229021e30fa015c3372cd60874396802b2baa04943bd96cf0db638f2015c6f9076259ac10a83bb2c160cdc17a837b043a1cb434886db26e64d5c8cb802a87771be49da966b042a52a401b82ed13750ec617a93b52cd6085419b94a907560ec4119832d0cc6043c16f86c2876340a4114431b866e0bb41d887530636598a1d8c2f5066e59ac11986f526e6198a1d5d4a905da191c3bd87591cce0d221d4c64f006209d417d822b2f8a51ea1d2c6b930090e8e3c28b40874318ec057439d84025c2a1c9c5030a410416359810487132c4c8c243759626024cadc42f38bee1c44056848707b2136215cc2ef25ce0d74157c36702c247aa130c59700e108d60b782288347068c625408d811a023c93f422b85f6420a109c77f0d725a7a007cb6f001e4c1cbfe41f7945605e41ac415f9c8a2de20a3c0c70196187a09bd48304c104cea08802681bf07dc72e40838106062453d8027067a0abc9258d5318de059c59a822b044e051c06f820d048a3ec436b846708aa11b42308d571c3238546d98e130426142428b83a1026e04cc1aa41478106009c59a82af02ce31bc6a9833d21ce492c3da86b1049a2734129815526ae36cc3a78751061637241c38dd103be2edc0a3943f299d051e8c886171c39037e0418189004e16a46988b35055e31bc6a9833d21ce492c3da80df19660bbc8998053028e1b5c6ab823506ce1bec0af9709176e0d749a3816123d635320a3c6cd2e09037e19f8083004e2cd41578c6f067a439c92587b501be355c36b870706a2094cb82844125a6249206fc0830312009c6a985a901be2edc0af814719c9037e0418189004e16a40228d310af21ed44978d130e020f24aaf80df1a9a0d7c969870b1839020e6a980830572355c05a875b267a23dc6f68c1d0dfe5cb40958bb681070ae46ab80b50eb634c402285911bda307498488f901060bd4659835f2ff5020e05a8d310b224c2415c8d57066a0864110802715021df4383864101b6353473382f30106282a15cc0b50d960ae469880450b22251c689933d11ee22243658027216a153c49b8d4c857301a499e88f702560bd45db8cb30bd643920afc15f1a26194415c8069016a051e69887b5166a0fbc0a38d4c857334c43af804505ea32ccb3788f7267a0ae20afcd310792057c05a9773128d057e32880451a6206243968b350af2059c0ef968902be2234122824d2b51021e38a86b30c6a1bec05781b30486478203dc60305ad004e03d8012802f17d4384808709724ed47148353285a005a1b9c6fd1cbd0db6013833700810da60c8927c80c301849f4435780c25e9a1aac06123650cee0309160860701843f442e780c24832143c0610fbd08de03087e280c71e94a3c8399242203fc9134041850e0104369863f0ef6103c35095f7136225ec9fe40418da618fc3bd86a727de018c11b840f0c7e1b4c35394590e0e26c498581190082394488442878da618fc143877b136249ecaea899c859b181c3b685df14b2550c48540fd89da03f2152d4010549080ea04820285435c2c05a42998ab62d0a12ac2ef00a600249ef835c84a71ed47a68fb0846b08d41cb423b8912013a11ad13301364b9a0ffc6050c1e31aa0eed4591a05076e35e8c4a8323085411a826b1e61060616d92032db9059e19e8847011103f607e84f109c642aa07ed0a709ca42ca03dc07b04920954807407b9fc24102015c07b287a00aa073cea1205638f2015c07502ce48ec7a687a5057e0a9c90c80fd018202f43d3809d00f6055413c830301ce2d9493e802b25823adc0a5855d08ae3eecb6786a90dd61922073c167060602740aa80e7188e5b3c71e40e780ea059c91d9219072a0c0c8d080e72661059e03a816705c2471203dc0752eca01ec0b3d531055505661c3935682ab05548cb87b5073a0b848e2815582aa0b7c17087b513c63c5c09a89cd0e9a3efcbcd829d0d2105563da89e31e2e04d49ab41019ad208bc63d40f3800e143c68140158b6e552c2db8617002a058c79f8d83001a0cdc1c8838321c63d041b58c8318e2316c38095ac802b058c0388f3f06c217940c38f2303be0cdcac38c7f0a660dac422400d93620fac092800d0a764eb2006c00d2a96003430085f30ba61244092812d01e50036092812d002a0034079c97b141603cc183400d824a00540968a7d07d617cc096810109220eec206800c820300d42f982e6802b0fac0968a7d275a06bc1298617060a0c0c3ac80b50efa1c1c1508233040e5fcc00a90690cfa421c39097271c6d03ce19b80270a723a9ca7c877d025a049411d40ef8a1e1bf4bed93fd077a1ac4482854b277902ae37d8166810f191cbe2407180e22c8c0438b490eba02ac57080a704220642055c0ef15e659ac10a80ab016a1deca5482ed010e2d2436280711646) (ReplayFast.packedGroup 6 0x29e16d8f8880af02a46b280571a3a0f2405c8c270422042405c80a91aca015c02480a71a3a0f242f688cf111e068205cc049026602e473d41a19dd2353a099c049019e32f40998c7900e202a46b286c500ae34741e485ed06d61c044a5883b300e353a099d66b0173015c68e80a91aca1c0410680b91a76567c1e480710d8a353c4b2865c8213015c68e80a91aca1c0405f40edaf920ffcc1c40a9952e0124054821d01da32f4682966b016a0ba463c40ed843a10fc090870f05de44cc01391c3283a09a4a7b8231054902a661380a9197a0d7c02b8f571a3a3584a6c80ed109603bc43b87c10bc611ec46983bd24f61ac412f40ed80921d7c067c12b1a7502e609580488153009c383804900ae2a5c0548275017203360d089fc8173015c0548275016a1c546138a9700920b6c0ed86bd11c6237c41190dd05ea5094555836704ae0fb45e140a98c821c1c92f9657064e07acb9392e680af012402b8d650ae2309c37f8a970c82009c674945904763e3410680b50d620b6c38a873511c6208c12b8aab066e4da202bc027015232f406787a50092015c4fd80b9152e012451581f88173146c5714057815232f4024805711921bec2fe8a97077a0fa41ec865913fe067405a82830172309c06680ed04ea0d4c08487132f6e13041308c4e82130fa402b88c9152e02a465e83d90092067437d80b9184e353c3b683670f6224743e08dde81db191c06787a5009217f4b85835d24fe05bc2608a310f6e1a3c362927504f5033637d8057119203b2054c02700ae232437d80a9184e02e638480490bfa2a5c36280cd041a470405c92811419033632e83bd019902a602b804902121efa02bc6c5152e012402b80cd184e02a465e835f0df61d7402482111ed602d4323810904c9015e0548cbd077a04cc12e8057184e0d7c108862f2ad6544a02bc13311c2072c54b80492bc6122413580b90092015c493413391c21bec0248133184e02b438882a705aa06cc39a413391c21c2415040a991c22a5c02480cf0f4a04cc0de82890152130416c865f24fe27fc2a181fc85b32a5c0248275004e0f640334289837a072c06787a5009217f454b894505b2277416e82730512036216ec0cf0f4a01242fe81bd039627744a282d91bd6309c24486fb0ca22a5c0d9873505aa0a2407d8a2f04f603643aa83e90db21c7c37842d99bd6309c06787a50092098413a82a18366377a130d15f02de39820e5c3bd0df6141c30d8733164a1c4cbdb80b4837b012437d8f81184e06f413a81cb0e261c549af80b5050609842839552851307b4a304261819e1e9454b80491a2e46345158db08397033c3d28a9700921ccc2838d17231a5de40548489090a2dda0dec0cf0f4a2a5c024865f03661ccc2838d17231a5de40548485145d06ce3898715054104ce02980cf0f4a01244708651152e04cc61393df0cbe27fc1ae816f0b764262099c0cf0f4a1bec54b8049015a09b4415865f05aa27fc39a93310e260a22067d7df009101f637f86fd180101468cf8ef880930124423807d0092009c028833d03121ed42bc85a9008a0c5445e80cf177e2cf46af9191231d033e37d875d0ed61acc19c407d809201f43968c75108e09646b14049809201f46b286fb009253446b0807d1aca1d745e08051113e22f41308d4e80fb033c09980cf043a0a140138049019e08740de807d036506f637e81bd1a3906ce067821d009206f469d407d819e470c03e804900a21d7c44f88491232222c0d986d7178202d46a794430cae424a0d9c70f043a19cc1de8fb11ec1033e0248051004e033c6138bc1001a1bfc16d89df1a761d7c4248b97111602d4a2c8d1d16ea083453a83bd1ec1033e0139851004e1c6c3da85ff269901f69fa8d030be22e9a024c027009201f4067876300a24eec37d86ff18465164612924528b501f60d9804920020cd410c80cf00fa2c244d88b65008906ce06780930b190126067876300a2006c10682d905ba53149fa82db0d963cac0d98ed511ee23f441887c11c06068c5238d1b1a0633448578647009252a40e58a9285bb0b640288dc085b3033c02882818f3a1d8cae186ff1801033e6f6807d019e012463a8cb91aba0dac97a8d4a819f37b403e875b267a23dc0678cb9177a4004015966e819f1b2c6f6877f00a21bec6e08045010e0cdc057805b8e164ed402d40af8db60d4203ec2d90ec601440138b5b015e37b403e8bd90dfe15fc9dd40af80a22ef46ae82811a9501f690d876300a20cd46f6820d1e561b2c47b88fd10621f040d18b59066a083436587631e5623dc41888fd0f82068c46688f9043237b43ad94931802516411d8c2516ca1c54606956715b21d14321405180a201f417782dd06c602bc7e48c22815f0c4c057807d05ba0d8c0678c2686270b6403e42dd815e01f40288bbd17820b665ad8048815f01f4028833d135901f6028807d06c202bc65e872d02ce211c9398c3a815f01f41b0805119722844057879f0ec60124363966b2952083410a90ef23c218cc65d870b076205fc1b383f70ddd01f605780510f421e7c4c38bbd00fa2f043b180490d8e0bb4b35820d042a43bc8f08633177e1dec5d887592d0e49f45d3407d80a21cb40b3884716d608bc5df405180a202bc6f6821d05b20d8403e8bc085b301f465e40af815e2d641b08be6815f0d7c1b18b7c80a3))) (q (ReplayFast.packedGroup 6 0xc141ca83670281068655a80ad2eaa1c44013818505e60e3c0cbc2bf00cd061601382f327c5057ec058d58826f2d24095813382662f2c6a288911ab104ce099815f198d04ce099813682bf301409b821f1a8a179c7838c3106be1c240af80491e8e2e920afcd450bce3c1c47590dd02ba510c05a985d1ab21c4c6764137826e05763038d58826f6184693821f1a8a179c7838c31030a2f2c09b804902be0d7c0ae8cc6826f30c47838d450bce087cc3081851796349c09b8cc706be1a220c2c36312dd057e29785e70939057610f8d4502ba04cc693415d8c0a502c45e88bb114e437417a952119060584aa0917c828b2ad40b985f704da0d6c0e4859f145504de0b98ab5161e08ac0334133843e01146a28ab50e125f7c10782f50092320c60182b9004e141cb9788f10c720e140ce4113a0ba415c2de8f38805b11c4013400f801e16a40c4400f805a04dc034812b0266126402483e50bf21d8c0a2924d2002044c8b888f711ea229c86e800f0e2205748a6850709a211ec868805718d905760dc979d18f5003e3b1924d22e223d444988f911ee40043ad804924d6003c44f805717f654dc6de414582665d74a2c928719de08645848b64826f04ac0998499009200b41f285f929a201c4006954b026e4e5c2c393970e1214cc0a2847b09a2141c31482d7117a320c5b990e5188105160988e7503be2dca09bc1b918fe1b946aa40fb84e603ea099c12b0e1217e43d585f907ca58e424c83a9026608ec5b24133875226b41c292e90381013678d81b8805b04cc026851b0a3a0f9409681252cd60cdc016975d1832119c919402d84465a6c01683432a124844331413387ca17e4388963907be59aa026c04d07ca455208ec2ed295259ac19b8829273901363848cd300ea04cc08e83e50bf2134402696572e164d440ae404d8e12334c0268075026604741f285f909a21224b1c814518be11cc4a18136828b0e4cb4e84790aa2250a08ec3e50bf21c2426884891b5e16a43a98c5f023a4d3a09bc125275a1b6a099c3e50bf21c24268963909122d940fd966a823b0e4c23c40cf8e0e190406740f383f60c9a073c5f5009102e619a8e09262d02a61b383a4812301a43bf875b176a5ff418c40579d6232c2014c04900ae49ec04883eb07ba1ed4320870702324ff405486f103f602e454180290592039a014c7070c821bc401493fc81734ff4383864101521bc416580b9005300a49b840b9a4f602441ee93fd0e0e190405486f103f61bbc24789b10f4e046409b89ff01d502a605c87a70e0e1904b9380a907f502e6af8927b01220f743d393fd136202e4079910b072a38249b491030ba903ce24785050bad039e320870702324ff44d88e0926d2282c6dc950d2a0d02e6383864124f602441ee87a7023226c405483fb091e1bac3908a6b01a64da41464091a7fa08643838091028a02e43d38641023249ec51883fa8173024493d89b1006200cc5b2914681231904383811927fa26c42458b9b2f8a07ec7288dfd265d015e013804124f60f7432080490f4e1c1c08c93fd136201f402b8411089a02440fd8e51006e02e4c31811102be03ac9b9935681731bac34b811d0bb1024693d8049008201f402b83dd2cae1a7404840a9a7fa26c470440918c821c1c08c93fd136238246dc407d8e0e085c1ce4057a7fa19047c681af0f6a1aa438e805700fa000491d80e680fb11dc9c5935680af06bc3da85ae80a341ac1268e148093009c03e805718161c6c024864500a231a419e884721ce0242028c057031215e402280a90172014467680f31c2d014602b81890af201140548c73108e015c19e80508173015c38980b90e2a0c946af40b98eda011402b81890af2181c05c889b112e247c45f81970f6502e630380b90e2a31dc8b58d3881731c4c19280568153015c59c8b2f1636143c5c38e17167a1c4c192407d80fa015c3da872d067a211c09a80b9015231a4048c091010502e602b884715d6096459e40a980a231cc8338c7680a3015c3da81350c2e04ec0288091232101f630b8c931676352c02b872d067a31d4925898080db1b5cbe7405780da01f4043805680fb015c03680690ca2012403e80a90ef6105a054c06d00ae01a4365804905da04ac19b966b2eae4f5c4b68c470d1e38f203ec05700da01a43658651066e02ba036c057015202e44d8864102660cd403682f517ce178c495822104321c540bf8cba80db009c05480b900ae01f48f6806d11fa2f6463987c11256097c38a8c5328b231da03ec6cb00ad01b60138049015202e402b91ed11fa1f04036807d0256303469c800704be077203ec06d0152015c01380b900fa01246108d5f03d20aa4a2c87131c0d01f60548057004e01b48f688fd0f8204cc02486410e0e26c405c981500fa32ec612850d0552097c3898d1b12c20f9c4fd407d8e0e51644fe83bd0e7a3432036c0a900ae009c19a86750e2a083409980b90ec601246eb822f17ce01b4044822100fa1c1c4d885fd0476279a099c02700ae02a44d88335026608ec10c8067009104ce0548057066a012405c833f0d9647b447e87c111ee1c1c08481eb02560114099835f18423004c228c2482671d6c140889e82131904383832726e207942f140cf864e06141389370817337b402b40a99aba015c3b18f2b009204ac69b92f91a95015e0248057019d) (q (ReplayFast.packedGroup 6 0x1a47b8967d0d96375ca728318811b011423d848b0092324c6ea4043802601a4013800f0e120bbc0ae804306ba5cbc589930911ea43749fb909b0bea0d9c64991888087191c0468283008603640348027140e003c3bf870905de05840758389261223dc45380cf12a6122c1d4809e82bb004c0348027001e0bbc1418647011a030421581f702c22c4c98488f7114e033e024804519261704ba88dd2814b1c2431c88f10339010e323808d0186034c1398a12804b191cbab80430852010c13686472f8e5d5c00d92e905de086c10a81710049015e1708a61145605e41ad4043802601a40138057001e1dfc1c49309019e011447e87c111ee229c3658043014a01246ea847b30125eda052d75703ce0292067c01300d2009c02b800f0efe0e2498488fd0f825d5c64980a50d96010c0f34057802601a4014801b00ae3dc404e86cb1e5623d441c82150163180403480b10c0e59f463d81b9300e2d02058c06919623444b8a966d176a086c1a0409d80d2004c0148f71013a19a4365878311fe2304058836b18ae0d3463640b180d232741a68cb0813b00a400980690d9659f49ec405780d2004c0148f7100921c2c32380cf00ae42bc058860f0d961e0ca1388f70e26229c04e40b180d21d6c6588bb52e2a3de202bc049019e004c0348c9300ae32c43658e3880af01240678069002600a47b8870b0c8e14cc02b86cb037215cc3c14057aeae1c2c013836b0c2602c402b40cf80d2004c0148f710e16191c6368f2b0a6615cc63d405780d24cb4024877f019e324c1c48057261214cc0ae40cf80d2269a014c2ed002600a4067877b0c8e006c19b969b2df1033e009806900524cf447a90dd0c8e033c71a8713202a24ac5c98c28819f009c00780450052191c3bd87590a564cf447b88a7002601a4024858f192616fc2e0847b02c2525c4cb40298e16191c3bd87590a564cf40098029019e01140ae86470ef61d642a09757032200744d0415d91ea437447b88a700d2012464985bf08f6433442640cfaeae191c3bd83690eb100a600997570c8e1dec3ac852b267a23d486e88f7114e01a4013819106d205740228049192616fc23d90cd2f6d007610d801a80270cd410c89b101261c1c01381eb0052185c3bf94590c8e0c9c4fe8ded019e01241b6807d0ec60ef401b86d32ba205d42d78ea122e223dc47a888921ba40dc003801d002611340cc86a8803b48849ad89d102061b2c00e4029812626c4383802703d60cd450586d31c12070434b871d28b216dcae8877f0b5e0c140148f4d1db211da0e0c0270e0e0cd41b6807d13fa1b4cae8877f26161aa424792cf089a3a841828e3d0002093470d41bd8fee310c495418580d249b493181bd06c6061460d41bd80d260545da41978746001a0c2c5eb2ebd057e2fb8711015a06141799281032d02be2c8930911ee2224b664081824226c4040409384420cd2043c337225901a6043812b0df61b04034815f003608348f08093010e19443bf821505ea0cdc38593b500b61b2405740bba66a250a043c08700d10276a6490d0810f021c99e88f7111223243658293010e057c022933d11ee2324365966b041a02ec99e88f711121d1433d8548810f0bb404981bd02be021c684877b148a19443bf801b042a009c990809d075506f60de815f0d9619443bf81c10db606320e0c2ed0126009c328877f0ef64c8404ed66b066e0bb438593b5188e4f5c2d7809d286225b20dec77f267a23dc0de8b6d00b106f60af801b0126086c17a86fb0d964cf447b88c9041a196c3198a51077e1dec7e941afa3ce01d415541a1876600b62d7802c83331c4c5fa415f804e01a436586510efe057c36d8193801e063619b8e3c82bf024c01380690e224ed4176877b0c8e1d640c8815d2cd651941a4415d8516399a0a2c26b1b95024e0498069267a23dc46486cb061219443bf966b29520cdc106969b27be4db400080df203e1b6c08ec77b023a32241be92a48287174c0244133a7ba012205dc6fb0cb502de38080b6816317ec05d800f01620cc4b70818c81e7003c0298901006a193c07940a1808a397c10991f480df1ff41734017a16e139c0a14005800a005c6638d591e8e01bc6418337295201c40508bcb02560e242d940a18092061c2f2836102c62e2479f8193227a219488d8eab02a6370a037c017198e0b941b580051ab201241a38070800b02845e58d59002e331c0028d6a802f005c0998b4901423d1c02482f519063564772812b1a89005e6ac876d004e0bbc6b5860725d20bd4998836706f2320c0b087b312323d6c45380b5240e594c024801700dd05062c382cc826f003c0134133804e30c437f8bcb06c601c46b58f6703be04cc00796f31a4e02542878a89033244e4a9c880d1af21e8a037cab501420bbc09b830700a608544af806f266104de050859d066e35ac0508bcb00e2077c55a821504364f24728813725d21c2c13683830702206c764413785de1b6c34296528143028409b8d6a814317dc43d80a1034204ac6a28d6b1a4e143c2f4894100e2050410f82d502ba356413e955a814305143d280a0828b35ac19b8385190601c48ca815f198d028655a93e3006614fc24895d9014105063d28145198e2ad409082bf05560a9c10d80371ca205041c8838b223a06bc641820106d658ba0d7d62709220c6a0a0c2ab0256) (ReplayFast.packedGroup 6 0x6c0248b8f2dc61c542878d43001e349200dc06b00261dfcb6791ed11fe2304014870b276a0094013801d00d2057c00d821504361c2c9da815f02560d04c448d0680d7004c3bf96cf00521c2c9da8025004e00742c8806b0092057c00d821b042a0d0430094270e2619ba035d30911ee2224b668025804a007400980690efe35a40dc86bf2d0231ec36d812b031900a6014806b010200940098069047a30ba014c0130ec60094034806b0dfe5454662835f0052028202cc0590091020601480130efe01ac36d83370d961dfc71e406b866a00940358b09003a26c4516406b804a004c19a85e30e0e1904014877f00d6042401a83ad0d76030c90c8f19034101ae01283350bc626c400e8059892228b2014c12b0039009601295bd00d6012402c82ef005216442cc8adb002654545a14029803a00944d8801300d6012402c8707004e0cd42bc80f3191600a48f6406b804a0cd4040801c80b30074012930911ee22249df82ef025600a600388f521ba23e4a5e847b21d24c2a012c01d00261dfc17a80292d9e1b6c8f688fd104a016416a9211011a08347cd825b02a201ac012830502560954220408d803a006cbef838f22650166009877f0db65b3c01482f5004e007490d82ef00b2006c183812b2fbe0bac1ba8f5f070a5dac05240598052007490d8cd100b209d4033405980520bd47cd93c9004a486c009877f0db65b3c973837700b208a434887a5060a1b32012c01300d200945a34059824e0072014c26d0e1600740c380130efe5b3c36d93b523da23f44128e7b2b7e00a404c82ef2662010c11a80d080530834136827905aa0b7c14d825704b609441c087db203d0076009801d00b21c1c3208029003608646f682f5066e1aecb0e834480b301a4014801d267a23e43ad82f500b21be4385808c80b301a400e82f500524cf447c875b00b210f4046d26b297e212202cc01d05ea004c014802b07620d9c034933d11fa1f0447b86cb0eb652fc44f805906c20e945e440598372027c662402980261dfc0148ded0db6007401386cb032500a638493b5004e003c00e933d11ea437447b801300d21d6c01482f517da011444f80590172379202cc0130052007417a8bed0eb64cf447b8027001e011444f804900b201a46a180af1b7901660248027001e011499e88f7114e004c027847b010646448684029802600a43a5848b0bea1d4c06785d280531d8c013800f003a4cf447a90dd0efe012438a96e3011a016200ec02700261d8c00e86411bda00a4c2788f521ba024c007874b01220122049c013003a0cd46f680930c8226c43bf809d05ee02a470484911416576a054c01d1bda00a43b1984f013a02a447e87c10d7e1d048fa832316c61c541748dd9037102a65a7968105f1027601380130ec6007419a8ded0052086404986410e0e26c43bf80a9006e267455f8049013a26c410c82ef0efa335a054c013003a00a417786410efe1df43ac811f01524fda058c0e906a90276c2788f521ba024604680070e2a5b8a046c0af0f0a545456d404381ae03ea014c01d0c821c1c0138013008600a4007874b0d9601248f688f9011a2eb406d8bc4811b01143ad97fc8053010c00e8335041a004c3b1802917421b2c795836311ee23f441887c1034500a6021801d1bda004c1a58029037a02341b18dc0811b004c00e8ded0696010c19a820d0ec61b2c5b8818105b63b5428796a28053010c009801d21820cd410c80930c8226c43bf875b0d9625e48f6802911fa23e400087c1022e097cb514043803a37b4009876316be3cac47f88c10086301c6158a9d15bd010e009801d1bda1904013800f0e96304c61580af009100a617f95da803b010cc2788f510721afc014870b004e004c034877f276a0074007801b0efa086c10a808d28b602c4649408d80d209b417792e906ba335c1b3817b19264f6200ec0290e164ed4021984f11ea43740098763011a024404e826d078e0bbc97481cf291e0074ac88664813b00a4021808d0122027438593b5004e05141458e51265e033e300945a813b010c04e808d008a613c47e87c10d7e1d8c034809f2d020d8462b949506e5027ec228c9c813b01a45b7968117010246024860528b502360218029011a613c47a90dd0e16004c3b18069020231ec044968103724ba40e7909a811b1d8c03481970091010e00980691ad201a40098bc90bd6355c5a386071c1900a63658027013a003c02280130ec601a43bf8029185e460cb4f9518805301a40149515185100a603491ed11fe230447c8027013a003c0228025005254545ae40298b2e0242012c0692a2a2b72009c08d0256009402180130052027621e80691ee252fc9dd8069297e3dc43bf875b24da493498488ff11f223040c5809d0632344408b8bb4813b01a43038597229a143c5cf408d804a01a400980430efe01141c4930911ee222421e9303030a01140128043002600a4046843d00d21dfc1c493031f364c2447f88c10c8e16bc0a6818b013a01a43bf8389261223dc44480451aa231ec00381e924ba495204ec013004a01a43bf8389011a4c24022809d05de027a04ec013004a010c034877f00520274303831906be32c204fc09f00924d1c09393de813f01a496e83c31a5d023600d8043804a004c0348029004e1dfc007804307124c2447b88a7011a5edc38990e10efe)))) (q (q (ReplayFast.packedGroup 6 0x302067c06b06c6036a066d57b0cb608440a240c783865afa018c03105f645140fd95e92d7d0306af496bf06b9028e42580ef10ee083425891f7051d01fe14885c302c601aa03dc50f000d004e00981b880d306e4473809e808f01c40c98ea10296328a016c07f0e0e01fc02385fd005a05bc01383e704764eb2023c047004d0156060859300e1011e17a8047018e015429785e1014601ec0ad81170c0a0bbc034958500e1028e03f8641276a011c3588119014604846a4407b80fe0bd406788e310462384444807b05b619040638055276a011c093944b014608340388257019a17840f285930a1e0302067c07b276a01fc6258715036602d413a80cc818f01fc0068026814700c401a864f014501fe09582f505de143402185af1d42031c11593f70f1608e4b978381019e095403f40cf87c6064c1828ca4818f3a842d7800500f605cc1f1819320fe08441828fce817b0f244ba40a58bc21712051c03704ea426437a84ff23f101fe0b9826104560bbcb12806680f7028c283801b017a01fc03d80db05ea026406880cf032e009c2fe80a5055e00b2051c01b01a201fc05e860500f6011406d80a3028a17f401681612a42229c45e95b70c51028e00d80bd00fe01ec02280db01a2028c00295b701831814a9f8835077a0afc01340a38036034403f860500f6036c02283c9014502f603f801b01a2181400d807b00fe1c240a281970e0e001406d83c9008a0344051d5b72a7d023e02280db01a20244adb860302d101fe03d80450036036c06880470e121c1c0a28197000a0f2404895b72f92548c444847b117a54ac0b5407b8036033c03f8137003603442ef82f50132065c03880910a6601ea03fc1290bf605cc130822b141d015600d80db008e015405a871503b6237c86e94430c1e060202ac05508f6011c00382f501e601c4098818080ab191c02380070c0a1bbc38982f501e601c43b787af1236225ca9b8180808f05cc047402da92e006c115808f014603140169489143e0bbc1ac909b05064ed41f181930efa011c09185af1d4241fa023c229006e08b41d7807e805b4ed43d5802d01aa525c139822b011e061c19f838b25360e441ac83290eaa1bbc38e85050482064c77c902d209e3cfcae0810705620592016c0c50036121424684f309f6287c1c5819d00aa011c094802c8147525c00d8273011e4ed40f781ab291202f428580c70182028c0788fff23f200cc17783592136064c0a882cc818f08ac9cc80b3061a0bf419740bd811e02f42868ffe817b09cc9da81ef0356525c04780bd018203d407893f72136031c08d82c8859b431403840c784e64ecc1a79489011e4ed4063810f059301c40c990c4818f08b411497f30dde1a2c34f9356817b4ed4139850d01b1023e12a82c9011e02f406380c9019629cc0b542c984aa0b24134816b04f614148a5427384e60d741ad87552e510b2612a82610456049c4ff803701d600920f7c1ed03dd0986130826304f5006e999816f01160bbc093801b25d90afe4fe80b482a7054c837416b82e6095413e410b82160bbc13695e906ba0444b5f410ba4360bbc38880ad024e0484a6193c7004e146c28e81f9021603644d182c513a9042e0b595e913b2042a15cd3fd08ba5f6a154c71501690a9e04c809502b50a862e692d906a60c7cb5d4153a0f216f479e41438d8a0012042c2510285004604280111e2a054c721429381ce09ac13e428d883a0f4a145c41d07a101ce20e80728513107420242818b6e17fa0c1c5b7030501262ea804884fb175c024427b8bb20122138c5db009109ae245804884d3123c024416d82da0122131c491009105ee0bd804882e705cc02442618a7e012212fc541009109562fb804884a317cc024408785da021a0e9c70103a508862bd8220847b151402240438186010a036c64100d901f603e90c0846b13d494c42318e164ed2006c71b0019088e2f38a8e8443179c4f6402f805e265210fd21b085108662878dd922a21cfc470421783661ec20f8c0b504c607c202bc70b04da3e0cc068e7b00ae26345264213848a36ca107c84d016906460c8813700890806079836b013d07de7b9878f1efd07d680990050b7a3cba00ac01502020204c05808c80270fbc0384005802600120abc01302ad0136009804c8367004c0d941eb80264e5a070c01301c100560098014801b004c00641e9802657e20f3c0131dc101c6009807081f3004c07c41e5802607d20d4c0130351063e009818e83bb004c6ba40b5802602d20e7c01316a1072e0098b548393004c8f441c18026401a0dec0131281068e00983328343004cac34199802661820cbc01323e5064e00994d28323004ca60418d802629520c5c013133506160098a708303004c6994179802631c20bac0131969057e0098d5482bb004c685415b8026316a0a2c0131811047e0098d14822f004c691410980262e8a080c013178d03ee0098b6081e7004c63340db80263052068c0131859033e00989c88173004c63f40af80263282054c01317dd02860098c40813f004c655409d802628a204cc01317bd024e0098b848123004c60f408d80262ee2040c01316e501ae0098bae80d3458c86e944922f900a62cb87f902b50096ae38048803b14e4024401b845205c2009c0291bda01a4926806b00261dfcb6791ed11ea4374012802700d2) (q (ReplayFast.packedGroup 6 0x223c7748174811701c403f8027005a5f6c9fe82b90372070423085931f9501fe0098027005a02a410682112cd60014050807d00e21c1cbed93fd05723f0c0dc81c108c202d42c9917880d300bc3af8045004e004c0348093034602a405786df172e14c400280b5041a0c82034c2f500e21d7c022801301ea01a403d81a1033901ee00980f50cae22441b180d080d301140408109011a0404296860701ed00be009809f005a01ac067802f2de605740f3801b000a01c400980db008a03d400385af1f5235ec051402f804e00b40358013019e006c0028071030204c400381cb0281006e00980db008a03d43ae86df04221b143c4815d0c660992009c069003659ac10e80050d8a085410694a9002608c4385823d005e03d403d83c903a6252c29688e11bb2057a03dc0f5022e047c6d5852d155e4c3a034c01b00260574b35821d000a1b14a54966b042a0614385802f043a001410680f5000e08643038180805f1c5405681b3016a1bb40bf401b802600bc10e80050d8a006c0ae80f30ede01ec00380a50e1603d4974826d06ce06cc4ab401b80d2006c172802f043a0014362820d04f203d43b7836b0e1608f403f83c9016e05a489788c7119e234438c8717015a0d8486e883910f2209c23d917d2d2a0c4425684b3037e144c39582e704b61f54b65407f8026047c0458116803701a401782150436004c03f818d015e0bbc00d819104da1c2c0f893310c8e1bd40d98161023e1d0c01bc26302f600da03fc02f041a087400286c5016e233c44788c721ba01a43b7807f03725f240ba407fa5d209b43858367042d01a6017821d000a1b14106801302b6074c2968178805f004c07a802f1a0a0014362807f01e6056c1e4870b017201a428788e10e6602b423d952302f101fe009807f000e391c052c1810116027a03fc01300fe045c0098e47015e047c045d80b00e101fe0178d05000a1b140388ea100d220ec68280050792011400980f50a9e223443b8e470e1601fc056847b095a234c0e092df02bd01fe48c88e101ea1ccc15d81c080d334140028ea1295500be05a876b00e20aa401780b901e633b40bc402f80e20114017801304f203d41748f5b1c8e02bc0dc8dc51eb60dbc1b882e90d7a3764287826f027e238c55391510e8e077c0f1883d0c165a541438364805f004c3af873b1e0e057410e8d052cd602d400380f30e2a09ba009c01302523c1a009c08b0e22009c009847b00d204a400280f1014a141c0178bf70156083405d82970dea191c05a807123a6288403f822f01c102ee013801308f6022c03480f1014a141c5fb80ab041a00bc38880ad0252001407a80ef09a60ef4038807f0f62246446480be805f56441188129000a1c44013966b29520bb41d8837d041a0d9c01791d3006e02d408a80ba81e308c4ac88711004e1d843b580b50c8e5694b3594a907620df4aea802f006d0296388801308f602b40458129000a01a40c880f501e20d9c1d88143277a1ccc8a880a511be181c86e81e9057605e2078c0f50d8a255a056c7130e2a083a03fc07f06d6080404983ef037102ae045915d0462004c23d9591006e044405580e7024502ae04595910462457401b81110e2206bc08a8a0b00e259ac094800500d2004c23d802700fe02ac07880b5222602b2078d7b70d0a1a5c7ce40ad82520014009847b0e2202d408282a50db608bc0fa40ab815a022c034966b04624574038807f2b2200dc087811127f604a400283bd099a0f8c80882a307020e3405540ad811601a4b35823122ba01c403f9591006e043c08893fb02520014009847b0e22009c3d5909b25020e449248267015a491c1de83e30157075c0e18283016a041438a80aa815b281c1f181d6814b06e41b0810080ff020405080b9101203ca034c2ef2436087c0bb93310ea61d34085821b02f608b2009c01302ee0874002820d00d2191c10f4069816a2ab48e9401380fe1c4400980e7011656440c8823104d601a407080a5013e06e409b8174814b03d41b0836b02d501fe388801301ce022cac8819101ea01ac0c58093020209ac034808106d60ba40b580b52f6e1c4c557808c80d352a41d8914f0245004e045810b0026024c0c5806b2b22040430288e7115a247ca21979d016a02043238337295205fc1f190708027022c0c880f50026001c04f860506c243d403f401380d20d84009406981ea23ac052916302c601a2045c711004e5d5405685fd01e2022c50693e28117022c25e898883871c44a378a6128cd07060dc850f015d06d605a80d1037202e40f2836b05ca0c3c0da940683570204046980b012506760c381a901220d8c99440f1a1360e441c7830501e105be0e486bd28b202d20b5c76f02ca0aa448a41699eb602d43b78ad10f6224743e089191192009c8e18735000a090c05b41658ede23ac48a88410e265b7c12e865282a3024409bc89100e104c6135804e81eb1bec0028131025203d437e8daa81eb1bf409b811f0dfa04dc0ae80f50f3a14b43038151077a151c11088890e4a4c920a8c1310df600143209310826f1bec0028129026303d437d80050dfe070406d802728b2013c05a847b288a09aa07ac1310df6001409480f482631bfc0684129843a0a12091c26104f6097c01b411b84aa1eaa08cc601026503d637e811681e325f415540ef8e22039c26b40c185de) (ReplayFast.packedGroup 6 0xbc01ac0d10dbe045a017c007004e0034002875d00e200b60ef8191000e23ac48390dd101623040ca859702c205d40f5817902325e72014c1ab0201004e0038027001e06a4009801b0c0e040200fc2ef0086191c1f18eb7201203ac73e8251003a422c27e93a50dee09ec3d2803b05c60a841cd4013800e01c4013800f0352003400281990026064400d810102121b142c380a68037001c013800f002606a4038801b012a161c08b401381f642f4009401b800e009c00781a9032200340028071002602544918117117a165a009c00700e2009c00781a9054e04ec06881cf005100461b18e5a800f009c0098011066e006c02080b50e2a001c3af8d9701b657c493c82db1b21001e00f8011004e0cdc00d8041016a1c543b594a9005a0cfc00980070346011407a889f122a487c0f088e106ce18043d3873505aa0e5488c92b91ffa00d200fc011004e0cdc00d80410d7a02d200dc01105da0cdc009800721f90046016833f0026001c0d1804501ea007c0028f07062a073447088370022026404080f91bbe544c29886c50f121c4c12e8b6702b50046016833f0026001c0d18045003e00147838011016a03d41b58165005e00b419f8013000e068c00d806a805f00b41b5876f008a0cfc00980070346001418a883b05ca0c3c11380f51e0e608c18881072d2a1b1448c979d03760aec38b87191092222c46180cd0c6e00bc0488145056a5f2a017c6c5062a208416d82110c5e096c26783cd0161007e00880b5005a0cfc01380130da6007c1b5802f0e2601f49fe965724f61aa49b882cb26e61134695402f805a007c1b58013067e01c4ad280070346011407a82bb122a246c3af883d25be060200fc013005a0cfc0388007034603d404080f30cae05e2008c715005a011400986bd05d20264079835f0ebe2e62003c1270026001c06480d30186035c008801f1d4216bc02a802d067e446c017804700b237a416383012099016674e8de8808f01540038013019216bc75080c301a6035c008801f223600bc09082291bd2048418380c90b5e034c16082c7071a082c37b804704c6019a017c02d002601f416182d1059e3f0479080f9049e0dac8194011866e52a417683430022048495296351ffa528c0318232803f001c06980c300e216bc7509219029e14a418281d900aa00b4009907f1b2a3bdc0c9808b02ae066c1af86070526274c08f4011866e0d0c952832c800f01540098007018a03540088f0700e216bc750801f1f3648640a5852903b25a6c01783371576069c0cd907f006b064c024402f9d4216bc0099221005a0cfc02280f523ae3fdc0ee836b06be05e4a3e80b8803f004c0088ea10b5e001c91080d5018a032c013966b005e01646f48239047e007c01a820519ba1c7420886f707fa11d427986e080b3001c0628013244200442d78ea1005a0cfcb35802f000a01d4bcf8e73136a034406d8091028a03b404c402f805a0cfc00990f104ee007c88d8de88023001c016833f00261c1c320802f26e243c400992210b5e3a84008402f98722eca008c02718ba37a2003c02d067e009c00980710b5e00bc00389b10e0e190403d81ef00b259ac7e18c5d249602d439087150021001e00980691d4200b402280f5000a3c1c03f808b06be2124461888b000e060405e811e800f181c00397cb022d022e04980d080ff0014009806900e23a842d78055005a41fc19b924b1e220c140ab8fcf042203e406d809101da0512017c01300d23a842d78055032641fc0178707000a0c147e78211028a065c047402f80e2064c75085af1b4e41fc19b95a5005e00b419f8027002601fc056808b23f100be016804501ea00bc1af921e81173a842d7807120fe0cdcad28da7005a0cfc022801301ea00d466882771f9e06cc811802f04fe487a03fc64100f610c48fc89fd006a1aea03dc6410bc63f0cbf9406980aa009c38485fd276a01a40c98055005a0cfc00985af1d4241fc19b9281213640fc84782db03b901a6384829304d605b4503813d01b10156016833f008a009c00980f50c020f8c02780550e1204c413580ad1e0e082403885050e4200bc08e835f2b4a487a02ac04f07c609540a38eb700264e3c2d78ea100aa07bc06c816d143d015600982e30a0a09a4394930b0db6191c37b8277003e00d488d931f0dc1013e069917a805f004c06880db19da0242016c02f00aa01a4016804f02be040403d8070809f01fc1778043004e1c243209459009e04c434882a90c0a0f8c37585af1d42432203fc01305de001404e80b50506022c075821102a201fa04ec0131ed6388c049c6070121022e00286c500260bbc3af804501ea191c14180eb00fe05441b1826480ff0bd4016801305de0204046832b0c0e01c42d790fd02760524788406980aa00bc3af8045004e004c07a80a902de06e416d8069000a3dac05a8647042209940d18013015200bc02a81b905b601a40028211004e05bc038807f005e01540dc870904d602b4676817480ff01a40388593000a1c2402280f50c0a556c283807f08f65de405683e080ff18142c98dfe80d3009c07a9459009e04c405a847b11ce22ac55b4055805e01140098069005a027403f808b01261c1c2f181b90382015402c4093805a02bc022800503920f240498070811701fc01680af008a01c4045800503920f24049c0b7119e))) (q (ReplayFast.packedGroup 6 0x96117867d15da2ba433f8aee804341441128247049637247db923b204900760028003009e413c069814f1dde06fc02e8007055a035c06187b507322d5c0058397030e07e470882c720a613c40d292b91d123cdc06e806f036d006e5a18607010500560418f5b18d5001e0028847000d003e307800e800f001c00a81c51921005e0028847045e3242003c0d301ae3ffc003401581a6035c7ff81ff000f000c827970100020b1481680070016092470e400b800a06247c88252800f38b40024003800a0d9c3da884707320e5c0ec80ff0026005c23d969d000e000c00581ff002a0b1c0b393a90035005600288470f6a0d9c1cc81d90026005c23d839701fe001c001800b003607fcb4e801502cd006e0418af11cea31f200ad3a909fe1c82005c0050f6a0d9c1cc839701fe005c00380030026467c42381352b8209646484003800a1ed4013818906ce0e642d4800304aa002c3ab80090091002e00280030f6a046c12a8025108e005c009974d004e06241b38397073203fc1838015041a48ecbcd819b034a0124295874f077227344bd80670d62119c0f997df000a1ed4009919f108e005cb4e8db50df200143da8367072e0e6407f82e3058e0d6c42380172d3a004c8cf813502ce002c1b38d85062e0c2cae080e31d563b8c07e87e4801700140098027031216a4423800b003a006c62c8f6b18ad007600287b518c60194632401b800a004c0c485790f6a074cb3e822318d9002e5e98bdd03a62f52001c0050f6a0d9c1cb839901fe61bc17180050f6a0d9c1cc8397004e062489c9229108e005cb4e8013233e04d413c910b00060c1c7d891f1237a002c233801b03a1000e00287b506ce0e5c14e935d01ce00141b387b5072e0e6407f8027031244e42928013233e211c00b969d23a248a4b81842b26e6442c13c986f000604d42d4915d00ee059c00e801b86ce4064af687ad0035007e041860718f90076ae0901d2752037a00dce3320da4b3474b4017800a1ed41b38397004e06242d48399003661bc80497030006005c138875704be0c1c87e821b025d005e00287b506ce0e5c00d8027031216a400f82810f560e64c3780ff003a0b8c14e926f00720a7c14a827908aa402489c88472216119c00b8013233e11b46da8461245206b4b81813502ce0adc5ed81531d1603a448182451cdd0076002802703121ed41b3839930de000c2d489cd003a574a00fc005004e06243da83670732006cc378003072e16a48de9591003e3ec400e9166803f1184643401d82aa001200dc0050f6a0d9c1cc801b033e007412a401b800a1ed41b38399004e06242d480090036013c13e801d800a006c02787b5004e0624009919f06ce3acc00e8397058e0ab4423816700be007c236846108ce2f6c089801702a603a4181886f0042008e648822f03fd0086bca9070803f001400d87b506ce0e5c16382c1139a1d3437b401d800a1ed41b38397073203fc00d80d703f2013c16382df055a211c009974d004e06248cf844908aa08d422b841b1f6200cc010839f076a0edc6688fe30166194433587a9257209ec75981671d162f6c089815300be00fc14680e910a6215c0308357210d006e00287b506ce0e640f6884700265d34013839701fe036400d840d27c60b8a00dc0050f6a0d9c1cc839701fe0b8c002884700265d34013818927c600543a88b0b08c2273200ac0050f6a0d9c1cb8399060e0a740d3935c800700143da8367072e0e6407f8003004d004e1598004802319f47d28de6801f1814598400d83120012003c04f1bed00160038027001a00140088013023a02d431a812b05ea068c0078199032259ac10685688027001c00881252cd6083419b812b2952009c006800500561c2c02d823103fa2e0c1d880b52d9e1b6c043800106ce081cb3389ae8023001c013800f00225d3400f8013003600542ce800705de04b43be821519ad006e00d8023000e009c00680110efa007c009974d19a2459c77880310039008e011801f000e00443be974d060e04b400d82eb0f6e335a00dc027000e004400981a3001a003c0cc95a5000a1d740388029003600b40da4023804e001c0088013016a01c4006800f05de0bc4014801b22ce5bcc18080891cde08bc07c4011800e009c007864700225d5c009802305de5f1c02b980d04da4cc40968215006e030401991f88047004c0088027003e00560388007001e0034002875d037a00a40c8814d0046005401d813302c205f4a31802f06c259bc47588bd1082477c01a403b80e200a40c88601271e00bc1b0966f11d622f452b803582f2165c05c402f80e2063c057804d0372143c75e4015800e0534038819307c6060c00a818f009a3b02011c007029a01c4007900922725994a9c8133002a064c0c780af29ce06e200fc125000d004e09580068023001c0958007004e04940a68023001e01c4009802f2de6007c0088081011a040409d86071cad00460038023005e007c013800f2de6004c0928071006a077c01d801d010a098c5b2827525ce00441c2838b1cc5004601a8007004600bc00f8027001a0494009800f2de601c40ef803b0266058400e808504a206440cc80050eba1eac37392e7033a00441b38197021900ee0c98e651d26031cb094035800e009c007800d006a0012017c013000e009c006800f0332001403881a30052) (q (ReplayFast.packedGroup 5 0x3ec492581d5038e020c23681d1003e006c09d8213009500060028847000a001ca048001001e009c005800d0106243c3da8f4d0006478c5e7837f23ae071c3908e2d299e09e40aa829d0536118423384551d7238cc64b8009003e005c00d813b02363bd480d86251789002677c8f3f1d26387482e891120f1000e00287b51e9a003c013800d121e002c04185a9000e5024000800305de014c004838700220d742ca817307c6008c862829880230014000809b2f361b5c0368eb70206112454c95c900a238742b68db28013001402982ef0f6a3d342d48e2d26ae002436b970906b9003e0028011001e002c041802700061ed40c483990af216a40ec804512590046002800f0016020c0018c7d0f6a467cbf28b42801f0014013800700061b5410180210001002e01380050312001400580070cea08fc00085790b520114008924b002a003ca7a846d08c2119c04b80190c020f8c95684dd09fa007477e906d20c241f483a8403007e336c24b8f9910da0c7442b8d1905160a3453f90b0803b017c15e867d1de6419482a906301d200fc7cc886d10de0c74181813900e5006600280070cea08fca7a800100be4ea471984f1057a19f4779906520aa06fc0748237063a34641248faf03ed003e00a8a77001d0056000800320a6541433c8015001d004600580070cea000c008872101aa1414281814f2c9a413a008c0050b52001c33a823f0031002e00280070cea08fc005800d0b52004400cc7212be203548eb803d05de4864029801d0f16006436b972e803b00140658111001216541148e2d02e2488200cc00502aa427a008c67500061c8464a84dd09fe140c8259049208e00641d38461051241141fa885c8017492c0038675047e000400180111d6e051c006801d20a63bf45c58a7720fa53d4836846d012e4b1c005401d8002017c00182bd0cf219f400a94f52a0a3bcc236846108ce4ab404b905520ca13f400580e51a32418c0d892d6802b000c53b845520a100460038675047e0044006800f8cea5a7400080030892115411a8457001e0054829867920a1005600080150cf205647bd4015802a4222007c00f0cf200561268e20801f0764842905f20e6387c220907b001e4c32008c0070cea08fc000800329ea4ea400a800d08da119c04b800b0c4a419433e907c8017000ca82800b1ee60e1c7d2400b8cfa3df41c38078800f001400e82c51c5a002c0c480272e020004169807926ae1154008800500060074b808001108e009c0c485a9058a38b40ec80070f6a61bc08d86f905a6002c03c93570dae009423380450af2467c041892d29e631f2012c0251686020c59589631269) (ReplayFast.packedGroup 0 0x1419e8013000a003c013800b000e0004899837f0f6a0624423813502ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41282 : (runProg 6 (evenMask 217) (s41282,get4 s41282 0) p41282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h112 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3447,Z7614,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4363,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5260,Z1765,Z1765⟩,⟨Z2401,Z6818,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3691,(R Z7764 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4604 u107 107),Z1082,Z1082⟩,⟨(R Z1897 u53 53),Z5494,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2635,(R Z6982 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z369 71),Z3864,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z4820 u76 76),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u71 Z2021 71),(R Z5708 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z7266,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z649,Z4084,Z649,Z649⟩,⟨(R u96 Z1637 96),Z4973,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2246,Z6273,Z2246,Z2246⟩,⟨(R Z3092 u64 64),Z7472,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3509,Z7676,(R u65 Z23 65)⟩,⟨(R u90 Z910 90),Z4403,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1820,(R Z5285 u112 112),Z1820,Z1820⟩,⟨Z2459,(R Z6847 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z287,Z3729,Z7820,Z287⟩,⟨Z1121,(R Z4655 u112 112),Z1121,Z1121⟩,⟨Z1935,Z5540,Z1935,Z1935⟩,⟨Z2658,Z7029,Z2658,Z2658⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3886,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1375,(R Z4854 u76 76),Z1375,Z1375⟩,⟨(R Z2078 u112 112),(R Z5733 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7298,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z683 74),Z4205,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1663 1),Z5007,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2262,Z6661,Z2262,Z2262⟩,⟨(R u62 Z3193 62),Z7499,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7728,(R u1 Z41 1)⟩,⟨Z969,Z4506,Z969,Z969⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6879,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3762,Z7845,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4740 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,(R Z5567 u112 112),Z1957,Z1957⟩,⟨(R u56 Z2677 56),Z7199,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z514,(R Z4002 u76 76),Z514,Z514⟩,⟨Z1450,(R (R Z4883 u76 76) u112 112),Z1450,Z1450⟩,⟨(R u121 Z2128 121),(R Z5772 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),Z7367,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4231,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z5034,Z1720,Z1720⟩,⟨(R Z2318 u61 61),Z6765,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3335,Z7535,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z4562 u112 112),Z1044,Z1044⟩,⟨Z1858,(R Z5466 u112 112),Z1858,Z1858⟩,⟨Z2590,(R Z6922 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z337 7),Z3827,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1222 96),(R Z4782 u76 76),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1984 7),Z5667,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7225,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z599,(R Z4030 u76 76),Z599,Z599⟩,⟨(R u62 Z1510 62),Z4935,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2194,(R Z5821 u112 112),Z2194,Z2194⟩,⟨Z3018,Z7412,Z3018,Z3018⟩⟩,⟨⟨Z773,(R Z4335 u107 107),Z773,Z773⟩,⟨Z1744,Z5224,Z1744,Z1744⟩,⟨(R u62 Z2354 62),(R Z6796 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,Z7584,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3454,Z7624,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4384,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z5266,Z1790,Z1790⟩,⟨Z2408,Z6832,Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3708,(R Z7768 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,(R Z4624 u112 112),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z5522,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2643,(R Z6992 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u1 Z401 1),Z3874,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z4839 u76 76),Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z5712,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7275,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z654,(R Z4095 u112 112),Z654,Z654⟩,⟨(R u96 Z1641 96),Z4992,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2250,Z6337,Z2250,Z2250⟩,⟨Z3105,Z7484,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z921 20),Z4416,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1824,(R Z5292 u112 112),Z1824,Z1824⟩,⟨(R Z2475 u64 64),Z6856,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z291,Z3737,Z7825,Z291⟩,⟨(R Z1127 u94 94),(R Z4667 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1940,Z5546,Z1940,Z1940⟩,⟨Z2662,Z7175,Z2662,Z2662⟩⟩,⟨⟨(R u74 Z484 74),(R Z3939 u107 107),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1384,(R Z4862 u76 76),Z1384,Z1384⟩,⟨(R (R Z2082 u112 112) u120 120),Z5745,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u56 Z2885 56),Z7309,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u74 Z696 74),Z4211,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u1 Z1675 1),(R Z5014 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2282,Z6705,Z2282,Z2282⟩,⟨(R u126 Z3207 126),Z7510,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,(R Z7735 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),(R Z4526 u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1846,Z5446,Z1846,Z1846⟩,⟨(R u121 Z2547 121),Z6903,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3776,Z7850,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4745 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,⟨(R u56 Z2683 56),Z7203,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4011 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u61 61),(R Z4892 u76 76),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2159 u10 10),(R (R Z5789 u107 107) u112 112),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2947 57),Z7383,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4248,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z5042,Z1729,Z1729⟩,⟨Z2325,Z6779,Z2325,Z2325⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R Z7751 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z4570,Z1054,Z1054⟩,⟨Z1862,(R Z5473 u107 107),Z1862,Z1862⟩,⟨Z2605,Z6946,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z341 7),Z3831,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1253 57),(R (R Z4804 u76 76) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1992 7),(R Z5674 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2758 117),Z7244,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z625,(R Z4043 u76 76),Z625,Z625⟩,⟨Z1564,Z4956,Z1564,Z1564⟩,⟨Z2204,(R Z5838 u112 112),Z2204,Z2204⟩,⟨(R u57 Z3022 57),Z7420,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z782 u32 32),Z4339,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1751,(R Z5228 u112 112),Z1751,Z1751⟩,⟨(R u62 Z2362 62),Z6802,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R Z7590 u28 28),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,Z7629,(R u1 Z15 1)⟩,⟨(R u20 Z877 20),Z4392,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1797,Z5271,Z1797,Z1797⟩,⟨(R u63 Z2415 63),(R Z6839 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z247,Z3715,Z7792,Z247⟩,⟨Z1102,Z4641,Z1102,Z1102⟩,⟨(R u117 Z1914 117),Z5526,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2647,(R Z6997 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3878,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1364 u28 28),(R Z4843 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2045,(R Z5719 u107 107),Z2045,Z2045⟩,⟨(R u126 Z2818 126),Z7287,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z674 u10 10),Z4100,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R u96 Z1651 96),Z4996,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2254,(R Z6493 u28 28),Z2254,Z2254⟩,⟨(R Z3118 u122 122),Z7489,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R Z7696 u28 28),(R u65 Z31 65)⟩,⟨Z943,(R Z4478 u107 107),Z943,Z943⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨(R Z2480 u64 64),Z6864,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z295,Z3752,Z7830,Z295⟩,⟨(R u7 Z1137 7),Z4676,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1948,(R Z5553 u107 107),Z1948,Z1948⟩,⟨Z2666,Z7184,Z2666,Z2666⟩⟩,⟨⟨Z493,(R Z3976 u76 76),Z493,Z493⟩,⟨Z1390,(R (R (R Z4869 u76 76) u107 107) u112 112),Z1390,Z1390⟩,⟨(R u57 Z2093 57),(R Z5756 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u56 Z2897 56),Z7332,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z710 7),Z4216,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5021 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6753,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7518,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7739 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z983 20),Z4535,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1850,Z5454,Z1850,Z1850⟩,⟨Z2560,Z6911,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),Z3783,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z4772 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1971,(R Z5656 u112 112),Z1971,Z1971⟩,⟨Z2694,Z7211,Z2694,Z2694⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4015 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1485,Z4925,Z1485,Z1485⟩,⟨(R u74 Z2166 74),(R (R Z5796 u107 107) u112 112),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2957 121),Z7393,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4322,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5210,Z1734,Z1734⟩,⟨Z2339,(R Z6783 u28 28),Z2339,Z2339⟩,⟨Z3359,Z7562,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3671,(R Z7756 u28 28),(R u20 Z161 20)⟩,⟨(R u117 Z1062 117),Z4584,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1866,(R Z5479 u107 107),Z1866,Z1866⟩,⟨(R Z2611 u122 122),Z6950,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3840,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4808 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u7 Z1997 7),Z5682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7249 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z632,Z4062,Z632,Z632⟩,⟨(R u63 Z1572 63),Z4961,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2212,Z6017,Z2212,Z2212⟩,⟨(R u57 Z3032 57),(R Z7445 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4344 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1757,Z5247,Z1757,Z1757⟩,⟨(R u62 Z2368 62),Z6807,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,Z7639,(R u65 Z19 65)⟩,⟨(R u90 Z899 90),(R Z4396 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1816 u107 107),(R (R Z5278 u107 107) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6843 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z269,Z3721,Z7808,Z269⟩,⟨Z1109,(R Z4650 u112 112),Z1109,Z1109⟩,⟨Z1927,Z5534,Z1927,Z1927⟩,⟨Z2652,Z7017,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z4850 u76 76) u107 107),Z1369,Z1369⟩,⟨Z2052,Z5726,Z2052,Z2052⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7292,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R Z678 u10 10),Z4115,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5003 u107 107),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2258,Z6581,Z2258,Z2258⟩,⟨(R Z3123 u122 122),Z7494,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7714,Z35⟩,⟨(R Z964 u84 84),Z4490,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z5421,Z1833,Z1833⟩,⟨(R u57 Z2516 57),Z6874,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3757,Z7840,(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z4704,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,Z5560,Z1953,Z1953⟩,⟨(R u56 Z2671 56),(R Z7192 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z500,(R Z3991 u76 76),Z500,Z500⟩,⟨(R u90 Z1424 90),(R (R Z4876 u76 76) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2115 121),Z5763,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7354 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4224,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5027 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2299,Z6760,Z2299,Z2299⟩,⟨Z3319,(R Z7524 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7743 u28 28),Z88⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4556 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1854,Z5459,Z1854,Z1854⟩,⟨Z2581,Z6915,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z333 71),Z3789,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z4776 u76 76),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z1975,(R Z5663 u107 107),Z1975,Z1975⟩,⟨(R Z2713 u120 120),Z7219,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z564,(R (R Z4022 u76 76) u112 112),Z564,Z564⟩,⟨(R (R Z1496 u94 94) u125 125),Z4929,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u74 Z2177 74),(R Z5805 u107 107),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7401 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z758,Z4330,Z758,Z758⟩,⟨Z1739,Z5214,Z1739,Z1739⟩,⟨(R Z2346 u125 125),Z6791,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3677,(R Z7760 u28 28),(R Z190 u84 84)⟩,⟨Z1076,(R Z4599 u107 107),Z1076,Z1076⟩,⟨Z1870,Z5486,Z1870,Z1870⟩,⟨Z2620,(R Z6972 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),Z3860,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R Z4816 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2013 71),(R Z5691 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,(R Z7254 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z641,Z4074,Z641,Z641⟩,⟨(R u96 Z1582 96),Z4969,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2242,Z6081,Z2242,Z2242⟩,⟨(R u121 Z3048 121),(R Z7450 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4350,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5252,Z1761,Z1761⟩,⟨(R u126 Z2391 126),Z6813,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,Z7603,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,Z7615,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4364,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R Z5261 u112 112),Z1779,Z1779⟩,⟨Z2402,Z6820,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3692,(R Z7765 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1084,(R Z4614 u107 107),Z1084,Z1084⟩,⟨Z1899,Z5497,Z1899,Z1899⟩,⟨Z2637,Z6983,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z4821 u76 76),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u71 Z2022 71),Z5709,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z7267,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z650,(R Z4086 u107 107),Z650,Z650⟩,⟨(R u96 Z1638 96),Z4974,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2247,Z6281,Z2247,Z2247⟩,⟨(R (R Z3093 u28 28) u64 64),Z7479,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3510,Z7682,(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z4404,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,Z5286,Z1821,Z1821⟩,⟨Z2461,Z6849,Z2461,Z2461⟩⟩,⟨⟨Z288,Z3732,Z7822,Z288⟩,⟨(R Z1123 u94 94),(R Z4656 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1936,(R Z5542 u107 107),Z1936,Z1936⟩,⟨Z2659,Z7031,Z2659,Z2659⟩⟩,⟨⟨(R u74 Z473 74),(R Z3895 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1378,(R Z4857 u76 76),Z1378,Z1378⟩,⟨(R Z2079 u120 120),(R Z5736 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u56 Z2879 56),Z7304,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z685 74),Z4206,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1666 1),Z5010,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2264,Z6677,Z2264,Z2264⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7501,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7729,(R u1 Z42 1)⟩,⟨(R u20 Z971 20),Z4515,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1838,Z5443,Z1838,Z1838⟩,⟨(R u121 Z2541 121),Z6880,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3763,Z7846,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z4741 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1961,(R Z5570 u112 112),Z1961,Z1961⟩,⟨(R u56 Z2678 56),Z7200,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z515,(R Z4006 u76 76),Z515,Z515⟩,⟨Z1459,(R (R Z4884 u76 76) u112 112),Z1459,Z1459⟩,⟨(R Z2131 u107 107),Z5774,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2941 57),Z7378,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4232,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,(R Z5036 u112 112),Z1723,Z1723⟩,⟨(R Z2319 u61 61),(R Z6769 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,(R Z7748 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4564 u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1859,Z5467,Z1859,Z1859⟩,⟨Z2598,(R Z6936 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z338 7),Z3828,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4801 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1986 7),Z5670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2746 117),(R Z7228 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z609,(R Z4031 u76 76),Z609,Z609⟩,⟨(R u62 Z1520 62),Z4952,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2196,Z5823,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7413 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z776,(R Z4336 u107 107),Z776,Z776⟩,⟨Z1746,Z5225,Z1746,Z1746⟩,⟨(R u62 Z2356 62),Z6797,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,Z7586,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z7625,(R u1 Z11 1)⟩,⟨Z859,(R Z4386 u107 107),Z859,Z859⟩,⟨Z1791,(R Z5268 u107 107),Z1791,Z1791⟩,⟨(R u63 Z2409 63),Z6834,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,Z7778,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1099,Z4627,Z1099,Z1099⟩,⟨(R u117 Z1905 117),(R Z5523 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2644,(R Z6993 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,(R (R Z4840 u76 76) u107 107),Z1358,Z1358⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7278,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z655,(R Z4096 u112 112),Z655,Z655⟩,⟨(R u96 Z1642 96),(R Z4993 u107 107),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2251,(R Z6409 u28 28),Z2251,Z2251⟩,⟨Z3114,Z7485,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7693 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),Z4470,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1825,(R Z5293 u112 112),Z1825,Z1825⟩,⟨(R Z2477 u64 64),Z6858,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z292,Z3738,Z7826,Z292⟩,⟨(R Z1128 u94 94),(R Z4668 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1942,Z5549,Z1942,Z1942⟩,⟨Z2663,(R Z7178 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z3947 u112 112),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1387,(R Z4863 u76 76),Z1387,Z1387⟩,⟨Z2083,(R Z5753 u107 107),Z2083,Z2083⟩,⟨(R u56 Z2888 56),Z7311,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z702 u94 94),Z4212,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),Z5015,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6719,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7512 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,(R Z7736 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z977 20),(R Z4528 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1847,(R Z5447 u112 112),Z1847,Z1847⟩,⟨(R u121 Z2548 121),Z6904,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3778,Z7851,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z4746 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7205 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4012 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1472 u61 61),(R Z4896 u76 76),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2160 u10 10),(R Z5790 u107 107),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7389,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z742 71),Z4315,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1731,Z5045,Z1731,Z1731⟩,⟨Z2330,Z6780,Z2330,Z2330⟩,⟨Z3352,Z7557,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7752 u28 28),Z141⟩,⟨(R u117 Z1056 117),Z4571,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1863,(R (R Z5474 u107 107) u112 112),Z1863,Z1863⟩,⟨(R Z2607 u122 122),Z6947,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R Z4805 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1993 7),(R Z5678 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2761 117),Z7245,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z628,(R Z4044 u76 76),Z628,Z628⟩,⟨(R u63 Z1566 63),Z4958,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2206,(R Z5841 u112 112),Z2206,Z2206⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7421,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z783 u32 32),Z4340,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1752,Z5229,Z1752,Z1752⟩,⟨(R u62 Z2364 62),Z6803,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3405,(R Z7591 u28 28),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,Z7630,(R u1 Z16 1)⟩,⟨(R u20 Z880 20),(R Z4393 u112 112),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1813 u107 107),Z5272,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2420 63),(R Z6840 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z265,Z3716,Z7798,Z265⟩,⟨Z1103,Z4642,Z1103,Z1103⟩,⟨Z1919,Z5530,Z1919,Z1919⟩,⟨Z2648,(R Z6998 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3879,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1365 u28 28),(R Z4844 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u56 Z2046 56),(R Z5720 u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2825,Z7288,Z2825,Z2825⟩⟩,⟨⟨(R Z675 u10 10),Z4102,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u96 Z1652 96),Z4997,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2255,Z6521,Z2255,Z2255⟩,⟨(R Z3119 u122 122),Z7490,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7701,(R u65 Z32 65)⟩,⟨Z954,Z4482,Z954,Z954⟩,⟨Z1829,Z5305,Z1829,Z1829⟩,⟨Z2507,Z6865,Z2507,Z2507⟩⟩,⟨⟨Z296,Z3753,Z7831,Z296⟩,⟨(R u7 Z1139 7),Z4687,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1949,(R Z5554 u107 107),Z1949,Z1949⟩,⟨(R u56 Z2667 56),Z7185,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z496,(R Z3982 u76 76),Z496,Z496⟩,⟨Z1391,(R (R Z4870 u76 76) u107 107),Z1391,Z1391⟩,⟨(R u57 Z2095 57),(R Z5759 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7333 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4219 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5022 u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6754 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7519,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3632,(R Z7740 u28 28),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u20 Z986 20),Z4547,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1851,Z5456,Z1851,Z1851⟩,⟨Z2566,Z6912,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z4773 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1972,Z5657,Z1972,Z1972⟩,⟨Z2695,Z7213,Z2695,Z2695⟩⟩,⟨⟨Z551,(R Z4018 u76 76),Z551,Z551⟩,⟨Z1487,Z4926,Z1487,Z1487⟩,⟨(R u74 Z2171 74),(R (R Z5797 u107 107) u112 112),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2961 121),Z7398,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4323,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,Z5211,Z1735,Z1735⟩,⟨(R Z2342 u125 125),Z6786,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,Z7563,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,Z3672,(R Z7757 u28 28),Z163⟩,⟨(R u117 Z1064 117),(R Z4590 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1867,(R Z5481 u112 112),Z1867,Z1867⟩,⟨(R Z2612 u122 122),Z6955,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3854,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4811 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2007 71),Z5685,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7250 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z635,Z4064,Z635,Z635⟩,⟨(R Z1574 u32 32),Z4964,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2213,Z6041,Z2213,Z2213⟩,⟨(R u57 Z3033 57),(R Z7446 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z811,Z4346,Z811,Z811⟩,⟨Z1758,Z5248,Z1758,Z1758⟩,⟨(R u126 Z2380 126),(R Z6808 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7595 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7641,(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z4397,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1817 u107 107),(R Z5279 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6844 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z270,Z3722,Z7810,Z270⟩,⟨Z1114,(R Z4651 u112 112),Z1114,Z1114⟩,⟨Z1928,(R Z5535 u112 112),Z1928,Z1928⟩,⟨Z2655,Z7020,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z4851 u76 76),Z1372,Z1372⟩,⟨Z2057,Z5727,Z2057,Z2057⟩,⟨(R u63 Z2843 63),Z7294,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u74 Z679 74),Z4116,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5004,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2259,Z6633,Z2259,Z2259⟩,⟨(R u62 Z3189 62),Z7496,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7716,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4492,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,Z5423,Z1834,Z1834⟩,⟨(R u57 Z2521 57),Z6875,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3758,Z7842,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4734 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z5561,Z1954,Z1954⟩,⟨(R u56 Z2672 56),Z7195,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z503,(R Z3992 u76 76),Z503,Z503⟩,⟨(R u96 Z1427 96),(R Z4877 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),(R Z7356 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4226 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5029 u112 112),Z1706,Z1706⟩,⟨Z2308,Z6761,Z2308,Z2308⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R Z7744 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),Z4557,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1855,Z5462,Z1855,Z1855⟩,⟨Z2582,Z6918,Z2582,Z2582⟩⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4777 u76 76) u112 112),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1976,Z5664,Z1976,Z1976⟩,⟨(R (R Z2714 u84 84) u120 120),Z7222,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4023 u76 76) u112 112),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4930 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u74 Z2180 74),(R Z5809 u107 107),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7407,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z762,Z4331,Z762,Z762⟩,⟨Z1740,(R Z5215 u112 112),Z1740,Z1740⟩,⟨(R Z2347 u125 125),Z6792,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,(R Z7578 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3679,(R Z7761 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,(R Z4601 u107 107),Z1077,Z1077⟩,⟨Z1871,(R Z5488 u112 112),Z1871,Z1871⟩,⟨Z2623,Z6976,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z4817 u76 76) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),Z5693,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7255 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z644,Z4078,Z644,Z644⟩,⟨(R u96 Z1584 96),(R Z4970 u107 107),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2243,Z6085,Z2243,Z2243⟩,⟨(R u121 Z3059 121),(R Z7451 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4351,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5256,Z1762,Z1762⟩,⟨(R u126 Z2393 126),Z6814,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7621,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4380,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z5262,Z1787,Z1787⟩,⟨(R u63 Z2404 63),(R Z6829 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3696,(R Z7766 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R Z4615 u107 107),Z1086,Z1086⟩,⟨(R u117 Z1900 117),Z5501,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2640,Z6988,Z2640,Z2640⟩⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z4824 u76 76),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u71 Z2023 71),(R Z5710 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z7273,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z651,Z4090,Z651,Z651⟩,⟨(R u96 Z1639 96),Z4977,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2248,Z6305,Z2248,Z2248⟩,⟨(R (R Z3094 u28 28) u64 64),Z7481,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨Z917,Z4414,Z917,Z917⟩,⟨Z1822,Z5287,Z1822,Z1822⟩,⟨Z2463,Z6852,Z2463,Z2463⟩⟩,⟨⟨Z289,Z3733,Z7823,Z289⟩,⟨(R Z1124 u94 94),(R Z4665 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1937,Z5543,Z1937,Z1937⟩,⟨Z2660,Z7034,Z2660,Z2660⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3915,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1379,(R (R Z4859 u76 76) u107 107),Z1379,Z1379⟩,⟨(R (R Z2080 u112 112) u120 120),Z5738,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u56 Z2881 56),Z7305,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u74 Z689 74),Z4207,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1668 1),(R Z5012 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2266,Z6685,Z2266,Z2266⟩,⟨(R u126 Z3201 126),Z7503,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7733 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),Z4516,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1844,Z5444,Z1844,Z1844⟩,⟨(R u121 Z2542 121),Z6881,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3764,Z7847,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z4742 u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,Z5572,Z1962,Z1962⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7201,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z518,(R Z4008 u76 76),Z518,Z518⟩,⟨Z1461,(R (R Z4887 u76 76) u112 112),Z1461,Z1461⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z7380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4235,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,(R Z5037 u112 112),Z1724,Z1724⟩,⟨(R Z2320 u61 61),Z6770,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,Z7547,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R Z7749 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),Z4567,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1860,Z5468,Z1860,Z1860⟩,⟨Z2599,Z6943,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z339 7),Z3829,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z4802 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1987 7),(R Z5672 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2748 117),Z7234,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z620,(R Z4032 u76 76),Z620,Z620⟩,⟨(R (R Z1521 u26 26) u32 32),Z4954,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z7418,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4337,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1749,(R Z5226 u107 107),Z1749,Z1749⟩,⟨(R u62 Z2358 62),Z6799,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z7588 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7627,(R u1 Z12 1)⟩,⟨Z864,(R Z4388 u107 107),Z864,Z864⟩,⟨Z1792,Z5269,Z1792,Z1792⟩,⟨(R u63 Z2411 63),Z6835,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3712,Z7787,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,Z4628,Z1100,Z1100⟩,⟨(R u117 Z1909 117),Z5524,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,(R Z6995 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R Z410 u10 10),Z3876,(R Z410 u10 10),(R Z410 u10 10)⟩,⟨(R Z1362 u28 28),(R Z4841 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u56 Z2042 56),(R Z5717 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z2815 126),Z7283,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z666,Z4097,Z666,Z666⟩,⟨(R u96 Z1649 96),Z4994,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2252,Z6437,Z2252,Z2252⟩,⟨Z3116,Z7486,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7694 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z924 20),Z4474,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1826,(R Z5296 u112 112),Z1826,Z1826⟩,⟨(R Z2478 u64 64),Z6859,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z293,Z3739,Z7827,Z293⟩,⟨Z1129,Z4674,Z1129,Z1129⟩,⟨Z1945,(R Z5551 u107 107),Z1945,Z1945⟩,⟨Z2664,Z7179,Z2664,Z2664⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3955,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1388,(R Z4866 u76 76),Z1388,Z1388⟩,⟨(R u57 Z2086 57),(R (R Z5754 u107 107) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 Z2890 56),(R Z7322 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z705,Z4213,Z705,Z705⟩,⟨(R u65 Z1692 65),Z5016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6750,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨(R u63 Z3231 63),Z7513,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3611,(R Z7737 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u20 Z980 20),Z4532,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1848,Z5448,Z1848,Z1848⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6907 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3780,Z7852,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4749 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,(R Z5654 u107 107),Z1968,Z1968⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7207,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4013 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1473 u61 61),Z4922,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2161 u10 10),(R Z5791 u107 107),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2955 121),Z7390,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4316,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5049,Z1732,Z1732⟩,⟨Z2334,Z6781,Z2334,Z2334⟩,⟨Z3353,Z7559,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3665,(R Z7753 u28 28),(R u20 Z155 20)⟩,⟨(R u117 Z1058 117),Z4582,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1864,(R Z5475 u107 107),Z1864,Z1864⟩,⟨(R Z2608 u122 122),Z6948,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4806 u76 76) u112 112),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u7 Z1995 7),(R Z5680 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),Z7246,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z629,Z4054,Z629,Z629⟩,⟨(R u63 Z1569 63),(R Z4959 u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2207,(R Z5845 u112 112),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7434 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u96 Z787 96),(R Z4342 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1754,Z5230,Z1754,Z1754⟩,⟨(R u62 Z2365 62),Z6804,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,(R Z7592 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,Z7631,(R u1 Z17 1)⟩,⟨(R u90 Z895 90),(R Z4394 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1814,Z5275,Z1814,Z1814⟩,⟨Z2423,(R Z6841 u28 28),Z2423,Z2423⟩⟩,⟨⟨Z267,Z3718,Z7799,Z267⟩,⟨Z1106,Z4643,Z1106,Z1106⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨Z2649,(R Z6999 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3880,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1366 u28 28),(R Z4847 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u56 Z2047 56),(R Z5723 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7289,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z676,Z4103,Z676,Z676⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5000,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2256,(R Z6553 u28 28),Z2256,Z2256⟩,⟨(R Z3120 u122 122),(R Z7491 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3533,Z7703,(R u65 Z33 65)⟩,⟨Z958,Z4483,Z958,Z958⟩,⟨Z1830,Z5419,Z1830,Z1830⟩,⟨(R u57 Z2509 57),Z6866,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z297,Z3754,Z7832,Z297⟩,⟨(R u7 Z1141 7),Z4688,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1950,(R Z5557 u107 107),Z1950,Z1950⟩,⟨Z2668,Z7186,Z2668,Z2668⟩⟩,⟨⟨Z497,(R Z3984 u76 76),Z497,Z497⟩,⟨Z1392,(R (R Z4871 u76 76) u107 107),Z1392,Z1392⟩,⟨(R u57 Z2097 57),(R Z5761 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7341,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4220 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5023 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6757,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7520,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3633,(R Z7741 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 Z989 20),Z4548,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1852,(R Z5457 u112 112),Z1852,Z1852⟩,⟨Z2576,Z6913,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z331 71),Z3786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z4774 u76 76),Z1182,Z1182⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨Z2700,Z7216,Z2700,Z2700⟩⟩,⟨⟨Z553,(R Z4019 u76 76),Z553,Z553⟩,⟨Z1490,Z4927,Z1490,Z1490⟩,⟨Z2173,(R (R Z5800 u107 107) u112 112),Z2173,Z2173⟩,⟨(R u121 Z2962 121),Z7399,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4324,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,Z5212,Z1736,Z1736⟩,⟨(R Z2344 u125 125),Z6789,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,Z7564,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3674,(R Z7758 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1067 117),(R (R Z4594 u107 107) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1868,Z5482,Z1868,Z1868⟩,⟨Z2613,Z6957,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3858,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z4814 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2010 71),(R Z5687 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7252 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z637,Z4066,Z637,Z637⟩,⟨(R u96 Z1580 96),Z4967,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2214,Z6057,Z2214,Z2214⟩,⟨(R u57 Z3034 57),(R Z7448 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4347,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5250,Z1759,Z1759⟩,⟨(R u126 Z2382 126),Z6809,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7596 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7649 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z4399,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1818,(R Z5280 u107 107),Z1818,Z1818⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6845 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z271,Z3725,Z7813,Z271⟩,⟨Z1115,(R Z4652 u112 112),Z1115,Z1115⟩,⟨Z1930,Z5536,Z1930,Z1930⟩,⟨Z2656,Z7023,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R Z4852 u76 76) u112 112),Z1373,Z1373⟩,⟨Z2069,Z5730,Z2069,Z2069⟩,⟨(R u117 Z2863 117),Z7296,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z680,Z4196,Z680,Z680⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5005 u112 112),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2260,Z6641,Z2260,Z2260⟩,⟨(R u62 Z3191 62),Z7497,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7723,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4494,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1835,(R Z5424 u112 112),Z1835,Z1835⟩,⟨(R u57 Z2522 57),Z6876,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3759,Z7843,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z4737 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1955,Z5564,Z1955,Z1955⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7197,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z509,(R Z3994 u76 76),Z509,Z509⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z4878 u76 76),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u121 Z2119 121),(R Z5768 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),(R Z7357 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4227 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5030,Z1712,Z1712⟩,⟨Z2310,Z6762,Z2310,Z2310⟩,⟨Z3328,(R Z7528 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R Z7745 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4558,Z1023,Z1023⟩,⟨Z1856,(R Z5464 u107 107),Z1856,Z1856⟩,⟨Z2586,Z6920,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4778 u76 76),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z1977,(R Z5665 u112 112),Z1977,Z1977⟩,⟨(R (R Z2715 u84 84) u120 120),Z7223,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4024 u76 76) u112 112),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4931,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2183 u122 122),(R Z5817 u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7408,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z765,Z4332,Z765,Z765⟩,⟨Z1741,Z5216,Z1741,Z1741⟩,⟨Z2348,Z6793,Z2348,Z2348⟩,⟨Z3380,Z7579,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3689,(R Z7762 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,(R Z4602 u107 107),Z1079,Z1079⟩,⟨Z1893,(R Z5489 u112 112),Z1893,Z1893⟩,⟨Z2632,Z6978,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z4818 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2018 71),Z5696,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7256 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z646,Z4080,Z646,Z646⟩,⟨(R u96 Z1585 96),Z4971,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2244,Z6089,Z2244,Z2244⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7452 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z845 65),Z4352,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5258,Z1763,Z1763⟩,⟨(R u126 Z2394 126),Z6815,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7609,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,Z7623,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4382,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5263,Z1788,Z1788⟩,⟨(R u63 Z2407 63),Z6830,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,(R Z7767 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4616 u107 107),Z1088,Z1088⟩,⟨Z1902,Z5521,Z1902,Z1902⟩,⟨Z2642,Z6990,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4838 u76 76),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2030,Z5711,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7274,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,⟨(R u96 Z1640 96),Z4991,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2249,Z6329,Z2249,Z2249⟩,⟨(R (R Z3097 u28 28) u64 64),Z7483,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3515,(R Z7690 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z919 20),Z4415,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1823,Z5290,Z1823,Z1823⟩,⟨Z2472,Z6854,Z2472,Z2472⟩⟩,⟨⟨Z290,Z3735,Z7824,Z290⟩,⟨(R Z1126 u94 94),(R Z4666 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1939,(R Z5544 u112 112),Z1939,Z1939⟩,⟨Z2661,Z7174,Z2661,Z2661⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3927,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1381,(R (R Z4861 u76 76) u112 112),Z1381,Z1381⟩,⟨(R (R Z2081 u112 112) u120 120),Z5741,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u56 Z2884 56),Z7308,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u74 Z691 74),Z4209,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u1 Z1672 1),Z5013,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2267,Z6689,Z2267,Z2267⟩,⟨(R u126 Z3202 126),Z7508,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3596,(R Z7734 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z974 20),Z4524,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1845,(R Z5445 u107 107),Z1845,Z1845⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6901,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3775,Z7849,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z4744 u76 76) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,Z5575,Z1963,Z1963⟩,⟨(R u20 Z2681 20),Z7202,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z519,(R Z4010 u76 76),Z519,Z519⟩,⟨(R Z1469 u61 61),(R Z4889 u76 76),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2157,Z5781,Z2157,Z2157⟩,⟨(R u57 Z2946 57),Z7381,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4247,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z5040 u112 112),Z1726,Z1726⟩,⟨(R Z2321 u61 61),Z6776,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,Z7548,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R Z7750 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1053 117),Z4568,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1861,Z5471,Z1861,Z1861⟩,⟨Z2602,Z6944,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z4803 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1990 7),(R (R Z5673 u107 107) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2755 117),(R Z7238 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z621,(R Z4042 u76 76),Z621,Z621⟩,⟨Z1553,Z4955,Z1553,Z1553⟩,⟨Z2200,Z5830,Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z7419,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z780,Z4338,Z780,Z780⟩,⟨Z1750,Z5227,Z1750,Z1750⟩,⟨(R u62 Z2360 62),Z6801,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7589 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,Z7628,(R u1 Z14 1)⟩,⟨(R u20 Z868 20),Z4390,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1794,(R Z5270 u112 112),Z1794,Z1794⟩,⟨(R u63 Z2413 63),Z6837,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3713,Z7791,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,Z4631,Z1101,Z1101⟩,⟨(R u117 Z1911 117),(R Z5525 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2646,(R Z6996 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3877,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1363 u28 28),(R (R Z4842 u76 76) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 Z2044 56),(R (R Z5718 u107 107) u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z2816 126),Z7284,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z667,Z4099,Z667,Z667⟩,⟨(R u96 Z1650 96),(R Z4995 u112 112),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2253,Z6441,Z2253,Z2253⟩,⟨Z3117,Z7488,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7695 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z926 20),Z4476,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1827,Z5298,Z1827,Z1827⟩,⟨(R Z2479 u64 64),Z6861,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z294,Z3741,Z7828,Z294⟩,⟨(R u7 Z1132 7),Z4675,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1946,(R (R Z5552 u107 107) u112 112),Z1946,Z1946⟩,⟨Z2665,Z7183,Z2665,Z2665⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z3974 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1389,(R (R Z4868 u76 76) u107 107),Z1389,Z1389⟩,⟨(R u57 Z2089 57),(R Z5755 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 Z2894 56),Z7330,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z707 7),Z4215,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5019,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6752,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7738 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),Z4534,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1849,Z5452,Z1849,Z1849⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6909,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z4770 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,Z5655,Z1969,Z1969⟩,⟨(R u20 Z2686 20),Z7210,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4014 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1484,Z4923,Z1484,Z1484⟩,⟨(R Z2162 u10 10),(R Z5794 u107 107),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2956 121),Z7392,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4321,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1733,Z5208,Z1733,Z1733⟩,⟨Z2336,Z6782,Z2336,Z2336⟩,⟨Z3355,Z7561,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3670,(R Z7754 u28 28),(R u20 Z158 20)⟩,⟨Z1060,Z4583,Z1060,Z1060⟩,⟨Z1865,(R Z5476 u107 107),Z1865,Z1865⟩,⟨(R Z2610 u122 122),(R Z6949 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3837,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4807 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u7 Z1996 7),Z5681,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7248 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z631,Z4056,Z631,Z631⟩,⟨(R u63 Z1571 63),Z4960,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7442,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u96 Z798 96),(R Z4343 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1755,Z5233,Z1755,Z1755⟩,⟨(R u62 Z2367 62),Z6806,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3424,(R Z7593 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨Z897,(R Z4395 u112 112),Z897,Z897⟩,⟨(R Z1815 u107 107),(R Z5277 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6842 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z268,Z3719,Z7801,Z268⟩,⟨Z1108,Z4644,Z1108,Z1108⟩,⟨Z1925,(R Z5533 u107 107),Z1925,Z1925⟩,⟨Z2651,(R Z7000 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R Z4849 u76 76),Z1367,Z1367⟩,⟨(R u56 Z2050 56),(R Z5725 u112 112),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7290,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z677 u10 10),Z4114,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5002,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2257,(R Z6565 u28 28),Z2257,Z2257⟩,⟨(R Z3121 u122 122),Z7492,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,Z7713,(R u65 Z34 65)⟩,⟨Z961,(R Z4486 u112 112),Z961,Z961⟩,⟨Z1831,Z5420,Z1831,Z1831⟩,⟨(R u57 Z2515 57),Z6867,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z298,Z3756,Z7834,Z298⟩,⟨(R u7 Z1143 7),Z4703,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,(R Z5559 u112 112),Z1951,Z1951⟩,⟨(R u20 Z2670 20),Z7189,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z499,(R Z3990 u76 76),Z499,Z499⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z4874 u76 76) u107 107),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u57 Z2099 57),Z5762,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7353 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4223,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z5024 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2295,Z6759,Z2295,Z2295⟩,⟨Z3317,(R Z7522 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7742 u28 28),(R u65 Z71 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4554 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1853,Z5458,Z1853,Z1853⟩,⟨Z2579,Z6914,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z332 71),Z3787,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),(R (R Z4775 u76 76) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1974,Z5661,Z1974,Z1974⟩,⟨Z2706,(R Z7217 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z555,(R Z4020 u76 76),Z555,Z555⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4928 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u74 Z2175 74),(R Z5802 u107 107),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u121 Z2963 121),Z7400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z754,Z4328,Z754,Z754⟩,⟨Z1738,(R Z5213 u107 107),Z1738,Z1738⟩,⟨(R Z2345 u125 125),Z6790,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7567,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3675,(R Z7759 u28 28),(R Z189 u76 76)⟩,⟨Z1070,(R (R Z4596 u107 107) u112 112),Z1070,Z1070⟩,⟨Z1869,Z5483,Z1869,Z1869⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z4815 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2012 71),(R Z5688 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7253 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z638,Z4068,Z638,Z638⟩,⟨(R u96 Z1581 96),Z4968,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2215,(R Z6061 u28 28),Z2215,Z2215⟩,⟨(R u121 Z3046 121),(R Z7449 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4348,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z5251 u112 112),Z1760,Z1760⟩,⟨(R u126 Z2384 126),Z6811,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3437,Z7601,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7650 u28 28),(R u65 Z22 65)⟩,⟨Z909,Z4400,Z909,Z909⟩,⟨Z1819,(R Z5283 u107 107),Z1819,Z1819⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6846 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z286,Z3727,Z7818,Z286⟩,⟨Z1118,(R Z4654 u112 112),Z1118,Z1118⟩,⟨Z1931,Z5537,Z1931,Z1931⟩,⟨Z2657,Z7028,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z4853 u76 76),Z1374,Z1374⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5732 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u117 Z2864 117),(R Z7297 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z682,Z4200,Z682,Z682⟩,⟨Z1659,Z5006,Z1659,Z1659⟩,⟨Z2261,Z6653,Z2261,Z2261⟩,⟨(R u62 Z3192 62),Z7498,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7727,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z4495,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,Z5425,Z1836,Z1836⟩,⟨(R u121 Z2535 121),Z6878,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3760,Z7844,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z4739 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1956,(R Z5566 u112 112),Z1956,Z1956⟩,⟨(R u20 Z2675 20),Z7198,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z512,(R Z3996 u76 76),Z512,Z512⟩,⟨Z1447,(R Z4881 u76 76),Z1447,Z1447⟩,⟨(R u121 Z2126 121),(R Z5769 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),(R Z7359 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4228 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z5031,Z1718,Z1718⟩,⟨(R Z2316 u61 61),Z6763,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3333,(R Z7529 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R Z7746 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1028,Z4560,Z1028,Z1028⟩,⟨Z1857,Z5465,Z1857,Z1857⟩,⟨Z2589,Z6921,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z336 7),Z3826,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1210 96),(R Z4779 u76 76),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1981 7),Z5666,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7224,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4026 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u62 Z1509 62),Z4932,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2191,(R Z5818 u112 112),Z2191,Z2191⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7409,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z771,(R Z4334 u107 107),Z771,Z771⟩,⟨Z1743,Z5220,Z1743,Z1743⟩,⟨(R u62 Z2351 62),Z6795,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z194,Z3690,(R Z7763 u28 28),Z194⟩,⟨Z1081,(R Z4603 u107 107),Z1081,Z1081⟩,⟨(R Z1894 u53 53),(R Z5492 u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2634,Z6980,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1316 90),(R (R Z4819 u76 76) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u71 Z2019 71),Z5700,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7262,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z647,Z4083,Z647,Z647⟩,⟨(R Z1605 u127 127),(R Z4972 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2245,Z6213,Z2245,Z2245⟩,⟨Z3071,Z7470,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z847 65),Z4362,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5259 u107 107),Z1764,Z1764⟩,⟨(R Z2396 u112 112),Z6816,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3446,Z7613,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41282 ok41282)
