import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s34689 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342687) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 1116987273641525292) (lf 10805813393) (lf 10805813393)) (node (lf 7449731147) (lf 936845488643506184) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535279146) (lf 1071984266072408106) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 614411) (lf 85771235688476) (lf 614411) (lf 614411)) (node (lf 11068532865974057410572) (lf 1008922877649223764) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119311441748119) (lf 7305658327697637818380) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 8191237178713918963774) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 945840594210685075) (lf 1035945568885194763) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 105015642742935) (lf 1080990361923141704) (lf 105015642742935) (lf 105015642742935)) (node (lf 761947) (lf 1044953870738587668) (lf 761947) (lf 761947)) (lf 1711431637323710524)) (node (node (lf 14698127515) (lf 9150593952646429409308) (lf 14698127515) (lf 14698127515)) (node (lf 8338874188302428700867) (lf 666609718516678668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7305766425083811184672) (lf 7181475939) (lf 7181475939)) (lf 3178785))) (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 8855491092258906521644) (lf 15235080355) (lf 15235080355)) (node (lf 132506252353681) (lf 936856483759947784) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941613) (lf 7969876242132420296752) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 100064618414134) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1053962172457893978) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 999900281742016524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974947) (lf 8191327254005001420868) (lf 974947) (lf 974947))) (node (node (lf 1745045) (lf 1080990361923141643) (lf 1745045) (lf 1745045)) (node (lf 2039993) (lf 9150566961834990714964) (lf 2039993) (lf 2039993)) (node (lf 53332690034775) (lf 114361558548502) (lf 53332690034775) (lf 53332690034775)) (lf 17248821441)) (node (node (lf 85837127537679366701088780) (lf 125357211287592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 7969624018563054534664) (lf 1630279) (lf 1630279)) (node (lf 1603345246266892356) (lf 7305703377987562766374) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 1026920777310076982) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698602707) (lf 1071971069651173384) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 882809992917844030) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 123158187999243) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 1117021363334217834) (lf 26941189365801) (lf 26941189365801)) (node (lf 136903762043093) (lf 7231799298206673846292) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147479) (lf 999913480042299466) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 8412535038512355262492) (lf 10805764245) (lf 10805764245)) (node (lf 12819292335) (lf 8486511197877514797142) (lf 12819292335) (lf 12819292335)) (node (lf 1008928926708908190) (lf 127557308694550) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326217)) (node (node (lf 990879889489035404) (lf 1053958868151468072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035945575865442438) (lf 828744803935240200) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726957799) (lf 8191237165519779430438) (lf 135805726957799) (lf 135805726957799)) (lf 3162439))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 9150566945342316298294) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 7453151215494289850380) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994799) (lf 999907981276201030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 125353386082376) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880016) (lf 1008926169741606984) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287405265141786) (lf 114361558532116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1693419988264583256)) (node (node (lf 14563942537) (lf 1053928081825792028) (lf 14563942537) (lf 14563942537)) (node (lf 1153027619828400288) (lf 8855473103149164445786) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025113761) (lf 7305658338692754096160) (lf 123710025113761) (lf 123710025113761)) (lf 3162391)) (node (node (lf 10671579287) (lf 963875884916981804) (lf 10671579287) (lf 10671579287)) (node (lf 981897982089117834) (lf 828753600028393480) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870068535266164902) (lf 1044957170481479718) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539277)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 8634031084182186917932) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027448523) (lf 891813890416492552) (lf 14027448523) (lf 14027448523)) (node (lf 131407546245323) (lf 909828291610361904) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 15906218155) (lf 1080980471687282772) (lf 15906218155) (lf 15906218155)) (node (lf 119311441649815) (lf 7453250294686092181516) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 972891881472720958) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 1008926172627337306) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107989974287311014) (lf 1117024657037197384) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510321693) (lf 936836693489877014) (lf 6510321693) (lf 6510321693)) (lf 17181802716)) (node (node (lf 8043492070650799079562) (lf 9150666010240467468316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778593349) (lf 101166210785318) (lf 6778593349) (lf 6778593349)) (node (lf 15504023779) (lf 936857584882204704) (lf 15504023779) (lf 15504023779)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 1417349) (lf 954868686333313078) (lf 1417349) (lf 1417349)) (node (lf 1080987069898670224) (lf 8781532959386884407304) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7315742765) (lf 7969885249331675054128) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 1035927978913873974) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1035951072483262560) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 936856484028383244) (lf 53332287348821) (lf 53332287348821)) (node (lf 679987) (lf 8191264204709729747014) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1117021359777448042) (lf 1237015) (lf 1237015)) (node (lf 1556634) (lf 8634103163766457532500) (lf 1556634) (lf 1556634)) (node (lf 6510338127) (lf 1071957876451164182) (lf 6510338127) (lf 6510338127)) (lf 3227907)) (node (node (lf 88521223397517) (lf 116553870278696) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 6124985639985762959368) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 891813892429758502) (lf 15906709733) (lf 15906709733)) (lf 3457325))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 8043735279319965663286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569875) (lf 1044957168468213768) (lf 14698569875) (lf 14698569875)) (node (lf 7584211051) (lf 999903583229689918) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 126456722931723) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1008922871206674504) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885015) (lf 7231871355800711905300) (lf 16711885015) (lf 16711885015)) (node (lf 974903) (lf 1044953874362466378) (lf 974903) (lf 974903))) (node (node (lf 12416458903) (lf 981890282352754716) (lf 12416458903) (lf 12416458903)) (node (lf 106115691389089) (lf 8634103164865969160278) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 936836693758312474) (lf 53332690018337) (lf 53332690018337)) (lf 3293453)) (node (node (lf 4228128799) (lf 1053959967663112232) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 936831194992132104) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805324288167) (lf 7969885243834116915238) (lf 135805324288167) (lf 135805324288167)) (lf 3293511))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 9150666024534118629430) (lf 15771984035) (lf 15771984035)) (node (lf 972894631594852500) (lf 1044916486805815308) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1080995317913600174) (lf 127556906319946) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14027202705) (lf 136348502523976) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1080983764853276744) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 8191237155624174780436) (lf 122610245066955) (lf 122610245066955)) (lf 141303956300009)) (node (node (lf 972865490509791368) (lf 8265096193911231774748) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033746499) (lf 8634103170363527299168) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 8781415878990712094752) (lf 123709890896033) (lf 123709890896033)) (lf 3293463)) (node (node (lf 14966579351) (lf 1035933478955040812) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478159274122) (lf 7969741112153366380552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 7305703380186586021930) (lf 136905372803303) (lf 136905372803303)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 8855401020266358947884) (lf 15101075617) (lf 15101075617)) (node (lf 13893198023) (lf 999900281473581064) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962027) (lf 127555698294832) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 117656804573224) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 1026938375670366294) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 936845488911941644) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 1044943978355015748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 8486466160781729382484) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1044926383081701398) (lf 15101305051) (lf 15101305051)) (lf 210014640521278)) (node (node (lf 15944730714125) (lf 1080958476085461032) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 114362363584580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 972891879459455008) (lf 15772475619) (lf 15772475619)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 125355869618308) (lf 1026926280371372086) (lf 125355869618308) (lf 125355869618308)) (node (lf 5839167571) (lf 8191246156226359771144) (lf 5839167571) (lf 5839167571)) (node (lf 893029) (lf 7969903263730184568880) (lf 893029) (lf 893029))) (node (node (lf 1433745) (lf 12885491723) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1035953271506518116) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 7969885229540465754124) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 999913479773864006) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 864785696924467228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 173726931189788) (lf 8855491114249139077204) (lf 173726931189788) (lf 173726931189788)) (node (lf 123710025195727) (lf 1044942875756363798) (lf 123710025195727) (lf 123710025195727)) (lf 3482023)) (node (node (lf 121506572230797) (lf 126450682888232) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848774) (lf 7305577260705321746440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 8634031089679745056822) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400632900) (lf 5903624713299868942348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927727) (lf 114362364133444) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731785) (lf 136352327729163) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1080980466318344264) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 6494019607249497178132) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 1071975472529522776) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139159) (lf 1053947876390813724) (lf 14564139159) (lf 14564139159)) (node (lf 141300197744801) (lf 9150639020528540401750) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457315872) (lf 891813891624452122) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260687)) (node (node (lf 6375596059) (lf 1053965465221333032) (lf 6375596059) (lf 6375596059)) (node (lf 7181295691) (lf 828747002958528520) (lf 7181295691) (lf 7181295691)) (node (lf 127008828350631) (lf 7969903258232626429990) (lf 127008828350631) (lf 127008828350631)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 3473791) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 123158187999304) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 7305604284502109274124) (lf 52232775721031) (lf 52232775721031)) (node (lf 202317723713644) (lf 130855843856494) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1812111379) (lf 1026937272333533268) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1053965465221333064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 8191246162823429537812) (lf 999920078253867210) (lf 999920078253867210)) (lf 1153058410315186392)) (node (node (lf 972878685320413320) (lf 8043744272225569259548) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13624713411) (lf 9150639026026098540640) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191888) (lf 936845490254118944) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244315)) (node (node (lf 1297054836638056464) (lf 954857684640268332) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1495245658788495372) (lf 7305676339897124077576) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 131957033582820) (lf 127555698245674) (lf 131957033582820) (lf 131957033582820)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 9150566939844758159404) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 936853185225015304) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458690218) (lf 7969849220534656024624) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 1117010368217940054) (lf 3288719399) (lf 3288719399)) (node (lf 135804116066455) (lf 882806691430170636) (lf 135804116066455) (lf 135804116066455)) (node (lf 8892402629997261095088) (lf 972891881875374148) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1286293) (lf 1035953265466703883) (lf 1286293) (lf 1286293)) (node (lf 136902151184567) (lf 8265123246295321624660) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 7969786155846221561878) (lf 15101304989) (lf 15101304989)) (lf 17249018081)) (node (node (lf 33537319477269) (lf 116561118134312) (lf 33537319477269) (lf 33537319477269)) (node (lf 116561454579844) (lf 828739306377019400) (lf 116561454579844) (lf 116561454579844)) (node (lf 15772442787) (lf 1044953871543894048) (lf 15772442787) (lf 15772442787)) (lf 3522857))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 954863182198407222) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430150867) (lf 1044946173351772168) (lf 14430150867) (lf 14430150867)) (node (lf 15906726117) (lf 1071971072335527984) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695883) (lf 117660630179926) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1053968769527660646) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 999913475881549836) (lf 66526426865737) (lf 66526426865737)) (node (lf 958549) (lf 1044953874094030918) (lf 958549) (lf 958549))) (node (node (lf 14429905047) (lf 819740898920677404) (lf 14429905047) (lf 14429905047)) (node (lf 12953575607) (lf 8412697199984778100822) (lf 12953575607) (lf 12953575607)) (node (lf 122610245099679) (lf 936859783234404374) (lf 122610245099679) (lf 122610245099679)) (lf 3211529)) (node (node (lf 720662262378037388) (lf 981901273039798312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 1044916486537379848) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012120989734) (lf 1044939578295173158) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3309887))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8412679167994082541622) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 828743704692031500) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090799) (lf 1071964475802632260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 117657073008712) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 1026938369496236104) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625001034) (lf 936845489448812564) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16577781943) (lf 1044957173836922968) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 963856087936204828) (lf 12416360585) (lf 12416360585)) (node (lf 869299194036617376) (lf 8634085152666482901082) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212065) (lf 7453376403172240179226) (lf 123710025212065) (lf 123710025212065)) (lf 3195157)) (node (node (lf 10805829787) (lf 8043600165833586163756) (lf 10805829787) (lf 10805829787)) (node (lf 120410416439491) (lf 828750301493461000) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870068535266394310) (lf 127557308825638) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391821))) (node (node (node (lf 1138699) (lf 117656804573195) (lf 1138699) (lf 1138699)) (node (lf 11068532865974057410602) (lf 131954281152584) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 103367511432038939215151174) (lf 7305631306099873546252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 127558248497246) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1053967664244621384) (lf 135802505339063) (lf 135802505339063)) (node (lf 999919527894007962) (lf 999913476418420756) (lf 999919527894007962) (lf 999919527894007962)) (lf 1153058409375531192)) (node (node (lf 10404368998033136959498) (lf 8634058096983858167836) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 9150666049822886068324) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 891813892027105312) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3440925)) (node (node (lf 106113677910173) (lf 1026915279751938092) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495254456089477132) (lf 8781415865796572561416) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1925227) (lf 8781541985277836836906) (lf 1925227) (lf 1925227)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 7896161321232462676012) (lf 12953329821) (lf 12953329821)) (node (lf 6375989319) (lf 1044931879700398088) (lf 6375989319) (lf 6375989319)) (node (lf 13355929156955920744490) (lf 855785096081817648) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1155211) (lf 954848891969896476) (lf 1155211) (lf 1155211)) (node (lf 11879686315) (lf 1026937276158738516) (lf 11879686315) (lf 11879686315)) (node (lf 122610110881991) (lf 936839991353720844) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363537) (lf 936857586895470654) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 1117019159478976584) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869853) (lf 1044957169273520148) (lf 6241869853) (lf 6241869853)) (lf 2105581)) (node (node (lf 10671579283) (lf 9150611967044938924060) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 747674511809495052) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7305793446681575456800) (lf 7181492323) (lf 7181492323)) (lf 3211553))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 1417379) (lf 9150638997438796218412) (lf 1417379) (lf 1417379)) (node (lf 131956429430990) (lf 7969876220142187741192) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584194667) (lf 8191237171017337569328) (lf 7584194667) (lf 7584194667))) (node (node (lf 385055) (lf 954863185621057590) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1080983770222166106) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 127555697999884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974931) (lf 1044953873959813188) (lf 974931) (lf 974931))) (node (node (lf 10537312389) (lf 1117019160485757030) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 8634085149367948017748) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 972878684648833046) (lf 6510338139) (lf 6510338139)) (lf 1157561459784024256)) (node (node (lf 85837127663781805736280076) (lf 126456722931752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47833655337027) (lf 1044912088490803208) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638241507) (lf 936845490656772134) (lf 15638241507) (lf 15638241507)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1053942375476953142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134467) (lf 8191327221019652587528) (lf 14430134467) (lf 14430134467)) (node (lf 1080994218402152620) (lf 891817192172601406) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1695903) (lf 125357211287563) (lf 1695903) (lf 1695903)) (node (lf 62125695688749) (lf 1117024661869101168) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384981) (lf 936833394820726804) (lf 14564384981) (lf 14564384981)) (node (lf 8121147447) (lf 127557309120586) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 105563585839132) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 8634085150467459645526) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926440472734) (lf 1071971070590697494) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178765)) (node (node (lf 1302559) (lf 1117009263874179112) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 7231799291609604079624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1044942876830105638) (lf 131407277777095) (lf 131407277777095)) (lf 3211591))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 8412724203990356328502) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510330671253) (lf 936830095748923404) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796814) (lf 127556637884486) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14026940553) (lf 126452897726536) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564863632) (lf 1026940568519524424) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610379350171) (lf 972878684514615316) (lf 122610379350171) (lf 122610379350171)) (lf 206716307161204)) (node (node (lf 14564139169) (lf 1080949679992668188) (lf 14564139169) (lf 14564139169)) (node (lf 1597507) (lf 9150621008329054142554) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 1044926383752790048) (lf 141302345490593) (lf 141302345490593)) (lf 3211543)) (node (node (lf 12819095707) (lf 981890283426496556) (lf 12819095707) (lf 12819095707)) (node (lf 1053955576127045770) (lf 7231871349203642138632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9076870067985174806694) (lf 1071984265803972646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 8855392013067104190508) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027448519) (lf 909828288926007304) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245291) (lf 114361558761520) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1155085) (lf 1116978478555529244) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1117009268706312276) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415255) (lf 8781415867995595816972) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 7453376426261984362564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10537312403) (lf 1035947767908483083) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974287310998) (lf 8043744303011894837332) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 761941) (lf 8191075027137100775446) (lf 761941) (lf 761941)) (lf 7449862207)) (node (node (lf 1286173) (lf 105564659351592) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 114361021407280) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 7969885240535582031904) (lf 15772459235) (lf 15772459235)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 1876141) (lf 963875885588070454) (lf 1876141) (lf 1876141)) (node (lf 1080987069898670224) (lf 7453376393276635529224) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584194661) (lf 8191246178216592326704) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187979) (lf 1035927976698888203) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1053965470992777312) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 7969876222341210996748) (lf 48934106603593) (lf 48934106603593)) (node (lf 13651122103079349665842) (lf 1044946177512521798) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10256632915856606773254) (lf 1117024658312331376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12752076954) (lf 9150611997831264501844) (lf 12752076954) (lf 12752076954)) (node (lf 6376087639) (lf 8781505945485701529622) (lf 6376087639) (lf 6376087639)) (lf 3252619)) (node (node (lf 121506840682651) (lf 117653516124200) (lf 121506840682651) (lf 121506840682651)) (node (lf 98530627489893313900199942) (lf 6493920521460625080328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 909828290939273254) (lf 15638241477) (lf 15638241477)) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8265096208204882935862) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043744303020015894674) (lf 1071984263790706696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211047) (lf 1071961177267748926) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 128655746220043) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 1026937269984591944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930389) (lf 7305658332095684329492) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986798679) (lf 1071984268219891786) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942551) (lf 1008911880117026844) (lf 14563942551) (lf 14563942551)) (node (lf 141300197744825) (lf 9150611998930776129622) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332555800609) (lf 8191075029336124031002) (lf 53332555800609) (lf 53332555800609)) (lf 3162383)) (node (node (lf 6375612447) (lf 1008926169741606952) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 7969669054559328321544) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608413863) (lf 8191246172719034187814) (lf 128108608413863) (lf 128108608413863)) (lf 3342663))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 116561118134344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990909030104334484) (lf 8781316788803793485836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1080995317645164718) (lf 118761215950936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7674638256168252833928) (lf 963886877550231636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 1117012562409111624) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 1044942875622146068) (lf 122610245066907) (lf 122610245066907)) (lf 136905775456473)) (node (node (lf 972878685320429716) (lf 8634031075386093895708) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5570617411) (lf 8634112177562782056544) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441489) (lf 828759099197227040) (lf 141302345441489) (lf 141302345441489)) (lf 3326231)) (node (node (lf 14966841503) (lf 1053947877464555564) (lf 14966841503) (lf 14966841503)) (node (lf 5033730061) (lf 1044926382142177288) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803301) (lf 936845490925207594) (lf 136905372803301) (lf 136905372803301)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 9150548925446248644652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14966972619) (lf 127555697967112) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 1071957878195994672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 123154362794024) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 1035945574925123670) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653068487) (lf 7969786150348663422988) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419117745) (lf 8781541999571487998020) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108525670547) (lf 1035951066443415563) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 8634040113371674230868) (lf 1515703) (lf 1515703)) (node (lf 14832853205) (lf 6494019608349008805910) (lf 14832853205) (lf 14832853205)) (lf 210014103650366)) (node (node (lf 33537051025429) (lf 963870381587218472) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 999913477223727136) (lf 15504007363) (lf 15504007363)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1035933479626129462) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 1044943974328483848) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 1044946176036126768) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 12886040648) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1053967670016032868) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 1044943974596919308) (lf 66526426882121) (lf 66526426882121)) (node (lf 16510632146) (lf 127557309087814) (lf 16510632146) (lf 16510632146))) (node (node (lf 14429642899) (lf 774704902646890524) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 9150639019429028773972) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 936857584211116054) (lf 123710025162959) (lf 123710025162959)) (lf 3514795)) (node (node (lf 88521223348365) (lf 128649974579240) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 936830095480487944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 127555698212902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359031))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 162730942472230) (lf 9150539923744552026166) (lf 162730942472230) (lf 162730942472230)) (node (lf 102762974726248130400632852) (lf 6124985642184786214924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 972885284000301124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 116557292929096) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1117009263874179144) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570708) (lf 8781415872393642328084) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130775) (lf 127558248693854) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805747849) (lf 1080969474155085852) (lf 10805747849) (lf 10805747849)) (node (lf 106115288670369) (lf 9150666042126304673878) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401323098144) (lf 999900282681540634) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293455)) (node (node (lf 4228112407) (lf 864791195556429868) (lf 4228112407) (lf 4228112407)) (node (lf 7181262915) (lf 7305604282303086018568) (lf 7181262915) (lf 7181262915)) (node (lf 135805726941383) (lf 1044946175365038118) (lf 135805726941383) (lf 135805726941383)) (lf 3260747))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 125357211287624) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775720983) (lf 7453178237092054122508) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792662171696) (lf 999917876880851032) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812127763) (lf 1035944471588290644) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 1080987063388209224) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 1044943975133790228) (lf 999920078253867162) (lf 999920078253867162)) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 8634040082585348653084) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 9150666047623862812768) (lf 14161584323) (lf 14161584323)) (node (lf 8302034753247350751392) (lf 1044931881311010848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277083)) (node (node (lf 10625756950164884652048) (lf 963864884029227052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1495254454881517580) (lf 936842190108573704) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 136355080093924) (lf 1071957877793341482) (lf 136355080093924) (lf 136355080093924)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 8634085127377715462188) (lf 1400995) (lf 1400995)) (node (lf 16040845519) (lf 1044939576281907208) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458493610) (lf 1044939578966261808) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 774704907479523466) (lf 105564659351563) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 1008926176184107098) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 891813890684928012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445818464107209818288) (lf 999913479639646276) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295474325) (lf 1080989262411497483) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 8486484175180238897236) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 8781442895090918227990) (lf 14832803997) (lf 14832803997)) (lf 17249018049)) (node (node (lf 33537319477261) (lf 117660629778472) (lf 33537319477261) (lf 33537319477261)) (node (lf 125357547602052) (lf 7305541231908302716936) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 828755801064947750) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 56628003266595) (lf 963870381587365942) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698586323) (lf 972891877848842248) (lf 14698586323) (lf 14698586323)) (node (lf 15906726061) (lf 8191327243009885143088) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302663) (lf 117660629778443) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1080990367291932774) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 127557308612620) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 1044957172628963398) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 7822239228152575868956) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 8486484176279750525014) (lf 12953575599) (lf 12953575599)) (node (lf 1008928926708973774) (lf 7969903249436533407766) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3227913)) (node (node (lf 990879889489084564) (lf 1008922871206674472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 8781316786604770230280) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777123) (lf 7305793449980110340134) (lf 131407277777123) (lf 131407277777123)) (lf 3350935))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 9150548930943806783542) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058063) (lf 909835988728627270) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 119855827861576) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 1053959967663112264) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765570287955625000986) (lf 1044931880505704468) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16577650871) (lf 1071984269159415896) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563844233) (lf 981870486714122268) (lf 14563844233) (lf 14563844233)) (node (lf 1153027620231119024) (lf 8855446081551400173658) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179345) (lf 936857584479551514) (lf 123710025179345) (lf 123710025179345)) (lf 3227925)) (node (node (lf 10805829783) (lf 8264961094718503436332) (lf 10805829783) (lf 10805829783)) (node (lf 129206509461699) (lf 7305631303900850290696) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266394278) (lf 1071971071664439334) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440973))) (node (node (node (lf 106507) (lf 126452897726475) (lf 106507) (lf 106507)) (node (lf 11068532859376786292748) (lf 136352327729224) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511405016791359471638) (lf 936836692818788364) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192107185) (lf 1071978769453793374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1080989262411497544) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 127557308678164) (lf 1810525) (lf 1810525)) (lf 893021)) (node (node (lf 10671595675) (lf 9150566931048665137180) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 9150639029324633423974) (lf 15235342531) (lf 15235342531)) (node (lf 9445746396616225063072) (lf 114361558630432) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3473693)) (node (node (lf 123705863954589) (lf 1035922479140896812) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 828759097586614280) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 936859784576581674) (lf 61030076604459) (lf 61030076604459)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 8043735273822407524396) (lf 15100813469) (lf 15100813469)) (node (lf 7449731143) (lf 855785093397463048) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164155175485482) (lf 882806693846089776) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 963856091224653852) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1035944475413495892) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 1044926382410612748) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 7969885257028256448574) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243008891726479364) (lf 1117010364392734806) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 1080992560946430024) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 828747003898052630) (lf 6510321749) (lf 6510321749)) (lf 2105565)) (node (node (lf 14698143899) (lf 8634112140179386712092) (lf 14698143899) (lf 14698143899)) (node (lf 4899512387) (lf 792710508083281932) (lf 4899512387) (lf 4899512387)) (node (lf 6913024067) (lf 936856485370560544) (lf 6913024067) (lf 6913024067)) (lf 3244321))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 15369347235) (lf 9150666019036560490540) (lf 15369347235) (lf 15369347235)) (node (lf 123159329751184) (lf 8191237149027105013768) (lf 123159329751184) (lf 123159329751184)) (node (lf 7315742821) (lf 1044942877501194288) (lf 7315742821) (lf 7315742821))) (node (node (lf 647199) (lf 963870384875814966) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1117012567241195610) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 1071957875780075532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 1044957172494745668) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 1117019159478976523) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819194011) (lf 8855446078252865290324) (lf 12819194011) (lf 12819194011)) (node (lf 53332690001999) (lf 999900282413105174) (lf 53332690001999) (lf 53332690001999)) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 131954281152552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 5534689829625983565832) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789637) (lf 855785095410728998) (lf 15369789637) (lf 15369789637)) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 1116992771199664182) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 1044953869933281288) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 114361961480254) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 125357211607140) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 963886874261880904) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930391) (lf 936836693355659284) (lf 136904298930391) (lf 136904298930391)) (node (lf 974951) (lf 1071971074080358474) (lf 974951) (lf 974951))) (node (node (lf 12416376981) (lf 954868684588482588) (lf 12416376981) (lf 12416376981)) (node (lf 864796144030826654) (lf 8855446079352376918102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1044953870872805398) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195149)) (node (node (lf 2214846491) (lf 981902372551442472) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964805) (lf 7305586267904576503816) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 7453376409769309945894) (lf 131407277777063) (lf 131407277777063)) (lf 3227975))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 15772000427) (lf 8486511180285328752694) (lf 15772000427) (lf 15772000427)) (node (lf 990910679573217476) (lf 7969660049559096819724) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317913796782) (lf 1071965575314260038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879587985) (lf 126450682888203) (lf 11879587985) (lf 11879587985)) (node (lf 1515669) (lf 1035947767908483144) (lf 1515669) (lf 1515669)) (node (lf 121510733439131) (lf 936856484565254164) (lf 121510733439131) (lf 121510733439131)) (lf 1693419988264583256)) (node (node (lf 14564139145) (lf 1116978477548503068) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 9150639022727563657306) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 6494019613846566944800) (lf 123709890961617) (lf 123709890961617)) (lf 3227927)) (node (node (lf 14966579355) (lf 1008911881190768684) (lf 14966579355) (lf 14966579355)) (node (lf 1053962173398212746) (lf 7305658325498614562824) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789404901) (lf 828759099868315690) (lf 132506789404901) (lf 132506789404901)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 9150539918246993887276) (lf 12953329809) (lf 12953329809)) (node (lf 14966989007) (lf 114361558433800) (lf 14966989007) (lf 14966989007)) (node (lf 130307900137643) (lf 972878686393663536) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3020136461) (lf 12885229579) (lf 3020136461) (lf 3020136461)) (node (lf 11879686285) (lf 981902379396579414) (lf 11879686285) (lf 11879686285)) (node (lf 122609976631495) (lf 828759097855049740) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419314385) (lf 936857587298123844) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220755) (lf 1080983766396960858) (lf 1220755) (lf 1220755)) (node (lf 1107986675685179542) (lf 8265105231896812109908) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 1044923084546768918) (lf 6241820701) (lf 6241820701)) (lf 210014640652382)) (node (node (lf 18143888236565) (lf 1026915279751708712) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778691653) (lf 127555160940592) (lf 6778691653) (lf 6778691653)) (node (lf 15369789635) (lf 8191246169420499304480) (lf 15369789635) (lf 15369789635)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 15369347205) (lf 981890284097585206) (lf 15369347205) (lf 15369347205)) (node (lf 131956429430928) (lf 936857583271591944) (lf 131956429430928) (lf 131956429430928)) (node (lf 925805) (lf 1044943977012838448) (lf 925805) (lf 925805))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1080987068757049440) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 7453376395475658784780) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 8781560015069509140550) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 105563585576988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1392794) (lf 8634112170965712289876) (lf 1392794) (lf 1392794)) (node (lf 105784551419033653416149022) (lf 936856484699471894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3285391)) (node (node (lf 86322065875085) (lf 123151745351720) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 828743704423596040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 114361558679590) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 8412670160794827784246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1744981) (lf 5534689831825006821388) (lf 1744981) (lf 1744981)) (node (lf 7449960551) (lf 891820490707484740) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731789) (lf 128655746490474) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 1035944469373550664) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 1044926382947483668) (lf 15101272277) (lf 15101272277)) (node (lf 7986798647) (lf 999917878491463768) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416376969) (lf 1026926278626541596) (lf 12416376969) (lf 12416376969)) (node (lf 106115691323553) (lf 8634112172065223917654) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348696) (lf 828753601236353050) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211535)) (node (node (lf 2080595991) (lf 1117012562409111592) (lf 2080595991) (lf 2080595991)) (node (lf 1477229061188665412) (lf 8191029983444245594120) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131407143526599) (lf 1044943976341749798) (lf 131407143526599) (lf 131407143526599)) (lf 3408201))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 117660629778504) (lf 1417261) (lf 1417261)) (node (lf 990910679573102740) (lf 936831195260567564) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1076488969238724782) (lf 122059750834270) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 981901276059746388) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1026943867054456904) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 936857584076898324) (lf 122610245001371) (lf 122610245001371)) (lf 141303956185305)) (node (node (lf 972878684649324680) (lf 8855392004271011168284) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6644359235) (lf 8855473106447699329120) (lf 6644359235) (lf 6644359235)) (node (lf 123709622460577) (lf 7231916398394055458848) (lf 123709622460577) (lf 123709622460577)) (lf 3162395)) (node (node (lf 8191210140627843104918) (lf 1080969475228827692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7315431437) (lf 828755799051681800) (lf 7315431437) (lf 7315431437)) (node (lf 1117024664621465828) (lf 7969786166841337839658) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 1071957875511640072) (lf 16040714443) (lf 16040714443)) (node (lf 129207851638955) (lf 7305766433879904206896) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 126452897726504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1053959973434638422) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 1044931879968833548) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107210014928) (lf 936859786321412164) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408787) (lf 1117015861950873696) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 8855401042256591503444) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 8781415873493153955862) (lf 14832853149) (lf 14832853149)) (lf 1720439936224313406)) (node (node (lf 33537051025421) (lf 1008906378532012072) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377182341) (lf 5682227753418909384712) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 127557308776480) (lf 15504007331) (lf 15504007331)) (lf 3408169))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 1053947878135644214) (lf 30239321546787) (lf 30239321546787)) (node (lf 5704933395) (lf 936859782294880264) (lf 5704933395) (lf 5704933395)) (node (lf 892973) (lf 972891880533196848) (lf 892973) (lf 892973))) (node (node (lf 1302667) (lf 116561118134283) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1080989267780304996) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 7969903243938975268876) (lf 53332287332425) (lf 53332287332425)) (node (lf 991349) (lf 1071971073811923014) (lf 991349) (lf 991349))) (node (node (lf 12282224791) (lf 8264916049926136627228) (lf 12282224791) (lf 12282224791)) (node (lf 4228309039) (lf 9150666041026793046100) (lf 4228309039) (lf 4228309039)) (node (lf 123710025162911) (lf 8191246163922941165590) (lf 123710025162911) (lf 123710025162911)) (lf 3383707)) (node (node (lf 121506840682637) (lf 136347495497768) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393151171) (lf 7969660047360073564168) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219110) (lf 1071957877524906022) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 162730472685576) (lf 8043744286519220420662) (lf 162730472685576) (lf 162730472685576)) (node (lf 102762974726246480931749908) (lf 6272559594774731063308) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192090855) (lf 999906881764573252) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 116557561364552) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 981902372551442504) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 7231916391796985692180) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1071978771064406110) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458901) (lf 1116998271174115356) (lf 12416458901) (lf 12416458901)) (node (lf 141300197695665) (lf 8412724223781565628506) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212121) (lf 127555698114586) (lf 123710025212121) (lf 123710025212121)) (lf 3326223)) (node (node (lf 6375596055) (lf 819749695013699628) (lf 6375596055) (lf 6375596055)) (node (lf 7181393995) (lf 936833394015420424) (lf 7181393995) (lf 7181393995)) (node (lf 131407143297191) (lf 972891879862108198) (lf 131407143297191) (lf 131407143297191)) (lf 3342667))) (node (node (node (lf 9740205152083120300038) (lf 9060024331) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 126456722931784) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106488855) (lf 936833394283855884) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662171696) (lf 127557845844056) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 1035944469373550603) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1117015860944044104) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 7969903248337021779988) (lf 999920078253801626) (lf 999920078253801626)) (lf 1153058410315055288)) (node (node (lf 10404098780955983101962) (lf 8855401011470265925660) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 8855491123045232099428) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005191840) (lf 8781442900588476366880) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293467)) (node (node (lf 1297089471455674384) (lf 981879282807144492) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1495254456089526284) (lf 7969759126551875895304) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 136355549880550) (lf 7969876238833885413418) (lf 136355549880550) (lf 136355549880550)) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 9150593961442522431532) (lf 1859747) (lf 1859747)) (node (lf 8781650092566125297862) (lf 7305793433487435923464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1062978719843958954) (lf 7305793455477668479024) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 774704907278172292) (lf 1035922479140667403) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 1026940574693621850) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 114361558466572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445818464106941382832) (lf 127557309071428) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220741) (lf 1117018060974129252) (lf 1220741) (lf 1220741)) (node (lf 1581241) (lf 8634058127770183745620) (lf 1581241) (lf 1581241)) (node (lf 1008927827197329564) (lf 882806692101259286) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17248952545)) (node (node (lf 51129505521677) (lf 119859653066792) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026937276495052932) (lf 7453115184498247565320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604257418382426180) (lf 1044928583178731558) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 981884780365283382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916739) (lf 999913475613114376) (lf 14295916739) (lf 14295916739)) (node (lf 16175177957) (lf 1044953872617635888) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433735) (lf 117660630212694) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1117019164310962278) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987498056) (lf 1071971069919608844) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 991351) (lf 8781650087062056714310) (lf 991351) (lf 991351))) (node (node (lf 118209782145171) (lf 8043600157037493141532) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575583) (lf 8855419057754612645974) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 972891878788366358) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260681)) (node (node (lf 990879889489084556) (lf 1026937269984591912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177349128326) (lf 5682272789415183171592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 936856485773213734) (lf 128108608643271) (lf 128108608643271)) (lf 3547567))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 8265123229802647207990) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237829) (lf 7231790286609372577804) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192058031) (lf 114362498351174) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 123154362794056) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 1080981565829988424) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765570287955624935450) (lf 8781442893991406600212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 1117028512710705334)) (node (node (lf 14564139157) (lf 1008892084880998428) (lf 14564139157) (lf 14564139157)) (node (lf 1153027620231119008) (lf 9150593986731289870426) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025179297) (lf 828753601639006240) (lf 123710025179297) (lf 123710025179297)) (lf 3277077)) (node (node (lf 12819112095) (lf 105564659580972) (lf 12819112095) (lf 12819112095)) (node (lf 129207314800843) (lf 936836692550352904) (lf 129207314800843) (lf 129207314800843)) (node (lf 8781695141208057757862) (lf 8191327237512327004198) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457357))) (node (node (node (lf 221195) (lf 105563585478667) (lf 221195) (lf 221195)) (node (lf 90673421238059478307651596) (lf 963886881375436884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610110882003) (lf 828753600296828940) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419363561) (lf 130857454469230) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1117018059967332424) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1071971070456479764) (lf 6510321755) (lf 6510321755)) (lf 892989)) (node (node (lf 10537361555) (lf 8412724189696705167388) (lf 10537361555) (lf 10537361555)) (node (lf 14161633475) (lf 9150666050922397696102) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 999900283084193824) (lf 1859683) (lf 1859683)) (lf 3490077)) (node (node (lf 12953329823) (lf 1053936877918814252) (lf 12953329823) (lf 12953329823)) (node (lf 5302214727) (lf 7231916385199915925512) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535475786) (lf 1071971071932874794) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3277151))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 8265096202707324796972) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449862223) (lf 882806691161735176) (lf 7449862223) (lf 7449862223)) (node (lf 131407546245347) (lf 891813893100847152) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1400971) (lf 1008892087498440732) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 1053958873923010644) (lf 11611234445) (lf 11611234445)) (node (lf 135804250415303) (lf 6494019602851450667020) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 8191246185913173721150) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981046450943836164) (lf 1008926172358901850) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855785096552431766) (lf 1117021358502264904) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 794717) (lf 7305631311597431685142) (lf 794717) (lf 794717)) (lf 1941725)) (node (node (lf 14698111123) (lf 9150638988642703196188) (lf 14698111123) (lf 14698111123)) (node (lf 5704851525) (lf 999876090942701580) (lf 5704851525) (lf 5704851525)) (node (lf 6913024035) (lf 1044942876427452448) (lf 6913024035) (lf 6913024035)) (lf 3277089))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 1876131) (lf 105565330669622) (lf 1876131) (lf 1876131)) (node (lf 131955422773392) (lf 1044942874816839688) (lf 131955422773392) (lf 131955422773392)) (node (lf 893035) (lf 936857585955946544) (lf 893035) (lf 893035))) (node (node (lf 647215) (lf 1008906381149601846) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1026943873228505184) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 7305793435686459179020) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 936859786455629894) (lf 811059) (lf 811059))) (node (node (lf 14295474325) (lf 1080992560946429963) (lf 14295474325) (lf 14295474325)) (node (lf 1556650) (lf 9150593983432754987092) (lf 1556650) (lf 1556650)) (node (lf 6510338135) (lf 127555698081814) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 88521223397525) (lf 136352327729192) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151028807) (lf 5903624711100845686792) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132933) (lf 882806693175001126) (lf 130307766132933) (lf 130307766132933)) (lf 3391789))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 7896161326730020814902) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569923) (lf 8781623031379431981064) (lf 14698569923) (lf 14698569923)) (node (lf 62129856929895) (lf 972881985465417790) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 126456723202150) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 981901273039798344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272279) (lf 828753600833699860) (lf 15101272279) (lf 15101272279)) (node (lf 974935) (lf 8191327257303536304202) (lf 974935) (lf 974935))) (node (node (lf 14563860629) (lf 963875883843239964) (lf 14563860629) (lf 14563860629)) (node (lf 106115691389105) (lf 9150593984532266614870) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 7305631313796454940698) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 2214846487) (lf 1035945568885194792) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 7453160220494521352200) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 936857585284857894) (lf 135805324288199) (lf 135805324288199)) (lf 3260743))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 9150639002936354357302) (lf 15772016811) (lf 15772016811)) (node (lf 990910679573217428) (lf 8191020978444014092300) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8855513644349823500462) (lf 114362766786634) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 128651921014856) (lf 14027071633) (lf 14027071633)) (node (lf 1507476) (lf 1053962166686400584) (lf 1507476) (lf 1507476)) (node (lf 121510733373595) (lf 7969876226739257507860) (lf 121510733373595) (lf 121510733373595)) (lf 206716307144792)) (node (node (lf 828750302433935496) (lf 7896161312436369653788) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033730115) (lf 9150666044325327929434) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 7305676353091263610912) (lf 123709890961569) (lf 123709890961569)) (lf 3277079)) (node (node (lf 12819095703) (lf 1026926279700283436) (lf 12819095703) (lf 12819095703)) (node (lf 1053962173196812426) (lf 936839991085285384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835916005) (lf 7010555475006696325162) (lf 136904835916005) (lf 136904835916005)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 8634040091381441675308) (lf 15100813457) (lf 15100813457)) (node (lf 16040730831) (lf 972878683709308936) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962059) (lf 999900284157935664) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 9060286504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906250925) (lf 1008923977160851542) (lf 15906250925) (lf 15906250925)) (node (lf 122609976631447) (lf 7231916387398939181068) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419314353) (lf 8191246189211708604484) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408787) (lf 1026943869403299936) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 8412679184486756958292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761885) (lf 828753600967917590) (lf 761885) (lf 761885)) (lf 210014640652350)) (node (node (lf 18143888236557) (lf 1053936877918584872) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704818693) (lf 130854232694894) (lf 5704818693) (lf 5704818693)) (node (lf 15369789603) (lf 1044943975939096608) (lf 15369789603) (lf 15369789603)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 1876101) (lf 1008911881861857334) (lf 1876101) (lf 1876101)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 8781541988576371720240) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302673) (lf 12886007880) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1117015865776078944) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 936857583540027404) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023635) (lf 972891882009591878) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 1053928081825529884) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 9150621005030519259220) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195735) (lf 7969876227838769135638) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 121506572230805) (lf 125351037042728) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 7231790284410349322248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 972878685722574886) (lf 1892455) (lf 1892455)) (lf 3244337))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 8486457137089800208438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 909834889216999492) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 131954281152523) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1053958868151468104) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885013) (lf 8781397857995132813332) (lf 16711885013) (lf 16711885013)) (node (lf 7986667575) (lf 127557846040664) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860617) (lf 1035933477881298972) (lf 14563860617) (lf 14563860617)) (node (lf 141300197744817) (lf 8855491115348650704982) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517664) (lf 882806692369694746) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244303)) (node (node (lf 4228112411) (lf 1035951066443415592) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 1044917586049024008) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 8781541983078813581350) (lf 131407143526567) (lf 131407143526567)) (lf 3457353))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538393350187) (lf 119859653066824) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 7969669056758351577100) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 15570960568) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1035951066443415624) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 7969885233938512265236) (lf 120410684874907) (lf 120410684874907)) (lf 136904835801273)) (node (node (lf 972878685320429704) (lf 9150539909450900865052) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13356277955) (lf 8855491120846208843872) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 7305703374689027883040) (lf 141302345375905) (lf 141302345375905)) (lf 3195163)) (node (node (lf 1318945) (lf 1116998272247857196) (lf 1318945) (lf 1318945)) (node (lf 1495254456089526340) (lf 7231889363602151653384) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1117024664621465828) (lf 882806693443436586) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8634058105779951190060) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 7305766411889671651336) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458690250) (lf 936853187909369904) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 702640716170477700) (lf 126450682626059) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1080981571198910550) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068439) (lf 8781442889593360089100) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445818464107210014896) (lf 7969903274725300846660) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537312389) (lf 1035953267681312868) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 9150548947436481200212) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 7010555464011580047382) (lf 15101305045) (lf 15101305045)) (lf 17249018097)) (node (node (lf 18143888187405) (lf 12885491752) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358554259650) (lf 6493884492663606050824) (lf 125358554259650) (lf 125358554259650)) (node (lf 15772442819) (lf 1071971071261786144) (lf 15772442819) (lf 15772442819)) (lf 3457321))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1116998272918945846) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 7969903241739952013320) (lf 6107619411) (lf 6107619411)) (node (lf 16175177963) (lf 127557308907568) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433739) (lf 116561118584916) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1117018064799334500) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 972891878117277708) (lf 66526963769429) (lf 66526963769429)) (node (lf 958565) (lf 8191327255104513048646) (lf 958565) (lf 958565))) (node (node (lf 14429708439) (lf 864791194482688028) (lf 14429708439) (lf 14429708439)) (node (lf 1432179319744348190) (lf 8265123247394833252438) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245099727) (lf 1044943975268007958) (lf 122610245099727) (lf 122610245099727)) (lf 3178761)) (node (node (lf 121506572181645) (lf 963886874261880872) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044291) (lf 8191020976244990836744) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 936853187238281254) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309885))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 162730942472200) (lf 8265105215404137693238) (lf 162730942472200) (lf 162730942472200)) (node (lf 102762974726248130400518164) (lf 6493920523659648335884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090831) (lf 127556503666756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9731940489) (lf 117656804573256) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 1008923970718318664) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 7305703368091958116372) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781975) (lf 130857454665838) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942549) (lf 954848888547246108) (lf 14563942549) (lf 14563942549)) (node (lf 141300197630113) (lf 8486511200076538052698) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 936856484967907354) (lf 123710025212113) (lf 123710025212113)) (lf 3178773)) (node (node (lf 6375858207) (lf 7822239236948668891180) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 7969687068957837836296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 999913477626380326) (lf 135805189808295) (lf 135805189808295)) (lf 3375437))) (node (node (node (lf 79174032212100) (lf 12886007819) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350157) (lf 128655746220104) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232641372183) (lf 828750301761896460) (lf 52232641372183) (lf 52232641372183)) (node (lf 202317723697200) (lf 1071975470918910040) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 1035953265466703944) (lf 105015777091735) (lf 105015777091735)) (node (lf 990912328639266970) (lf 972891878654148628) (lf 990912328639266970) (lf 990912328639266970)) (lf 1121531562716496056)) (node (node (lf 85232590831888008332066826) (lf 9150548916650155622428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 9150639028225121796196) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 882806692772347936) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391773)) (node (node (lf 10805829789) (lf 1008900880974020652) (lf 10805829789) (lf 10805829789)) (node (lf 12249124504285399777292) (lf 1044928581165465608) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 136355549880548) (lf 936857585553293354) (lf 136355549880548) (lf 136355549880548)) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 7453367386077380771848) (lf 132506252353743) (lf 132506252353743)) (node (lf 1071985919098699946) (lf 936856486444302384) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 105565330522123) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1035947773948379226) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 972878683977744396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818463007429755056) (lf 1071971073677705284) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14295408773) (lf 1053968763756265483) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 8855419056655101018196) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 17248952513)) (node (node (lf 33537050976269) (lf 123158187999272) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358554259588) (lf 936825697433911304) (lf 125358554259588) (lf 125358554259588)) (node (lf 1603345246266892386) (lf 828759099599880230) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1008906378532159542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916691) (lf 127557308579848) (lf 14295916691) (lf 14295916691)) (node (lf 16175177901) (lf 8781623053369664536624) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695879) (lf 119859653066763) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1080992566315188330) (lf 1450033) (lf 1450033)) (node (lf 123709622509781) (lf 1044953870201716748) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147495) (lf 972891882278027338) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 8264961085922410414108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372703) (lf 9150566962934502342742) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973726) (lf 999913476552638486) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293449)) (node (node (lf 990878240020267148) (lf 1035944469373550632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 6124994647185017716744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 7969876236634862157862) (lf 128108608643239) (lf 128108608643239)) (lf 3195205))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8412697182392592056374) (lf 11745468587) (lf 11745468587)) (node (lf 121510599237781) (lf 7305577262904345001996) (lf 121510599237781) (lf 121510599237781)) (node (lf 131407411994831) (lf 972886383511928902) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 123154631229512) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 1117010363385823304) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765561280206010400794) (lf 891813891221798932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2039929)) (node (node (lf 12416458889) (lf 1026906483658915868) (lf 12416458889) (lf 12416458889)) (node (lf 1153027620231053472) (lf 9150612001129799385178) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490641) (lf 7231871362397781671968) (lf 141302345490641) (lf 141302345490641)) (lf 3293461)) (node (node (lf 14966595743) (lf 954868685662224428) (lf 14966595743) (lf 14966595743)) (node (lf 129207314768067) (lf 1044923083607244808) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076843046387410583718) (lf 1044953871946547238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125))) (node (node (node (lf 352267) (lf 85770967253020) (lf 352267) (lf 352267)) (node (lf 11068532865973856059404) (lf 981901279884951636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311441748167) (lf 7231871351402665394188) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074449) (lf 936856487383826494) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1053968763756265544) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 8191327227616722354196) (lf 6241869909) (lf 6241869909)) (lf 761917)) (node (node (lf 120407060603027) (lf 8634085118581622439964) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 9150666053121420951658) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 127555698163744) (lf 6913040483) (lf 6913040483)) (lf 3522845)) (node (node (lf 15100813471) (lf 1080958476085690412) (lf 15100813471) (lf 15100813471)) (node (lf 6375989323) (lf 7305703361494888349704) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475754) (lf 8781623050071129653290) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p34689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c822505980fe3fc282bc7c10e6d41563b787c287cb02241f2505388de1512828c66f084d1d3605487d10e991e863d081f4a0770da481d4ef58d6a3bd27e8cfd101513eb614f8faca09f03a47e9504d8f861f4642c87d09fa7021c15580c68f8b016c826474f81523f4c096474b81521d2c3a7885710921cdc3e2904d80e2001c1d543e981120fa2825c067055a031a412c82510be4126436870ca08f10342a2504585da1e42821c2ed1fe1410605982e087cb10241f2503f8ada10923aac755015140f602d812ca07717ec1eb50398e9602a27d7cfaf047d40de093846a908b217c42286aaa06b1a4417050338e761eba7eec0d104a20a643c84fbd86260c2a3c8c05b1fba1ffc3c8823d002200147de4fdd80b61cfc3b48fdc9fa33f4412050318d220b727e1c0a91f8607d2817c26d05b140b63b287709f8f005c0548fc70e4d40ae158866c8f971eec3e550298e9a02a2813c2b10d2940963ac8104a047036c16c477384321dca810c0f30255407e27e84370a42136a7d1c0671f45096e03f825aa03b4024129879710a5402635a9008a0370c4c173501980b603440e381f102561e863b287848e931e843ff8748a02f036c14682d89fc7020c06d828d1fc54056108857aa0270ab412450118dc6403e380884d10be21723cbc83f0f2d40361ad815506bd402e18e82e68e671ccc3f54fa3855a3e8a804c6bd0dc5401e43687f390be1fca427c851109d1d4e3a980a8a00b040c17347e590be1f92801c11905cd4006105835e9fff1b1c29387109f4f03647d3486990d621a47c947598eb2216439c4ffd881e031a7fdc41b0a811e2606b87889ff3017c3a8878f0152193c121479b90ae1e6a7fbc55b09413fd610b85b104851e36424878c9fe71e1439dc8490e753fb602f82511fd93fc602e80a91fa604c25a6c5b108ee2d327f7c08907c93fb601d806e8e8b21643a24fab9f560b22781c7110e023c0c4344735901e1cd443487109fd73bc44074fe3809e02523cec8590f393f467e8878c9f9f017c7f147898106011404a472f808a011c0df47258f121e44392872f0e6e1f247e74fe98e9e02a27e7cfcf00e53f9e05483ad0e9e3f9642487c49fc7085c11f4fe186d211dc1d94fdf81e61cb27eec06f000604aa7edc0491e413f660448fd78812031a7eacfd301511cb639680a88ecb21243b24fd38eca3f46424874e8e5b1cb43a847b18e5e1ec27e7c00707593e9e04181b31f4d1d8642b87609f5301bc0548fa90e6d1dce15c806705ea09223b3c8310ee51cb6396876702553eee7dd87889f9b07340954fcb90ae1e223b7c8590edd1f0642b87c09f9302a43b78fc790b21d327e2c78103e53f0e7d487809f8302bc16c4fbf8ece20c43c74fbd825601bc3b08fbb90ae1cda7dcc1f1020a1e0c7dbc8590eb13ed639787909f6721b47d8c85f10493ebe3c880a90e5e1d4a395c72b0eb604127d6c21704793eae05487ad1f53215c3a54fa7809a02527d2c06705723e8e10c82489f430c543794f9f80ce0ae410c824a907b21c433987318e6220f27cec51f0aed3bce35e870f1de61b827cdc04b1e193bd635e8ef49f33130437a422184421aca399c73310a93e5e09c830c9f2b1afc3704f938d7a1c427c8c20103811b2e36583a908f13e3e36a83150de93e3636a871b06321bd27b2c7171ec93e2e79980349f13153c35c8431100e1f9c2294f878436013c1184f858d921c427c1c1191efd1ece43587b29f03040c7bfc32105cd3df62a687e510be20127bdc43909863de628d8f778236119a7bac31d1ee704841734f718da613247b7c71b1edb0c7c37a4847908e1aaa3f3c8510fcd3dae02982309ed31f8c3f8c86b0fe13d9e3f8886b10953d962f486f09ec7039416c4f61841615ea3f6c86b0fd93d7e16b82cf018d19e633c87089ebb0acc1354f5b8e1a19c4434886b106d3d66370842d8a9a213c42888068847108c059842c9eaf1ae4255843108a13d5600e803107313d4e10d832c9ea30ca41968f4f810e086c15a826a9e9b125424681009e330ddc78c4f4b8e321be27a4c7190e3a17da7a3c0af016615027a2c069077a1b5c1dd4f438f8e3d0641887669e7f0ef479ec5bd0b8e1aca79dc0b9017e00d279cc62b1e6f1adc2d08f358e02204c42888609e670874359449d8dae1274034841107793cc6034841107753cbe34a869f05623cb620d80c69e571c6c37c4f298da21bda1bac37306ea1aca793c0ad0176084a792c40d08553c8e060821281c317dc2f886d10d6501de03180e100ed3c8603180769e3f03941a982e09e3b043411180349e370ac43354f19811210441f044a389461abc24e4f178ade15a43844f158abe3c4e2ab87089e2302bc2a04f0b81120dc47854f0f881614fe034836f077914ee29f80c30a753c3603180e300ed3c2e20483e09e13102c1dd4f0788861114782c22f044e00d2781c86b10b53c0635a86e30b3e3bfe426881190be204277ec2791df71c043d4883f10c53be635781e103c60c2a77bc50107aa137a77ac6e30e1e3bce4258ef190d621a2777c71906363bb626886f49dd703fc0c446e58d6a1b0c3724ee9865e27b2773c43d087e00d2772c4fd0a4210dc26c4ee38c5a141c1f74ee19dc212c42598a709dc329b425d8a8e9dbf3b7c51d84bb14ad3b7e25884b3147d3b7654c8aaf095e29ea370c6b50dc1) (ReplayFast.packedGroup 6 0x1a8c37051658c5a0fd28b1c81b1085458621d84f0a27313fc89c515f841207ec063515d8e1244fe310913ea2b701f404084fb0a22145c485913911e945661328618a2af13ec384500fa01e1b828aac32f113a454e1328326a2a3086c135514f923e452c48c514d810201ec1fa514b810201fc89e5149909e209a8a3d01f22861fd28a2c1ef06b9450e42786e0a283103421080c6a27f020403f863d0c6e246448f913d8b02180a89dc7210e1144e621984dea26f1f743bd513580be1f247f28fb522673fa4006823ea2630204200880aa25f0dbc1dd50bb83e242ec047512d8196034c648512b875a415c039512983be039c82e512780ba11dc42b8f4302611d0e01f805d019a449442487610e8544960cb808e866f0a6c19b51238b22185a890c29b0ea6447e3dc8336a23b14640e0511b807a0f1c1d69119a0ae01c288bce211c520f2c70e4e21878e0f247105115855e0d1c81a511385621a142078666a22314dc22084f0a21f13ac7755061816602c483085798b2219a22b9c5790e0a15ca886c08f217607ca885cf2b1e96084a025c04b1e4144260e982ed0255441e22085110a5e13c2882c36f092a42a2858c6392161440e16e80c5084d44062b58708a1ff07ac2a150858b32421287ecec108063a9a87dc5cd0ba61aca87cc4d50a8943de04181bea1eb146c38450f386f60de435950f1836a025a81cc04d207143be1ba839886af0d5c38450ed88160ef2875c34f0e1120be41787f509b143a61aa8708a1cf0abc072834d05b1439629081f2a18f036c86350e385ba1c7c1ae503581d240d2870c18f03e1437e03281e7018d3fe614f8ff8a1bb1a3c38450db8d1e1bb42fb50d9809a02627e2c7611f89435e2c585aca1ab0ac416c506580ca4192869c691084d1a4e349868b0e1143460628424a19f039421284270d163c5a866cf170849431e02790c68ee3006404b472b809a025a0bac1750e561dc2865c33d018d432615781eb20bd431e14680989e5b07ac79650c58cd619a4861c5910c3943061b283aaa17f195c06350bd81ea04fa85dc7450f0542e61ba839ca16f142c38050b588364182796c2bd1e5942ce20b8495078142c62c5861ca15f3edc08350ad8c6e1872855cff303e542a620b83baa14f168c359508da11a0412852c0f10209428e01c806ea14304b47df8242a13b426c84e509f8816109284ec0d9084d426e34686870e1142661488708a12f03740db8096a12b0dbc1cc509380660e6a848cf330461423e096908d8ec21d5a845c477026141a64058fc4a0c30af4335503d825a40b40bb4ff9842e3fe281dc4190a7d40e60d980d9012d3fe63cd825c9feb3cd42ce4fe181b202627eec5ab07393f4639d80749f5f037404c4f3f809e0a4404c4f1d857a0d12774c18b012d3b76073842490d7017c7d7486780be3f42432c2a71ff1218e0348f3e8e4b0184392449d893a127a430c11d1e39217e14d82ca90b7020481d485980c23fd242bc3ff1fc121467708edc9093071c834484780d2418241fc1c7207920d60e38fdc80e7016c039406f80b601ba038c05b00e101d602d807482eb01f40ba423d80be08f20bbc07d02ed05e603e8178875f01841d743ad80c20eb2047c07b011d0eae03083aa876701841d943b180c20ec2121c05f048508fe02f823e8483017c120413180ba04c2096c05d025904be02e812e8257017409544578d72115a22ac6b908a9114e35c845284bb01fc12e43d781020f5a371c6b50dc51b9e35a86e688a31ae422848339dd2254a2d0c6b70b41167635b859c8b3f1adc2cf482f90a2211a40fc851103d1ed642887b490272144409482990be216a3ecc85f0fb11e9e42f87a68eef217c3bb40179092005a3adc8490eb5202e42b90388f7b215c41747ab8f7a1eaa3ccc7bd0f311dfe3de877e9013202c40447f990161fe23f5c80b0fd51f7e40587de8efb202c3be4823907e20a2410c83f10411f7641f87dc8f9f20fc3e74815907e2052355c86b0d55206e4358822900321ac40d47bb8f7620d23ffc7bb10010cc63ff833090631ffc41947fd90621ff23f7c8310fdd1e1e41887868e4f216439347bf90b21efa380c8670e012176432870090b72174380484390b61c023dbc8630e011ca643087008d57210c35543318f6e0cc200bc729002d1c9e3938016a113073c15083369f5b017c7d64fcd81e601747e6501380ce404a7ccc6d31f313d760438f5c9e1301a478443e181120f8204ec0830139026604180988493019c12443e381120f8a1f3c08907cd0936033824c8497019c125424f80ce093a135c08704d50ef603483bc827f019409f40978106025a04ac0830129026e041809a9dd702147754189810a06221dfc069077d0f0603483c0877701a41dd4f658da23d92798c3771e6101de0248076a10f038c7ed50858b2e00d2841c03b1fdb034c8128fec8f5320fc3d4508181a63fb283fc6d30de141f614d80d5058d41ee058866aa043073c02f82ed204141e62d5839aa0ef15b421543c380d20f0a83ac5410a8641ce22084f6a0e318ec149506f81ce109a3dcc7ff0f7141b6382835aa0d7050c17347d58f761f523b6c8570ed941a6077812aa0cf02140f2905e8407020c1018096a0cb076c0635063843208c23a8c2b70cd902a63a880a8a0c303a420580c6a0bf03a482ec40d018d1d76418875ca0b7)) (q (ReplayFast.packedGroup 6 0x4634040807b0e12188431d891f07120fca13ec8e5231a0fc43bc892504fa246435b86330f4a23d4285838b2382457483747a588ca46c43fb87a90fc109f6472918d0ef2249403d807f23861bc42f58921112e18bc162827d0f4a206c8d151c391ca46341f886af0c6a1c24232917f11ea208c8cbc6b90a161eda8c6c517239223d28c1c813104d37d68e48779124a18843178df4a0df3d5c37a86d312013afe35c8505096a3a5e8ae84568fc318cc03d807f04fd0fc61cf83f1232e1f8265ac63d0d3d0fce8a5918d07e51f861cf83f11d2e118c1c1808100f60fdc3eb87e110361dfc65a83931232452c48f8ebf113a18ec8eb4ebf820601f403d8ebe996b0e0c1cf83f108c601541cd8cb523ad3afe75f832f23053afe0d291829d2f118c3bc89250c4218b46fac921196f1c5c38443f1873e01541c1810311ca020403d88f50732142c1b883f100fa02043ed87d70fce1fc47ab84572272240425a890b220e244a65ac08100f618848bf918d07ed0e7e47291c311ea41bc4898505196a32dc8d48397872e00841cf4cb7996a23948e188f520de244c25a91c90ef2249403d8df523a21c2438b8423196d37d647291c311ea41bc48984b523921de449280810e121c5c2118ebe996b23948e188f5070e23948e188f520de244c65a84b523921de4492807b00fe32ac6fa828b0e121c5c2118e98996b23948e188f520de244c25a850523921de4492808100fe22748ec8919071618cc65a8e971bea476c8ea51df8f6e47763988676a3b7020403d860d123e0fc48c6914aa3b323948e188f520de244c28291c92352475e3bc892523ab1c248e9c71b119132d602b88e5238623d48378913096a020403d839906e232d47d78ebea3a301448e7c371073141be47291c311ea47243bc89250e3241bc384515d8fd62172837c8e5238623d48e4808100fa457489c890b0a161de4492871900f618841c383f70fb61f5c3f3881b1eae44fc480852f220e15c42ba840920dd47368da87b6a38f1c64384515d8ef2249438c91c311ea472435c91c71216142c3fb88230ff21de44928719010201fc8ae892123221c2448f86210c7621748da889ca2bb1de4492871922b9471e3fb88232392471c1c591cba34624628e3c4ff0fea1f9c3bc91c71249472627d87050ef22494040807b070e0fc43ed87e7238f3d5c48088c9238b1b4c7b651c38ef2249403e808100f646f448591c30e0e13ec28b891323021fdc3ee83f507e2189c318862d0706247c48c89210b1617ac2d651c3a37a242c2338439236224043f9852b100a47148e1891309fa15328e1c6af0ef2470c49251c18ef2470449251c58d5e1de449284af1226470e38c86f523830c8c46451bf8a4613f42a751bd8a2610ec23347798ef246e64269008a2b718948a54779a2b624643188fb10ef244fc8dc87090e3e23228ddc181065946e63ec91b88ef31f648ad8919124218ac3bc91b989f645328dbc7e51022167435284508ef3456c48c89210c561f643bc808100f646dc47a850b071a0fda8dbc7f30fb2020403d91b108d60e0c1f951b180fa0204217843b0872242c48084e18a5613828c8c6232321468e8bf8708a32710ec235515ba01221347d8915b22ff020403f86210c7a18e48c98920a2b7402442687f322fe244c8ad91a2a2ff402442687f30fb21de48bf88f523620e1c47251b5865e2324444818105ce06ec1a48328a36706040df51b18ef2402442687d90fe645fc47a8505010201ec1fb8635045622728bfc07d010201ec283917f2302242c289846b07060fc28d7c7d9100946b609c86db094946ae36d830aa353020403f86210c7a18e4490891f229a46348c84469887211a28d3c6b10b5a015c1b98398a33310e423347798ef246648d0c50b11e946663bc9197824e459e28788888ef3040c03e807b22ce1bf43bc81a52341462e36d813906151de68d28778a2cf462c48591671226040c8cb9199233e227446487210e12145c8ad88f50fea10cc3f38455071a466e1158918a333462c48581030d6a01f4040807b108621743f8877d227206948cc51978d6a465c490919b113a467c39491a5909e40228cfc32f2341466e040807f0c76467a8cbd18b12161ad403e8081227e18fc4158823113a1fe43db832f227246628c5c6b5010201ec8c591a5232e248431e913f0c7e24644158823113a1f7c8cd87b6a34b459c489851123471c2439088c8a3430464444519d84ca0cb28cbd18b0d7a1ad4808918b010201fc8cb87df233a467e48f864923223ec441c8670a33b020403d86390c76246444e919b87ee0cbc1c691999112049c47a51978d7a21543715195a2fa114a8c9c91f23231924300518b8c42459c48985110c5a248438e8708a2f7162c30b517383020ca28b7c72104160d728b3c12111ea12dc08191670206048447a84b7231645ec485808100f6153428f9173109a1ddc3ec916f0dfa0fd28b7c07d00f645ba8b9c12122e623d28c7c3f50c06463640d87d6a31745ec485842f0882114c48091898fca461e2939185900a15328c1c11b1111460629184dca2ff01f4040842f0876137c485517d8fd62154370517b80fa020489c843322f31fd48bbc7e708a545d61998328a2df06948b75173896e1b9a8b8c84d0dc145be444916d8a2a45ae0c084f2a2d31c7c3845167900a201c3f2884f08a6) (ReplayFast.packedGroup 6 0x148c94086a50d46209641285fca503148c31182e324ed49fe3158505096a0e2c8db482d8a0a20b293dc32f24f5436638381bd21b206ea93ec7df102d473e2d68057239d49ee31a808d24f31edc3ee83f8a4eb18ac93a527789fa148c26c52758c92476c2c0880f103617f2939c6470b0617f2938c4cd237949be028809ca187022404390c2a4db0d6c15f8672a4d7396460a83c71cc949a65f08da7078e36a2933c64d0b6920ee409883aa4cb08e46d952638da2498638d86f2a4bf1ad425d8509201d492605c80b70112021c35686d1249149760818452a4b70224042851509e931b6636925987d634b292bc6d10de5495633f842aa4a7131490f525184220d82927c21106b949363f58450a49718f438452498c3a187c31b866aa48f191438752458caa1a5a921c8292483213437352278106021c1699226a47f1c1c149523d8106021428d8127037d48ce0418085246548ee08181bea473145c25f9198a46f02e405a8089010a41cc2a184f4a0231ad480852358b02167a919c519041606f2918c3d509b148be2198452a45b022404285132459180e1ea8602a45b10ec27b522b8b761aca914c7b70e6219c2913c63f0525489614980b701560b82862d0c50c35488e03b8360a443148c26d50738112021483947338e66114a90fc6d30de931d60cb818d18e9487605b80ab05b9486e39887b6a2ef45dc394515da2ba114290cc6b5201d485e0468c9ca42b0acc10f824aa4270394908821920261b6415682d9069a0b9c0a0830aa4230ab4906520f80a202624dec9bd071226a2290cee5096214843f988050a9d483610c824aa09b0ff41b483b3209a0f5a905c55d0a8548260748428a40f03941a982d8a40b10041b485b10765480e2d883b0a40303cc3a751ff81020ffc4054285809a036c1428098a3fb17e413551fb8d8a1c3a8fcc0e523ef077406351f58d220d4c16d51f388320f028f8c6370c2d47be34891ed8816109a8f5c62b11e921a6434884aa3d3160478051e78b42479677f86e2a3c7110c249837b0d65470e03291c2a3c311048b54f778a3212fc21c8f76a3b716042ce51d980ae42e28ebd1a3018e021419648e1871a0e1c47051d58ce6474e39888528fcf1f9c41351cda2320eaa8e5d00709b547261f0861ea38701a425151c181ce03646314ccf85320a746674749842e023c3a4825aa36b0abc16c51b1855e0d128d4c5610849468e04382b5018d468615c82488eb30f2c227875900e1467e07780f3189d1d663ac81068e9f01743a7519b84e2463610b825aa30b015c01a517f8b26459e36c86b2a2ab02cc0588668a29f078407d813ea28b105c1e0439f88220e7a7eac1c71faa04ba89bc50f065e02341fc9137034944fe2ff906f86663e2612c832685c71fe443987f7104619242fe86a10e190b6e17180b105b5249619c83269227244c1b049218c9619ca464c6ff1192149c3f1891f9de21c3248cc4d11e95240637f8527105a24041999144922743242bd483d907a1c3a480c6ff09523e2247ac57f0b3d232621884a908a522ae2da889d9002203a416c43110592226408859e90f72024439482d89523ffc22987e710dd1fee190835c8eff1c6c384477d8a2e1c223bcc51708c909f636a85eb03431c5c379407980f601f43bc89250ff6222443d827d105a208c3bf88710efa0cbc464889d0e360c7c1738103034207bc1ae836106660ce414782d3115601e449086c9123e2036324870e8efb09f43be882a84fb09f43fd88890dfa0cbc837889d22fe18ec8a7427d84fa1df63be890084fb21ec48c913f11ea1ae413e906f10b909f6439880d04f9240643d87fb11121de4492807d00f63e040d2480d8ef2249448986fd10f61fec4448779124a01f403d880d034623240f7871b063e13241ae890106663ffa406c4a710f61de4492877f101a1324480914b8a4e153289fc779124a133c13e47778eee2012837c7fb11120cbc03c889d123e452c8cd487b8ff6459a03cc7fb11121de4492887b00f20cbc464889d063e455413282e7067a0cb4029822301ee00d40c4859707be187248cc7fb111218848bf89190d6e452c287891f10ba18ec197889c921714648e347fb84fa1fec4858779124a41bc489c4d1122541be253807d010213f42918ebfa30237d63f991848ff704643fd48e5856a0d1244bc43b08c91fee3bc89250ff6225c489850511ea133c8de48978ff61de449284cb23411fee28a8779124a1fec49087170e12188431f863d227e227448c8823236a1adc3db47fb8a2a475c3fd88968997132c8de48978c4245323fdc621010201fc3eb87dd103646448bf891f123218ec35b91cd11391e9631b870887e7106c33543f18da61aca13ec779124a474c13e439f86ee0ef213ec39f0206239403e808100f609f448983f109f6472447a851b0a26222448591810fee1fec3ee877f07ea1bf40d243f187e21de449283f3113a1e9447a84650d5e1bc438486410c7e17c23d2c27d12260fcc44e83f111ca12d438486410c7e108c48c83891d310fce1f9827d12260fc444b88f50f4a246438485072351225e1f9827d12260e7c08188e50d7237d42828ebf0f6e0e2c41191ca87e7467c1cf427d91ca1de4492887b00f246341f9889d04fa0cbc44488c904160c7c2bd857506c243241ae43f391ca46341f989190fc3190438443f391ca))) (q (q (ReplayFast.packedGroup 6 0x4bdc73784610856134c964839c97772eec2308fdc97770f1c05f80ad00d22eec2158c2382ba4bca5ddc06900ce224c0ae92f31b4e1a449754bb7976e2eea48fc6e1123e212a5ddc5e10af2245405f80ad00ce018c47784b917762fa496e8c23071630ec622890f085649542f28e3b12212eee2f08579122a23bc25c8ccb004e00641cc83c7017e02b40338ea31d3236fc215869117763882665c5e10af224541b580bf015a01a40338063176e23bc25c8ccb185e37247578eb908561a445dd8e2899970574974430f8db60c3a5dbc12106d51aae1768e8286db01a40338dc686d701a41b58ced00c601a41b58cf100ca0db42f0836b0d56018c0348bb100ce332c05f80ad08561a445dd8cd68d5701a4679436b817e02b41b583c90d56340467d8d030ab61092355c36b0d56231c5db8cf8977709444494bb7878e0f246728cf7017e02ec9708fdc8d570dac1e383c9176e1aac6728cf7099a3f725dbccff19d22ea60138019115b13341cc46ab80c601941b6c55b0ac205a21b5c063177217840318bb7115a0db45d6836b17650db60328063199e131c0b4436b88de018c0338ba900d2019492a8bab17762e9c2d8816312221b5c2f186b109410bbe2d882a71fd23f941d9801306da0dac7f882ef05d61b84355884a999f15845d948ad80c62edc0328ba5175a17844568ba702c62ed423a8bb30ac223ea456c063176e01940f78169115a156c5d948ad80c649845db45e1817e02b403185470bc222b42128bb2975701940318ba5038e02fc056842b00ce2ea40348bb100b21a4492a8bab1776333c06a84050b6223fc1d9800f00261d3a47fc7c71fca3d047f4800b025922b645685470bc201a4031930f1812057461748ad8a8e15e42f080bf017601a4033806500c6129c25d84b5095e4c0447b89051246128c47f85410db646f4456930f17ca08e444c53138b0218942cf53118d621ab4250445f88be426a987c5e1118e15e405f80bd00ce018c5f3930f187630fc25d84b526020f1447b89231842118c2d88c410cd619e633e8678a61f018c986c15d18194c2e05e80ad0d1217dc32082dca61302fc0569307a13610aa982c7d10f154c0e2bf859ca5df0a9482245e18bc20b949775301897612d4257890511ee1b5c47f45e1817e02b4980842519f517762f086ad0bb94c0605f80ad00d24c042128ceca603009c00c83c7118e41e467252ff91321b9c283842ca5fb31440e38c4ca5f700e47d452ef817e02b4977842519c14bbe9778157017e02b497d84251cd54bee03480bf015a0f242128e5ca5f339d497ac3c91cc54bbe032806302de4bbc2bc84d308c24bd297bce57078e398a97ac069118e4bce72e92f1878e3942977c4c325d20f1c46392ed9ca23f7473752eb84a238127eec02700323f72974c069118e3972638cc711a8e064463c4c71832e0634638447d88fa1aca964c5e50dae4b22973c6bd0e194b9617682a51fa94b8e2768540a5c3130c2a152df804e006431e839a88b3116426950378a3640da900c1cd24014b76013801907314b6e2898708a5b318dc1f152d78e9e130c43c52d3854e0a6460a868117f544ae00a800522554b4631985a0a59f0b4c1b05261817e02ec2a14903838e202a452c9030bd2229218cc6d5063249828b5c43108a1446e1b2911a9c7701a40318c470b6230ba48bd033059123fe034806508721282479ced9206a38ea2bcc3210af2018c4798c110af223cc0328069094639cc7308d25079211d446b48a591fe229411c889091e702fc05d806900ca150c2a086d308821282463c0bf115302b421246cb84a2383a2bcc4c90af21bbc05f80bb00ce150c6d885790d9602ec05f85430dde01a473692551cc216c473d46cb8af21bbc05f80bb099e13242a180bf015a009c00c8e6d085617a42f588e311e6245c1ce838b1ca915e619084c9099e129c9678579118e1b2c45448c78af202ec05f84c90a86133c25392d122d6231c45786cd07524b4a2bcc0bf017a01a403386d10de6177c2f087170af145ae05d80bf0992150c96884cf094e4984368916b0e360d7496ac1571efd4b4e05d80bf0a86019c47d88ff11d614142a688031de21c342d88de0a2d702ec05f854306664b4c96a83a922d623ea96ad16b12214b4e8b588dca5a301a4730516b8d761abc38888731012153427d850509fa1424476916b11054b3e03380650daa0c32966c515030206ea965c51b0731229e14182d8914708ac16c46cb9142229c45286cb11454b260348067258f16242ef52c580d2018c60482511c0d1b2e28284310d9615343f68802a4ab02fc0569254a58702fc01384e707c14b0600f8248866f072419b52bf853221aa392c725047d4af61b283c507554aee153823ea57310641de52b78b9648326b9cd7304a2358a95ac0b3016219b2959c37107c14ac614e80cf1fd14abe1108248a55b135c0bc52ab864a2f52954c1cd01e604c21a4c349064d4a9e22192a586fe1aca951c0ad01560dc402a8034a54313b478c469d853e090a34cc6990e061a7281ec1cd01e6063481e529f81ae3c8294ec4150c1e0dfc1f1529b90461fda94cc06500c608440b4529780ce092c01580c6a52b2134949c8110b394a4631a83eea51f10e4946c6db0d654a163189284a51710f41cd52898716476a943c5190aed4a161c4859ca50707748d152818c46) (ReplayFast.packedGroup 6 0x16242d64cc1885e1aca346c36b02aa338c1e38ce70d1a0574664468d80ca330423b868c9993332467383c719c60dac05f80ad00d2019c03292f31a3a369c2138cf90d223812664cce7078e338c0aa836b017e02b4034846f0d1a0574263842525e51a3620180bf015a019c032805919ca330466488c7084e1a340ea85650d2233c466a8c5d00f63642675c5652135339e1e38ce302aa01a497b815d19d5338e0aa80bf015a009c00c839908c22ed467d84cd0849337e9858cd7a1d2437466b4ccf82c607025dac027003241e25d7c3470d02335a487c15d02a91e4646385651d6e4402231c02700320d5622e839882ab02fc0568027003205541aa879108c6243c1cc85170849243e034806311e723cc60483cb1c9923ce1e483c5180d118e3c8815500d2018c6718c0f1cbe118c1e38e528f230dac28f91c302aa243c28b802700320e6447982e50f21244636086e091e70c8447988eb09722412487c8c706a91e460348063176a33bc1e38ce682ab05541aac36d05ca33da0aac0bf015a0194487815507920d544888d4486ab0dac1aa890f02aa0f243c8851f2386333c67c8e3c8f2302fc05680671222377a0aac0bf015a01a40338155122237320aac0bf015a01a40328155122234da0aac355121e02fc056806902aa445c75b87091c5a1a3421341558532243c12880d306d6075466f88c70a3e470c3c8904505d22ebc0348cef1d0a055405e80bb0e420d126c8c0d304a20a64405874f0e6e000c0374cdf921e01a41aa836b0a3e470c033806519be397c6918daf1c1a33e623b82511121337e034836b0a3e470c03380650792347c6d492c5175f11cc448490f80d201940318baf1812303c1e28c13180e3adc4879308975f231c1b58baf0a3e34d438e815582aa15d25d7c36b0a3e470c034806500c62ec45d28bb508ee0f145dc8baf1d6e337c45c48a5817e02b421588fb0cde12ec482831b1149337e05f80ad22764c1a1aac0bf017a02b4034806306aa33dc66f8bb1176a0f145dc8baf0d2240d475b913b0855337e1aa8cf7017a337c1e383c91a02339c46390351d6e44ea66fccf7017a01a4032806319be33cc0b48353206933de0348bb319da0f2467b4bb380c62eca1aac0bf015a01a4032806306aa0db46c88c09181e0f143498c0719f210aa6c8c36d017e02b4034806500c64be4348842b1b22397c1e58cf91c9936461b6806500c60f1c1e48e5319f33adc487cf1702dd0db60348cf91cba0f24735435586d601a41b68355121e335c3478eb31893018c2af8c3e921f0dac1b68355017a02b434982e090f33a441e58eb888bf0f1c1e48ea286db147c034870902aa15d4463836d19ae4b7c3448eb308be157e1e48ece88bf388c43c436d918e018c1a3845f0abe21e4191930b06d921e60318c3a8abf100c28f91c300ce019402c83c91b22375469e8e8901a211dc43c92e488bf231c0348eb306464c2a1b6c3c9187d0dae1b5845f121e31242af83c7079238a41b64e3b817e02b48698ea29c53118c75085571d310db6624855f06d6117c487836c9bbb085c435436d86da37741e483c7017e02b43848eb712223a8a6eec3c91c5239aa2afc36b08be243c624836d00d2157c6ee83cb1d1a38ec72e4ddd80d23aba2afc90f00d2157c6ee8eb8a45f0a7c7e7455f98920f2c22f836b121e157c2ab836d00d23774748905b8e123ade05f80ad25be109a6eecc4908be0dac487855f0aae333a69ac0bf015a109a479c4b3095623da2afc0bf015a01a475b83cb1d1e3aec758846312210db605e80690e421c741b688f31a6a157c71590351d7534d60348cd71c4d23ce38e8721017a0f24479855f19ae38d2479c8f31d990db638e80bf015a019c1b683c91a6a37742138ecc9bbb1c8405e80bb00ca158c2af8d911a7a20d417482ed068a3a2269acddd0abe37521b6c06900ce34d46e5855f06d934d614c82511a6a034c82d87191d02226269ac06900ca34d42af8d3298930dac62482e519f13a0643490089c77118c714c1550af533e60318c0c9893117c1b5890f189233e405680bf084e38a405680bf084e4b7c78a4e2999fe388e03480631a0730cc1e28c2699ff155c84d4cf9815a02fc213855700c6426c6224cf180323ebc674c63f0e1131260348063188630c41e28c251892118e013801908c60e62624c063189230f4667c0bf015a2442487c45f06d6018c4878ccf0ab605746084cd7817a02b41704ccf921e018c986836a91e330d41f58b9e91c323841c488f0976f13fc917490f88be0dac5db890e999702fc0568c238d0e109a5dbc3c7070601a4611855b176d308e0348c22921f117c1b5890f0ab6057426692ec976f0574730490f921e15942668bb697773a0488a8e22976f02fc05692dd1d4a244684d8426921f057473645e19ca2156c72a445f86d617842bc891519962edc253845f12220ea435f88fb0dc221343f2890f078e129c26188ef08ae143408c8886921f2edc1b5815d0bc215e448a845f12222edc25386bf0dc2212c7788ccb00ce018c5f085b10e19117e5db8ccb0bc20dac05f80ad00c6009c00c8bbb199e117c0ae8461073a17942158c0c88bf17841b58ccb176e333c5dd80bf015a018c66b8c07181a10ac2f2890f0716117c4774cd786d605745db4ccf9776018c0ae8c12977715e405f80ad00d2009c00c8bbb02ba)) (q (ReplayFast.packedGroup 6 0x1cdc3de8fcb017e02f4056806900c6009421592550cde1a449358e05080a16c414e825105923f3c329826d23fa37ba00bc1a900d2005c0da8cd51cb906d60aa80650352018c081816c8353005c0d48069004e00641c281b50a4a41e471645258a4a06d400b81550e8e06a23a4c7391f6e02b40138019012e0e640c587488e8f1d1c0698103017e02b4034806700b22ed475988831b9a3aac14c90810e6e46a43b88eba9107009c00c8f0b237a0e623cfd0810e723edc084477183aa47fa084cfdd089a04223a3c06900ca2ed469b46ab817e02b400c90f1213914960b18016836b005c0d48069036a058c43c41b5802e06a4034852502c606d2292c0bf015a308c05f80ad21990e1603480bf070a433c759438586a602f481a816300d2009c00c9079036b3abc1e58e8c802f06a40aa80690a4a35e40da8d6f002e0a341c2468d910610921c2c0ad0032026200bc069007631e40658017070a1d1c047826d017a02b45ed438580d2019468380ef00ce35843b291091b02363c88a8d88802f01a463c80651a0e03bc0338d61007631c400b8d8103a60a941769109223e1da200bc0bd015a01a41a383251ace40bc03380691ac2085c14f807b00b2009c00c825b0f3e005c1c28d8f20f2360a0dac15500d201942928d0701de019c6b081a921020a6439b879b0ec244246c0868d036a31e463883252336359a0dac155035214940da868d80d2019468380ef00ce420c6b0452580d201943b88bd30d5614940e38d328a4b06a40aa80d1007601a403380651b8e34cc71380ef2102094414c873719de1d842a3883f0d1a3abc43a85248e93113408346ab97a61dc40d4815500d2019c0328e5d1b8e34cc0778749068e1aac80c474980d202f405682e11d66019c0348dc70d023ad4153874897cb1bbc66f474980d2019c6e380d1007602f4056874917b70c7416c474984da0a341418caf0e9237da292c1c701de034401d80590e6e1ce439e876110163edc3c3883f020e07cc237844d0a8e14942bc84d297a71dc40d4815501a202b403480650032062c0cb818d1a6632bc6ad81c7012a09b47f1806500d234cc0338dc71c4e2f4c8408251208a1cdc741879b064a46346fb4bd380d20a64152829f1c2a0c946f44bb182aa040c0b3c06500c6059a3b8c0bf015a1dc42124ba5854e0a7c6fc477182aa1dc4031810300ca05a4441c56519e11dc60aa810300ca018c88e877102d2129c26684c709a2220c442888b0d821b8442987cf070e0f32487c0bd015a43a416c47718176062c011806902aa06a40da8c71031214440cb81030ee23adc65383cb196232cc2ad8e3c8ee3019403187090ad605a20dac18b015a1dc20d4c06900c605540328c09178a03bc5d281a9185e06d45ed81c7025a1d943c2890f185a15945e980cd17612f4e2b2854700c601a40328bc5038e07cc0cb8bb199e22e6a3adc0ad00320a1c04a444f80fe085c39341b580d2018c0d48163185d06a60318069004e00640d4844d089e0e6460e41a980c601a403284a7020602ec0118bb30eb62e6c0da8bd3031206a40b441b580c601a40818bb30eb62e6c0568019012e018c0348065178a03bc0e6812d0ec63edc3b7875b1736129c08180bf0316041c0bb8043183a4acc61584d7186205a40568f3f017e02ec0da87090ac615023adc06300d201945e280ef0eb62f4c0e6908f17611d6e01f806300d201945e280ef00ce2f9405e80bb004606240c581070eae1d6c3b08747221204b460b809f038e0c940478bdb17e209b4138920717fd2ece253806900ca46f447584a30a3e14bc2bc88ef097623da5d2c06300d22e946164bb1807e06440834bad804e006428b8398974b2e94034806318652e9669a8155121e040c6758ba51757018c5d3c06502d12e96031806900ca2f142b0856d186211cc617490f817e02b4212806300d230b2346c47306d712bc259857912290556034806306d605543468ce5121e2eb45d2815d17612e965d280631c512e96032806302c605745d28ba708ee2eaa5d6c0bf19ca02b4487842b0d1a338c1b5806900ce0194031805900322eb46048be11782301c2018c1303aa11dc1b292550d2249ac5fd85b107661f2c7448b99212e426a487c68d00c63034346890f17653a160318bdc99f7018c61f4ce58d1a05541b58ce519f6018c742856d17be15ac85587090a3e38f2964c6891e3d3a2603d8299019e1d5267dcce50d1a05540318bd90ada3032672cce50d1a338c0aa836b00d2018c0e58e891812301c2018c1306ca30342b28cfb259233c45cc52c9817e02b4031805900f603343aa92d3084d33ee0318069181201945e08477080602fc05e87cb076616bc2d88cfb182933c62b580bf015a33c42134e8986d6147c0f781550d1a42ac7448063121e38f45dc52c580d2019c36b85de91c302fc05684270c7a2382855c5651d093a46032806317913a2634681550e1215ac742c15d176538f63818707199615da714c15d1771388e8e9867099f719fc33548a980ca018c5e488a9179d3396346815500ce018c5f38beb115315942b58ccb0e111a360aa8ce50d1a22a467bc56b0aca1c22454c0bf11521a36346815500d239740ae8cec99e70bb441a4cefa15601ba673c6d7094933963468ce5121e01a46768ccb19e5339667180bf015a01a49798c2325ed33562b688c69993) (q (ReplayFast.packedGroup 6 0x11f42a143558f0a1e043b2880b046b0e9409641a982120b24012816302aa018c11a8e85038e0d540d4826d051a2e7c01f8197070b033485d435580c60424164823506aa30821b6c34706890d5600b80630212055401282c9046a33ec3408c41080a08ec2d886ef057e03bc1b28cdf06da17941aa8477036a3d0c1d9435582120b242538063187a15541aa92ff11250d560848355071224721b6c017021200941648235047633ec37782bf0b6222544918355a012214c3cb82568477019c0318be6846b02fc05682350d2634d20d4c0bd015a0b72084c1a90212005c1e382c9004a058c033823b0f22357a11dc1a90212005c1e382c9004a058c05f80bd015a08ec3c88d870dde1a4481a930b08561594874423b82120b243c881a9002e0f1c0aa82c9004a058c0778d871ada1bbc84082510e6e1d842a88898846b159421241a98212005c1e381550592009402c81a90ade231c06880270032151c2ad84cd0732071c07787a1036a44245dd8ea48353071c0688109002e0f1c0aa82c901de019c463855b099a08d411d81b50352370211dc54701a202b400c87650f0a3ba40f942358592156c2a381c702aa03bc00b806725ba31fc6e081971f8a06d2084c017078e055401d82c9004a058c07780bf0176019c1b6823b06aa034411a83a31bb236f437785e100de337c6d183850212130c3ab8761036a150c6eb45e1878e019c6de803b01de1d221d1c0590ade02b41d18f3f1c6e0a34487456f838e0344077908104a20a6439b873b0ec23f2c41f83a9074a44ca1d1c1c701a20f1c07780590dde2ed466f8e1f2102094414c87370e7621d47f48761074a20fa11ac3c7007603bc03382351952320c65d81090dde1d7439e8cdf2102324211ac3c700ce08d46ec8bb51b7908d60cb807b01a200ec07780590ade01bc84681c701a200ec0778849107e08dc11a83a3074a3f1a2b7c197007603bc8124355878e36145da8d948477055400b802505920db41e38163004e006411d83551b0908ee164846304750bbe3f2845084770b240128017078e3a7437780671b7a071c06884fb02aa00ec07780bf00b2009c17785150a360f842698e9508de02041fe8369107e1d3c3b1876b0e4e1f2c11d83b285df0b240128017078e3a743778b9100ce36f40e380d1094e055405680590032025c654807b032e221c44586e710aa20242a6840308ee4b946c882ef1cfe387c5d78e9e86db0f1c0b180bf0176009c011836d0a222eb428c855503120f846c28e9b1aae3a5423b84d720790db626884cd078e0db42b792dd19be3a722b7ce371fba387a1b6c4cd078e0db41c2c06704a237647ee8dbc86db13341e3836d25ba3a721b6c0d3007601bc39c8fb70e6e131c1e3816301de019c02c810910ea22446de8d85074a0a6448142c982aa03bc01280170206019c032806305920f2401d83c7070a15bc6248dd51d322eb40b4836d0f3e38d21b6c0bd06d915be0aa810300ca018c0b4856f070a15848e182c9002e0f1c1e480671b7e3a8471d8cf91c4115be1c285258ad215bc82d4385802e00941c285e10a3e11dc8e185248bc3005c1c282c907920f1c0aa803b01de009408180bb015a019c03280630af205a44638c491baa3a6435582130bc2062c66f8fed1c691aae0338dd506a638d412888988bc302ec056802700324b2c1094385817e02b421283848aa306d48848e80870b05541648017078e0f240818c491d320e147ee806500d2128c05f80bb0e8d0e1600b82c907920f1c74c8c4902aa040c05f80bb070a11dc766853d237a3f721c2c1550592005c01d83c901de040c032806311f61b9c0b4885503de20242a88553036a141428490af0ec50b2600b81550206018c16483c508ea0e1461085e10ee223ec25d86aa8ee302fc05d806900ca009c00c84a307321d1e8de85408d57149401245e1802e0b241e28063070a3084624815508ea040c2f092991171178691c8fdc870b0554164801708ea040c1c288c70ac24a648e188b88a4b0c84482438582062eaa164c15502060194031816900c60b2461d436da592335a164c0bf015a055400b842501de02ec0568063004600642a385612386310c0ea840308ee06d43b582050ffe221429684d503122f5c0c8809717410096031802505923032101c3331d0106a675b80bf015a1094213871d175a1c22012c0bf015a01a401280d103524be4737903f1afd06a601280d101a6032c0d48e0b191a1aac6b541a9817e02b4869806906da4bcc23181a90d1243720d4c025019632740688d7b017a02b400c820305c100960aa806900ce006401281a9070a0db49798dad1cde42047058fdd0b561174118828f21b61c221c2c1550352005c1e383c9017e02f4056806900ce0e1497b8e531b4e420470290310d2240d4147842b0aca44ea1c2c027003241e405f80ad00d2009c00c92f9115a10920d4c0bf015a01a40d492f91cde40fc5d841a98e6e1d8439c801702aa019c03281a917620b241b68d211b5a03bc8848e45070a15740da8e6c870b05540328d2101de0db47db803b004e00641cc839b089a11742d3810703163c9c1a8c3510e110b265d880bf015a40fc0318155020601940b641b583aa11dc09641a98e6e1d8400b83c7079205540328e531ca2347407781a90ada17846bb8477107d06a600b83c700ce369c728873f0f62) (ReplayFast.packedGroup 6 0x211469e4d8188aa35b63f588169ad746944374d678d621ab424d4d5f8616355e0f080fb0311350620a86689a7b21343714d3782e60ca2697c5e70b1234ba664c5e7199134d6362864b0e1934c61a1830a9a5f1b442ec4abf957e192c55c4d218c9219345804b6d8c9219345b64cfb8a46149c5854ac5896212ec5624ce3886649dc35e8ce299f300d4678c4450d6533be21991391ed211425a0c52b168133ae3128aa699cb1c742bb4ce39ece1b8a66fc4b708ad335e445816e90d321a437045b3875216ca302c5830c9a181266ac6490d19332e1c58f5699771dc45824cb38c923bca658c4b509522b6a654c82310e21c3a648c64b23f532360ec80c699070b4c3314c7180ba3f52624c317060d310e2c08c16986b460c2cf4c318c462de2617c6bd2021309625a84b7160d308e8c8862322c5305e35e8f0097ff0adc34c487f802e21fa469c01711a52ff62578b1297e70adc34b4bf1896a12dc2548ade97cb206c8c84be396fe18ac5bb4bdb856e19a25ebc4b1201d2f56287927a97a7033488645bb882a16ea5e7c07b25612f3606881f291931b1c4644bcb8c6a44da43cc1d5224d084e072821290eb189443a47ff8d821ffa22fc45f10f12f1e3249280978707449564bbf8c4a4a22171c62305c52ef62029202977703a48f74bb5855e47e25d9c1df24152ec60749030975f00fc89244e1886e13825d6c4fd23012eae316914c90bf035442f485b87fa216a42cc2a310b1215e030885691c3144c470474980ae1d222a8c1e50aa106a60f281a897531c7c9674b9f8c4a476a5cec62324e52e560f58f1c972314548f04b7589924712491c63922f50dae2df836a923f1c64929491d8232406a487c045253d24160f2910e9207013484b48fb8b621c9247cc0b1016609ac01983e291df0adc06348eb882e120c89748e183021c9a463c219049122e6409859e90831f7c42048ad8c6623d2127c2ad049d1e56319825511ea20443ca474b8e96000400791cc91570f2c1e48dd91b863c3c6e6421386a6084a454c21904992296315859c913319dc8e986e6912b034c39248938e6e01c2448c365075d222e85e8170910f037404d4885882a0adc30986668e4b44ac3924883883607ac2a0469d842e1a7243bce691cfa17ec6f84875871a476a424c62d0c4e18c45ba47ff895a10c423d47bd8a2e119a3dac0e901ca15ca3cfc6db0db20efa3c8c7f50ff2204c439859f0d421c423b8c64b0c922bfa3aec6d90b1217623adc32d05063d422afcc3f0abe3aca3abc83b0ce51d2614185ab0e8f086c1184727887613ca355c59500691a3635e891e8ccb0dbc78446638e3e1a6a2f0c5c3257116ee30983e28adf087c7ae456b8b56015c118828919ee108a2a8c41325c5149638b83210de511f616c863f05c1118e28c845d8e3a33a2227c1e70689113633180c50cc90fce325870f10de1ed440f82f10d4e16d21d2c57f23d6192c455436b8d5a1ac411082ef855a092a164d02d02f108d6318859c82ab1afc2bf92950dc502ee05d88ef096223aa05dc4b7095a23ea02cc57f25262012012c6311e0100662d892ba802f02fc056806502aa005c0128059003202ec1e48d3d084a006402c801702aa00940328063020605a405d83c900ca34f41e385251a5d02ee03280630206019c5e58bbf078a2f245e18bcf11063adc5e38235175a3c548e18bcd08e202ec8e38904817701940318bcb0176008c25c8bb311f205a426b820503122ef211ac771114a11c41b540198592016400b8065017e02b40138019084a08d483c8d408593016400b82c905de0f1c2b2856b00ca02fc05687091d6e308c69842ef80b222a2164c01700b22ea411ac0651d220f1c696410989fe10cc2284107909a13fc21982ee80b3055400b80250592042402c81070f2208d21d1c55b09aa14f211ac16300c62f74231823518022f9461f423580c630d41fe808100ce2f9c0778299047611bc23b8c3d17524982083c05902120b24012816302aa03bc00b8103017e02b40338063004e00643c8839907c2113422e8be717ba071c11a8c01020e0a6406a8b9f012e06ec2768c3d080611dc96b423580320164013839b017e0f8c16483990c7211743c88109004a02f403190e9046a405c5cf42358032016401380bf05920e6422683e10f2204240128163002e05540318107807e13540778bdd038e065c08387570ec21db40da8177187a13b45ea41a989da062202cc109059200940aa8017017e02b40d48059084a058c11a83a301de156c26683a511c233da1d2c1c700ce018c5f18bfd184a0a6406a847708061d3a1d1c06317be332c05f80ad19ee10921aac55b0a8508ee0e380d50e9d08d611a80bf015a1a3211ac07d010201ec05f80ad00c62e545ce92c31746426c66591010855016600b81090476018c0d48c0105320b2401281631d0a03540e3815501de01641d18c2106ca010c1d28355046a07c4227818b032e2fcc3ad8b9e874b018c03f807d10ee2fcc5ea871f064a0d7a11ac763046a40a21d1c0170212018c0d48c01059200940aa823b0532058c74280d501de0e8c88482ed066f1da43dc83368747018c610804306ca33ec0b18e850476306418e81c701de018c02c887706aa07d40f88547074a0e8c5f9844f20510e96031818d25550e8e03180bf017a02ec2028403188230f41f985c10b76))))) (q (q (q (ReplayFast.packedGroup 6 0xfc540803f153600fc7c18a71070e2abc25c8107820e1b9a01fc5211f062a3401f92dd14fe2a1c53583d5020b148c5e3911f020a12ec1e8c6e7109e44ca082cb2f0bca2cd201fc52125923e0c01f8aa1184a148c6fa884d0dce34d4583403f8a424b247c18dd9142e29bc25a818b070e3df455286e7109a214c42587d90fca3ec43e78ef107de0fe42288457227e0f341e983d1086a00fc1d981051f6e1f0a6ecca8d0a424b247c185231a6a37626fac7f3244205cc7a84dd98a460f54313930719c6447c2f28b02951b14847c188e91ea205cc0be8a8d25ba29fc5438a6b17e3148c1ea911f1d7e236c25d92c5165d2a362908f831ea205f40b992c91bea18f45468c25154210cc5f887e30fe248825f8c22f11d211441c185ad1bb24a9a546cf830a424b245f88a1714de12d47a8817d11d20e1c7be8a8d154a2a7c7ca884d10963b5e7d88ec79de244fa5f8c5211f063d440be8df502e623a431e92c90a4648843fc887321e2462429183d51dae162496291cf17e214ec2698ec69daf338c5814df59ea205cc9648ed7154230942918df524413b5e964930914de23a41c38f7d1dae2a3654692c58b121b5c96286b32617110c7824ed78846113455186491dad4c268c483d5260f2f1c6718b08a4e72b3c9398acca6030c5417352bb91d200d495d80bd224d46262918d349efb12d48c48f569a6b0e1c25a8f7d02110c8e1918f2a96eb149c69a4add8e3612a425a8b7515b94bfe02881bea5f30c6c37b48e5865a239419451e183ba4782979c3331921480e41c88371f623bc48c8906f24054bb632486c90e1941264149048a5d7104c1f152e9870e3d5a967cfed06724b3c49252e384364a4a964c50b25914b8621983d5096a0e1c22883ef0fba1fa28bed17d02114b7e1c38108a5bb18d43138a089fc306ec7f081be861f04e418752d788663bda969c01f00660e62967c21b03564a4c1af52cb870e29ba964c5070a022c62961c58922cd285e3138a16a44310cc9104a1b8c4e18d450d52a78b1e163495352ad870e2b9a677c6490ce109e6162827887e71b241f94ac5950212ec53548e78826150a46dc8e717e22b1446d4cdf8a0a337a586c4ff19dd239e58692ad11cd4aee95d92a6961b2c3459384b315914ab625684b915ad4a7e1dd85dc91d3021401591a891cf2bd42558b4691b72c5c2578ad28a433e0c95692c3072a0e4c28d812705ce43dc113929f254e07bc00b816311ce237447488db0a0e46641ea852111ad4b0e28d843b11c2060427b841325113afe27e8ebea55b146c09382e708da11ac87b843d087e08bc9564ec187aa3b0295dc0bd04d50d261a481c0a56307740dd52ad9e0a058c056809903814aae042808706554a9e01a92a582fa46a294fd0f7038206ec907817d015a00d287bc08521ed4a6610081c101ae05a294ac6c30d8228aa949c2ab04d54a261b883e2a5030f545e34a218c4e28827efc05d1fbd388e71186e6a27f160c326913f23f547be8f786290c46289293ec6270c6a288a93dc5e70ded285e31a8a16a4e70f5488f4c2387aa140461187b7108609644118ef1064e0ccc901526b8a564b9a930d1d5201149563258670a4a7177c2ed924d88320eea920c1eb065148ee29384b10d19482e295870c94bb140452e4e3b886e38ea903c6c70e1d480e32485fd0d421c3a8fec08b247547e6201911a86ff0dfc2d651ef96fe18bc51151e58a0a13f458e4a218c5a18d45104e9b86e20f9a04ac04d012930f674d8eb1078e30f28f0cf2102dd47361568696a38b1b642ca86b2a38714ac2918b46a31b1ac4357918ca19b433407b832ca3530cb419482b504d5469628385011535466e4a484fd1295463612285e2a3073bfc370518180aa0e6a8bdcaaf0a1225528b1c63d0b1217942d6515d8dae1aca85dc625217545361a083269303143c283898092fb141c4be513d8a0e143c4a5497d8a1e25f240fc827103e16d289bc5130876015c029846aa267148c3fa886f175a3e4e7c9912f82e645d2895c64d202e3ecc8fd50198c7a4062641c63f190511f623e8698a24f0d1419351258c4a47948ed511fa02e3ecc878510f8c6620a2886c38b177e44269268816a203146474a50f18c9a1b1438650dd871a46da86dc6db254d433e25b8a62a19b0cb47488188a17718a44f350af84b23752855c801109542762bf86bf1e0116ce2c1864d0b65409e813869ea05740ac34f50979012452a847c6d9061941fe264907ea11b13bc35950838d724572840c5e90de541e6837870ea0b70ccc193503f87ee49f42ce50318d7e1b8a817c6450d3540b6027809ca04b0df495250198e2e17ac34a50178b0619342fe500f81d20b627f6c33906513f7677d827e9fab023442e8fcf8fbe0fda4b4c50b0a1e141c4b44fc5809e025a7b4c50f12dd3d9e28789449ebb037404b4f3f9dfe1b9a793d1b724813c0e20484150d353ba6224818709e53aee20483e282ab18c40aa4eb78dae1762752c37d07c53a861bb841107c53a560c4832c9d230d0c1934e898b021894742cf350b3d39160a084a29c7b1b442f14e3b8a561362714c6c70a563c0a710c0c30689385635e91429be3209c40991da9bdf005c47448af802e22ba6ecc01711cd2f5e3608bd69baf05cc0de4dd58c4a44f26e0c6c30dc507de0fb80c69b1f1a843704d878dae126a422c5830d7e) (ReplayFast.packedGroup 6 0x3e43594a5b8d7a296a98ec51b199e119a100c1df0a8507de10081f6a63714542784d35954a2a2c69a8a7aa6331bbc72853179716477a98ac09103794c3e22484f2a5cf0e1c25a8e989ad735ac973530d865a0c9c0bd8f1ca1970cec86553098a3244ea168c09105a20a4a983c6491eb54b8697084b9095a2b6a970cacf09662c4a585ca6b096629f2563cac7097212b456a4ac7961612cc56352cf8dae176a962d14f02d14aee8a88326a55b160494252a7a29e06ea952c18109ed281e5038ef6a2fb02c40578344a24f0dbc1df4dd9883e10848eb45fd8b0217f2483c105120d28562808e22920f241c48e81271ea206040bd8dd9007e3ddc28c8a150f7a11b48be843d00ae449a8bec1271ea200fc7bb914f0a3211b410281691f3615ca893c5452576031410d9126942b133401f4907820a28549528a870d7a0e34483917d15414a9650a86bd1dfd4a6e32491d50dcd49f606883fd223528567c181051516241c5528a15158149763f2925ca4e700fc8e5c71d2395296e36386c914b5472e28c87088e1b1b1c295843723961c3291ac0b30a894206280850b1641041e1c492d0807f041c01f9081020a2a9a901d29b1ded420608290811ef6480a840d081020e00fc4839234a407241c8408107007e3d440b99202a46b2a0c1e98a9c97af1ad45eb5203953a23b45485081820e42028f4c71f1ebe0d828f2c6d70d661aae2c986aa98870ccc69b84da982f471401a4107820a310c55585810c4a305c08351db8a563e4a8c4c6c3228d452e02b839b228700cc118410798863e0c083512f88663e4e426884b0fe63bc47c984da90d31af44344f3f9e7e167a70acfff1c2a21ba878c181172214e44724e8988762d82621d12f1d12310c08290f0a25f049c173831d225e3d440b9914311da3dec4f086bd152a18cc8f45143a25e3d440c0891d22862a8277fc6251dfd23b625888eca2873dec8a191478c4a47a28a1c6c10d862952897c12705ce0c7489744dd973e0f5440787f109b944be8a18f8315823e0c76b8f5102e616042cf880f0fe244ba8a1cf5103023e0c552512fa03e3dec54c50f1920e0f4c5508625096e3cd635e8efe988704145438f3518863a22857c345057a0ae42ee4e899d1242067c1803f020a2ada744c1051f062abc0828e88886b148c2828ef10fe210d47c24fb78886164c8ae4c238c92308a744c91d1d113e56221917e9daf18cc3128a229d133e0c7448a371582241c76b8329064e05cc12c8505154a48843fb882307aa375276bc90706663d440b98aa50a0a148c91090071f093a260828f8315151cce39986e6984718cc35b8e8918463b5c41c4df19be22f9279ac6330c4a282277fc6e11dfe48d276bc8112469281e5038b9e9d7f35b443a47fd8666388a296c0a90ffa14b2711c6c7086e14ac8e587109beb0f5471d4dd9805e4a9267dc813100d3306324870d1fd648d2389cbe51f661c4a654c7170daa0c548404c3580a6418a611c5810ce609bc61a8be497e332a45f2c5810bfd2d96565882d15b12d8628a818122da13dc92088e696b33cd48ed4b3d907619da59bc5830d9a191c593c2390b692c7e09381c09637104c29e4b19a2722bd694d85fc95d300cc2254ae588aa35b48ed4a1787aa0fba50ac3d5071a042458687e902e6208c857832c940f1fc44074a05a1e60f0a4ddc6b71d1126e66b685a0921b02cc2a1403f807e241e0c08f5091db1b048a348e9818610923e7c2c5133114868e9867687a30b144ce42758ce620e476b8836820f2abc082c31d200500fe2908f83007e041413a810716b22c748f28c250d7a1b8442687e5255a1f0c22b410784ea041429083d115e2041c59143d189fa148c1e98acf097610b43734275820a3e0c2908b33160e2d945b885052311041601f810504ea08bc474852107a22b8450a8907163218a495384b90dce213442587e51f623bc489f87cf16ad226616286728f9f2c6496483871eae114459b842f22b90f462908899097608bc47492c9142e1f3c4dc88ed140a4a9c373884d109621547d88ef1101244fc2a68b1b19f61b5c3598445258a17941e88b1e8f9f22643e78a1709761b9c4268853109621543f28fb10e623bc484b913f19de08bc474890d167a2d841c392a70dae33042284899958e12dc28289f50c521af447488991ea205f4370884d109621547d88ef1101244fc57285e522964b1456a489995d219247114275820a3e0c01f8b5d15d6148459089cd143209d43e78b6684eb0e1c25a85050d7218a432482c50ce2477c41c87d90fca3ec41fc845104ea1a942ff47f588861aca1e8c2c5113104167c1803f020a14841e88a1b15ea281c4dd83d50fea1f3c5924af595ea041e25c8387020d2bd650d89f7135a0f543fa87cf15e51fd632482c5240619ca1e8c3d10fe92a361ea913287a312ec1ea83d08feb14841e992dd0a4623a493983d5178e44cc568884f0e3e18f42f291630e124b3c7aa8a39258a236c37247c38206402a082c03f1f061484964927d020a287457a8b27070e1ae43e18b730f9f1c7c31e87090f9e3d423e1c3d50c92308c90192910cea1f5c1378be4820b49f447485210f862b4c1ea81051ea205cc0be8bf08f8749f47a887c30e3e18f438487cf835e402a3e1d2e125022c2221ad12f24410f4e29185050d7a12dc8a187f510de3e4c910403f8a42)) (q (ReplayFast.packedGroup 6 0x4b262218380a53f04cc08047f58db61fd27c9c5231f25496619481dd11c90c3e53d84ab153106e610c8f96804f009c25381b90c7a4964093919923960c3c6f7801711ba12c446b529191a6005c25b88dca4b318f48e58027020a2b12922c65919c61a6a585cb0b095a12e453650f79e4205a27c8c11b24e1009e013863d2395009e0138105115e0c3e0dc812721ee3e44678830f03820e54113933f02c64ca27c8ccf108d610fc7824cf1872610f42354ccf8caa186233ec6d719e1009e01f80271bde400c1878105037208bc31e87090b163e442d6867d199e2c92801c085010e0cb27c8c39906e20dcc9528b249e2304640e04027807e18f42c580270bca19546374a1981124d32013c1b9061e286431e858b0b5a08bc78890b11246021c15b86450cae3bcc19983990652009c0bd80c702323e42788c58b239d333e78891d11e0928662c5863d03721c2433e8619010e04141878269045e44cc6678a1923a222bc01a4a1992464d3c899826712460e7c043858b1e0a0f6c1be86b32006286448e86dc9433162c9858a18a00715042a892409433128c2278a1905ca05240e04ccf8232333c801513382fa04440df50d5881a150a7e0c0ab016e0b62788c11102fe06fa74fc3e30b1a473a718c5dd259e3cc26edc17f261d36de220928c9a874b3c94f4d3b818a4d4a671c2ab05621862637d1cf124506e60dc81ab020a4b22474c0af11d1310695a8e1a837306e4801474b86663bd20dcc91d037110b602b85ac83731c1421684fb0a3200fc28d8515020a0c3c0c58119037202140b9817b02fa1d2a3e9c63d0bca49123a5ce310b1617e431e8c41084a02b40648f0506c631bc34b85ad0c8a0e0c5629321164a1d2c37383ff109a1f4c42a4c6f8cfe248c1e78ac50e972c9467186e7109a213c3ec874b252244cc9658a7e988338c431e869f0d3616ac3228659068a0c9c30988af018e03ac0358165029a2b1459286e71ad63bd44298797204e4d0412a82ed18de496469d4b0d81823f024ebd2b521a910b6082842d055e4d2c16c442d820a145427d8519007e146c0c58327010e086c15582d9015a02cc9aa8119123a0ca4173817d006a3c441b18fa3064e0aac16c80e9019201dc2c585f90c7a10b449186450d02469c2d686b307060dbc35d8ac51d862c943708d6b109a215487e87d38fca20244eb8ef303ae148c1eb87d30f0e07c42a9442d864e162c31e83cf1e32473c1b8861306fa179435986bb0dba11bc562842d02a22c9419481730dc2213c3a5913314fe4b9c537442d964a0ca40b986e110aa202421685530e9510b619481731b6e10b43a5ca8115364d44586442d885a072438585291a863ad474f8c411bb601741e382a50e9536de77a8e81080e39fc6db8c1913b23a0a9aac58b0c7a008402b83e10b5a1a04491535381660b62718c63d0cae3c0c4914b3f967e0f545a84dd19ba230dc1288e30a69f009c05f83e0a69b0dc401a430f820a0c3a87ec3ff21f90fd61be83e0861f020c18783f50a36049c235843d087e22bc78252c9a69e0ca21fac63d061e472c9648ac507e94c2e985928ca59318f48e585ad0456162c01f43f5845618f48e5934d030206c4384867d164a00fc49183cf0dce21343ec808b2592338c31a83f4a6a329c41c38a80a69f077448e88e4a6174cac985534d865208bc04c934b923a45f2706cc0f1c1a09446d7534983d205a291ac0af24694d1e22580f905cd46ae09c8f9723564d1615c824aa6870af4336531b882e0ef2900c47724014c3625384a311b5338e4ef89e519c6278a8e8c3df1245409e5168523145d408e6008e1f078e389a4edc51513b528667238e730e1639da4edc44902fe276c97584f693b7145498d84f307c605fc79d49d98b62446a21acf031fdd0c3e18783930a3618f48e58051010608ac01f920f0b1602b405780b313b20f8430e8269024e3c1477384352651276628d8181087613cc472928f0a8510d60be8101029606ea187c63d239647441878435050e00fc32a8922886b179431e91d123960144858803f012208941468399234e409c8bf930c861f474431e91cb045600fc2c5861d0b56408c382830f20050f4e4d4882d13590c3e02882e5073248548e8803f1246191499b805107060dcc7f092a5064a0c3c5628ece861f129c187808b26424b241e98b250dce21343ec843493af2a6c0848a80886b18d41fc43d394321b9c42583d313ca277c21a89e287a7276c4eb83d313b1386e34f8e1b0d2d07b609a81eca683267c291899ca0474cdc811533fa67e3c12813c5e50d321094062840b0bba1d7412450238d3e409c811533f82220b9a99ec63505014cee18680fd0d650c3e18784d2a673044401a52438d6a490a99bc0511f5d28765008a1d096a2832245c1e902dd120624584810d65211635a8844943328742918a189c37103c2124db9881a109260dce1b183609446dc488f802e223a99ac2bb0495364602f8d90a667141c2a953318a4e2cfa724cd251b62383c6088e4919e635f2997cc131c224cb61288db2a6571b6c67853298a363b9c01a811308cd2c969648b25155d4c9e28f8d6a9f2f1b6c7cb4d35a35a134a562cac514f62a2c25a8aae958b2b1425c84b714e12d161028572964b4c8c69a4af3964a2d142558af2a64b1b743595323954a148c5575321a59235ac69a8aaea63f) (q (ReplayFast.packedGroup 6 0x317c1e487af1fca1cec3e247afa29e123c24b87af0f924abc62947c9a29e12541928c5518be05345c9815118ca0f24237848f092e021403287c918d63cb45ca834718ae1acc12882cb0cde41823e4c7c9177a001c88c47c9880a16c403f82a700ca017c1d687c91fca1f2c7da874110b20ba4a318fe90292446c0388c5118ba00dc0e281cb189e319c04280fb229e125c2478f3306ea00d2a31c0d128c30524628545f892a1c2c633545d829a3162a2dc5b106ca10141d9522b851a4cda2e0c5c1245530ee74c83c71875516655384b71505515e24684930441515624c86b2a1cb03bc3964177880e202a096c1cd1e821d9c3c3812d21ca05da9d1c6d10caa4e8a009c0130755093e127821f199d4f7e19681e3064d35ce0ff8572992b32549ef8ba297bf35cc5ef54538c220cb28bcc43322f2136266dc541246e031a5dcccdb17720944666427f8c6a09faa28c63719c6196434b544fa482150a7d0c6d51f4151360f28328a39f473c1cb544b88724572a24c089010e42b2a23c431095a114aa22c63d28871c743be49098a02141c48454418106021c8384af587aa189c57a84d8a87f1444384543d8c76430a903cef1240d50ee04683f8a87333dc34f5437886e136a0d0c6d503413f061158fc0a86b150c28884f6a867063c0f9505590ae41545e15431888213e2a17c64926cd50b631f8cb6a857189ca14c50f1051466e54085091289460e8c18b9e9537466c28485031535509e01a8187065150962c5803104ca4564858832d082a061c1f05423810e0224858542181b6025aa0fc2e700a650221b5d21506d61862a0ec32f0a1220a2a0dc62b23cd50662048426a82f082c2ba54158fbe0fe2a09c73700dd2d663128b58a823243c0b4540f8772128a967c5f7259d3fae7f59312a81b18eca05c5910c315026132826904612c9e3668b2684fb0c5413e540781ee06a2a02c4831e614abe15c92aea6334c7c01a51b7a6323a628b8d1b722e1500e130832ca127007c8495401809a0272995d32b00692cf659e85a0a483079492053ff88820fd2685c1cd038a07446854bc580b62f129fec0d301aa2f725e2c05d00c22f126b8c0d11ae14fee02d80d3052e02a29fcc4cd08d9035e28885190311011602280d6a7ef013c7d753f5977e12e48c153f3a472145c25f805508c94fc621b9230a7df19242ff508da11a0cb29f6c41b27b5333e2c88ccea7d7146c23553e98caa448a9f3c087056e4d729f2c2190602468247dc40511f54f8e20583c0a7c315c407385749d971ae428688289d57374c75585b11d954f7e1288c84a7bb0b941b053db857a19a29ecc2510f1d4f5e01c808e89bb140426e53d581e604b29e9c0f302ed4f461e48d00a79f13540c453cd8dbe17da9e5c5bf0d654f261b483fd07594f1e01c8070a78b18bc31589f8a7871b0c3608a3aa513102494447a1803a1e829e0c30105f60d623d0c031073504ae0e387a102554efe7cd857aa77b36a41768e42a7771c642bd421f843e0acc12453b988220ddc1e153b7a0c64ed618893b380a60b9a9d8d135075a4ebe007801510d54e2e31c938aa75b432c1938fd306b5245e09c816e80e7034c48b8072a7570ccc18453638e324d8a70ac4b11c294ea69d4803483430c540d04733886212b439941b9862606e48d553a9821a0b9a9d3c41307c14e9609391bca4db192c47a939d10220ccc41c926c90770e24338883b04694dae406833326d54e8e2c885daa7433c0c32b8616a73f0ccc1198308a73b4da4648539b86220b9a92ad00910a61cc492a53998c921d2c1af82bf24c1286602b8a18a3570c4c8d5536f895a4dbc37353978b62398a44ac29911294e563188b76a727099c12f803e9faf076404280e71fad3d2e7a586f90e2e10aa95ec40325794176071806303d641729c8c3fd06d20eaa9c7c54903962f329c6c0fb03511d6601d8758a11707548454bdb8c262f6a9c5c58b0c311c9e28987268f9b1f943e64e479b5e0bb472353898c120f8a9c3c0d300e54e162c891588eef1ddc2a75383879e185a9c0c01711ad3126033806518914dfe283854ca6fb0f1c74e537b802e149c46b512f8a4644ba9bccbe10b6230229bbc89d0b6d4dd635f857f00494dce1999152a6e318fc38f82d30d2d4dbe42687e522d54db6193825917c94dae15f835aa6d321b440891eaa4ab188c92a5367858a18bc93051598c76456248ad009109a23de408931291bb005c46e40bb88de02ec47b84a912290e9636283a4a6c71b4c9b150fd8a3e43f2667c637199d17f631285fca54b14549524be58c4a2f925d7c0cd175d2eae2838baa9bb714546ed48978a26225a777c6d51ddd4b9602f92e48e5b017439651218392448247fc05d11fd1e3e3c7873d00de001411f510f8d6e443a43dc54d10f61c429b2c5010e514d8e26286f0a6c320442d045218a421b8a974c50b25d14d7e02a8398a6bb039c7fe535b899a1ef2815d02b0d294d66313862d16fd4d5e2918f84a6ab03040618668a6a7117c6225351827a128498d849ea69f04f41864f7d8a0a3df275bc3b90cb63ada9a6c6af02014a7e01a810b02fa111494f40d781ae02629a5c58d072616b2187c30f15154d06280850b14fd4cc653a864d14ed4ca6105911ca64310cc22a530f88121092013c22b004d470e313850717ad2d768e1933116b94b9e01a817d0651) (ReplayFast.packedGroup 6 0x5dc3d780c70192175c62980fb189e47142d8840527613d36a588c6b080200a401181770f5e031c06485d718a6017c07d8c4f00fa471407694b718be50d47a694af18cd50d6a588c6b08020f3c014802302ee1ebc06380c90bae314c07d8c4f01fa471407694b3286a319aa5bd4b118d6175c62985b1296d52e6309832ca96f520c014802302ee1ebc06380c90bae314c07d8c4f238a0ff49d8d3b1038a52d68e08c50a76341849d854b380be01f4a5754838052008c0bb87af018e520c62d85d718a6519462b8c5905ee0d1c8be54b18f5e31a407e85c10cd619fc631548985ee31623d7d4890f5d52be0e880a90ece2f0aa44c5d718a603ec62780fd2956318c635840b081a102462f8c6709f231842d884d728c22e4c06980d118ae31440a58c6508e23c7c0998b3a8f5f0feca418c5b238a522462c82f70f5d5226a44840918c5522607d8c4f00fa47141fd85d718a6017c0548767291231ac7f48fe501da31845e18c67082e317c2d8836920c20eb2a44c0ed08361054a538c668c1f52243079454a95b1254a4454ab804600a40bb80c9018e52a62078c62a77303ec20384050802319c62f8c611e9a4ee2a41c0fb22e9175ea3494a88ba317442eb86b2a38b52ac63591c52906471414a802f049552ae8e28295005e09241548c5b28ce4712a54c02f0491529e5e18c60a90352042248544a38b314c0118c631f770a9c6358177081e3eea307c4150c1e0f8a8c6d18d23894aa615384770b624aa2a52c4050802318c62f8c610112211aa50c2ab29494e1e1289386a93f0c9462a549182ee0db28fac31718b13ff61588ffca22b03440384f1f8742191407485dd0d22316478f91f5051e031478b842aa0433ed434e417782ee318a432c21b050609aa3d6d45d17251e0e201878318bd05de0bb81c3a10e2e4a0bbd49118a6017c0e18c6902ee316c0ee81e703c607ac6288c4d189e467c63380d100fa1eb462f878310ca3d0441f8c5908de44543328c5718ba0a641288fcd807a3ea2432cc6902ee316c0f58c6703c6077462880d10f5a317c3c18c4f00fa5244629805f038621940544783880e0ffc635878318c12196a488c5301820a7c14c94a68f5b05dc62d81e3189e01f40ee8c5101a207ac63381e7189a31a4a488c530386030420184771b22480462b829f294a31520bbcc692922314c0e180c3015e0a944328c4d03c207a40ed8c4f18ce314403e80d102ee315c34887ad0f0207d42a3842a8f5b5244629805f038647fc4058c61080e100c6358c5f0f070ddc2f0417790ca31340ed8c5101a20784627807d03d2319c634949118a6070c06180af04a21e0c0fa85470856524462982a500be070c337867f10be31ac0bb87ac8f07219462681db18a203440f08c4f00fa07a4633949118a60a9402f81c30f061e043ce880b2942100c635949f18bd2196a488c5305da31a40e180c3015e030443290211f9a04bc6278c5103ca33cc6338c5708e62ec43488c65051e33dc2154865a922314c1768c690386030c06087691e823ed4a54825118ae31645d886911e3e0a0c6288c5501a201fc10b869d10ca16bc78d8c6aa953524462982ed18d2070c06092ef1f5a034ca53cc5518ae52961418bb0a9471a1421545cd8dae11fc2e686b2a9430284053949118a6070c2038c6703d207ac8228c5aa93f029ca488c5301860ffc630837707c616ec2fc8c55042e0972a4ec7070d3d526e06a80d318a2057c5c94fcd83b607647e68c4ca9331c2c63554978ed61f2c1d85495880a31aa7a1cf43025d22464488c5ca92711dc1d854918182406c463548f85060b72a46c2e9049121ae435941390160014a09548ba55e2e4aa44c419078542860f3813e84870a6c1548c5718d603a4207904a8023318c1598c5500fe0aec635805d052a202c3c080c501821c2c63385430a8e15840fa8c50801b074c02e82ed00163fa47f8878d0022090a005c00b001a4282a43c07f042e4afc1288fdb1725521614a82ad055e314c62d821705da4aa61218fbf25510ede63580c501621014203840118c6317c6338c61076e3a842c88ccf239214bc215546f88de11dca3754838b8a31a2a40c1eb0c2650d6a1a8544a8ff1dcc62c547d802208faa3dc5af0cd61a0463454798792318c2ad8c64a8ef072414d880a854301fc1508fe8847b413c11e947582923162827c15118b13eee14c829f18ae413c62a4355881e0d5211ecc630272319411e80e901c6315c5c9817105f60c5c18d8c5304a2269c4cd84b3132d08f609c813500ca0ba4632945d172605c417d82ff18a608f462f90f31e1108f605080a707f60f241fe840518c231ac04480c7056e0ac462a8c57042e094411e8fbb00e951ce1bb8f08a8e3316417d8c52a30b0dd48c2546f827e313282ec40320ba319aa36c35318b151ae15b84150c2619b2a34c2fb18b1229e15588a6a8cf0bd462c4fcd9f9a313a6eec07f1bb9219e0e181cb038e319c626840d0ab612142a140018482219c7e580012825057e0af8c58a8cb09445c99461a10e318aa29c5b1080a3f943c683ad002a0062957c16518b14a768018f2ca0bb0ff46308c630112417288cc07f00fa31541928c4ea08b4114626506198b22ef60a6815117260f2463247c9a8a64d0a3e2c405253a31aa3d7d461038a072c0e48c4f18ce316c8a7814d02a211bc24a8b9318ca)))) (q (q (ReplayFast.packedGroup 6 0x315c2de8c5f066e31ac2d883a3015231340ea8477238a03b4177800b1fe10db60bc8c570b7a317c19b8c6b0b620e8c0bb82e906da31621d1c5bd18be02a462680ed05560abc62a8c5b05da1724845433782f2315c0548c4d03aa16f462f8477238a03b415894ab0e9e073e00c8c4f0062073a0bcc0a9189a07542de8c5f08ee4714076949b02f22e4c0af8c510e9e01fc19b8c5486a716c4a3280fc866f006462785bd18be02a462680ed064a316c1768337211505e6a4d80a9189a07542de8c5f08ee006462791c50062094407e85b118d605e40e7c07f0102315463084150c26061c1f44179815231348e281d50b7a317c23b80ed0e9d03f689a93af076500662de8c5f015231348e2807d0f36315ca4d801918ce100c90040198f360e8c1a9801918d6073c0548173269a16f462f80fd07fa318463187c50bbe19fc5ed832c81fb00a43cd8c5701fa008c0bb949b0746031c0548c4d039a01f40b9805d238a03b4814876f02f2040426a876c8f5b05945c9479b803231ac011802902ee0ac41d180c70ecf03a463143a3803252a46354353803231aca548173065a02a4626817702e64d3400c8c6b18ae03f41a981cf18a60bb462d876718ce00a401180c7293607348e2807d00ba0e8c814876f01da4ad430994a68ecf00a401180c70062007401792b50f9233e4a40832c8747315c07e801918d605cc2de8c5f004600a40bb83fb07fa031c63094b925690d4e62b80fd039e314c2de8c5f01523134011802902ee0d4c62d83a307f6417406391c1172620d462843a398ae0d4c62d949b003231ac0548c4d039a01f42de8c5f238a03b4011802902ee3fc4237847708ea319c632841b1e5a0d545d992af01d50d4e07e949b039e314c3cd80a9189a008c014817707f6031c63180e323822e4c6798c5081fb526c00c8c6b039e314c0548173269a31340e685bd18be03b40bb80c5057a0adc62d8c5505da03f43cd8179080613546338c630a8a3fec2228ff68033073c62980a9189a07342de8c5f238a16c4202801906a6315ca4d94610f5a2e4c176876718b50d4e00c80c50b7a317c0e78c530b6202a462681cd01da05dc15582af18aa316c10b948505da4aa4237847510b2319c632878b0ede318c1d18178803316f462f81cf18a616c40548c4d01da008c0148177003203240638c63081a1024633905518c100662de8c5f080a073c62980a9189a073403e805d238a1d4c7da835318ae5194a30801928262e4a1a9c0a9189a073c62987ad18b20bb462d835329211eb62de87ad18bd0d4e2de8c5f080a073c62985b1015231340e6807d238a03b4174872d05df16f462f80a9189a03b4011802902ee03240638c63081a1024633887918c1073e0178353039e526c1778c56839f05cc1a987af005e073c3cd47af8b7a317c0548023005205dc1fd8405080631ac63382bb018e0404224876d888a48d21a9c02f06a60ae4a33824886a702a40b9934d005e31a43b6949b18c6315c80982ad210e40d41858b9306a60344628476d8b5e31a42df85c50eda16f462f8c6b0f5b10143cdc0a9189a01f40e6877581da4714396476d8b7a317c6358405015231340e6807d00ba47140768031005e05dc17483c318ae526c124821f20521d54062876f0f9605e426a91c907d231841b48bc30766414c63345d786da315a2decc690bae171c2de8031003a008c014802f18c633e47844767855e0ad462b8c55293609446ee460f81523134011802902ee183a2ebc0310bae0ef2307d0c901d2316c82582ed18a5175e2058c628b933efc34e43c3855a00bca4641cf85d2093207ec7750f720bb484440a9a38a03b401880fb01fa313c03e80a9039e0f0c63582b10576315c629949b00be17242eb8c5f295a319c3078c6117860ffc7e445d781520f0c63582b118ae0aec62985d700be03ec62782b718aa085ca4d81cf00fa47140768c59029a2e4c5de814900ea314439b873d0e7e1e6c3b6880b0f0e1ec416581f504ba05e41fe8bc68baf09443d645c9878631ac07e85c118d10f0e0e780a901f6313c03e80fd238a0f0c62b82ad0b92175ca2e8b9318d21d9c79e8c5e8ecf314c02f8405205203446318f1f18a1175e2e480a90786315c1568c5300be03ec62781cf00fa47149dc902928ba3164a318b928b9303ec62780a90786315c1558c55055a314c10b81cf018a471407680310f3a1dbc12e81790bf217ec26a83e918c10f0e1e18c53005e03f46348c5905f609342e493ca87875194a4d80a90786319c20385d7172602c47ed45d7839e017c07d8c4f00fa47143a98fb50bae317ca0980188baf02a4062803102660eea1e1c0310786101463185d718bd0f0ea4d81cf00be03ec627807d238a3fa405480c500620f0c62f906128a50f0e24a83ba839f02a406280b101f6313c07e91c50062008c014809f03a207140e78c6718a2316c796815f176a0ae46358b9318ae314c12883c318be23eca3c8db918c50f0e24a83c31e7a31a2054c029004605dc3d780c7296a4ec462f94b118d600c4054840718ce318c2ebc4951e1102a607d8c4f038a1ebc9d88c5f006202a42d783bc8153175c629805f01f6313c03e91c50052008c0bb87af018e032405487672762317c7a68c61290603f407680311bba31540bc84d507d21854359849918d2171c1e153b1a96231aca4180290046) (ReplayFast.packedGroup 6 0x35c7f64273818a31a416e869118c509be9088fa30bca4eda110c0c518d209bc16e8d3b0d120882137c28f018a31a4384868f05c208868748c58839f08841254179843246120afc1cb18a104c6128949b1fa103fe1cf8c6081fb31340e99044817b0e7c876892306f617c43438616815b0f241e58c5f1e1e317204fc0bd01c62e4c04f8c5718d2103c33f8c59015a03f462982510532526c09885af0b86317c07f8c650dde17dc0af8725078e16ac62e415f8f06319c00881ce81ff31a42e18c5f0b5e02f40718b93013e315c207867f18b202b407e8c5304a20a64628949b0c8a2e0407f80750f1e225439f8787014a1ec40af4131817a31a4207867f20f503f605885c50cd502f62078c6902ee04c404f8c57053231a405e8c59015a3144a4d867f081e05e463286ef085617d42ad85af0b86319c62f8783039603f423b81cf82a231320bccc6918b2027c62b80bd210e2e4c0568c512936103c25380ff00ea1cf439f87870f6205e45d3840f02ee070e80180c682bf0b1c16581f503e218bc197815e82f3526c3228b81057a0adc62d8c55039241f442f827304de07d40afc54b245102f62078177017a314c12881c2815b103c0bb815f01ce2e4c05682510263314c05ec2bb0b8a4a5a056c17918ca526c33f840f015a04c462a8737017a314c054c2bb015105e6073867f081e41da098c15f1726103c03a80ff87960f2462e8c5f0b8614fa05ecfcb245e3eb42d78149189a0bb462d82bd0cce17e47fc40ad82be2e4c073867f081e05dc04382b727ce41940348017189a317c0b18c6508ea01d482b939118c2221430985af25122242054c5c5241902861b785e0813f31a433f840f01d2109a014c16318b1008e0e591fe803303a47fe401198a22e4c008801918ae1a1405e80ad07f60b741478f1508510046801817700220ac482f401981420294005817700ce01a46298c5f106a33cc12883fd002e0ba462d8c6100ea2e5439e80190f0e467c62781f50a8e00a2008cc511726315c00880a1014a0fec0bb802318a602a4174809f0a8e156c8a0812b03ea19ac00187850baa171439d8c5f27a2445204fc2e918a22e4c00880a507f605dc2a18541013e11bc26a919f189e0b2409740a997260044463409f87f605dc2a1855118c20ff462f85d528ae092a011c011014202940538177106a33cc62c82e918b62e541a58023233e313c0148547228207d485a87870b5e4f62014c0a507f6150c441846f09aa0b2441f402387f605dc063800b003231841fe8c5f0046150c441848d0926138c87d86b30e12181c95a4023a2824ca485a890521f500662a893290351004615d82bd18a633cc62d400b806216f462f8019189e002c1fd840307fa03fc633400b8032313c0548c4d238a03b4011802902ee002c6338337013e004463581cf0836031c63191c120ce314411d8c5681ff05e463040118016319c04f8019189e008c0088c5720ce318a008c5bd18be03fc62985b10016319c04f8011066e02a462691c5004600a4a3280fd038e0e8c628409f866e03fc62985bd18be02a462691c505de027c1b68c6b0b62003462d82af056a315c62a9465245e318c3c987cb240a516c6308f0b18b9027e062833701fe314c0058c670b7a317c0548c4d01da027ca4d8c6318ae183c15882ab026231ac62a87690b6240821b6c33701fe314c0548c4d238a03b415e82b718b631540e982ed20b10bbe19b80ff18a6002c6338019189e02a462691c501da13b4630808105de0db463582bd18b6074c821436d85de0064627800b18ce13b463084d5066e03fc62985bd18be02a462691c50b6200348268c5b0bf60ad462a42ef818a0cdc0058c6701523134076809f2936318c62b860f05620aac0988c6b18aa1d8c3e882ee866f03fc629800b18ce16f462f80a9189a05dc237847518ca0cdca4d801118c6315c062855b0c1e0ac4155853d18d631542d8869d260a0bba19bc5bd18be02a4626847518ca11bc0058c67004600a419b81c718a20db41d1d12918c50db60628bb2866f03fc62985bd18be0e8c62d8337055e0ad415e8c5718aa31ac03f82170b62519495f433788de0db40548c4d01fe314c19b8c5905d20e8c62d85bd18be11d4632805d238a05dc7f4873b078617242eb82510f59172607f8c530032313c8e28ddd293d0f0e11c83a900ea522a19bc46f066d0e8e0548c4d08de03fc62982ed066f0cdc0548c4d238a03b4396836d8016319c00c8c4f004600a40bb808118c2104c2769235018d0cde0058c670032313c0bb80c5066e020463084ed0a890cde0548775189903fe07f800b18ce0acc62a82bb18d601fc8e282ad18ae526c0548c4d00ba0ae462d81d30eaa1f5417780c501da05dc829874e85df006462785bd18be1354276885b18c103fe00c8c4f01fe00bc124824b22ce16fc634424d882605e627683e08023008c01481770192031c2068c62801700bc0058c5300220ae4a46800b18a6004415c80a9189a07542de8c5f08ee006462791c501da05e47f8807f293d05e6017824c8023002c629802f18b600440bc949b18ae0ab4126c2ef0b5e092a0bccc5b0b7a317c07680a9189a00440ea8477238a3fc40e794988023002c62983c318ae526c17480a9189a07542de851f0032313c07f802f049a09246738010801702a4626800b05da0db462d400b82f2)) (q (ReplayFast.packedGroup 6 0x318a000c0070006470400040038022315ca308b9304a2002c6294001800a5184008800701d600346308c51001e317c0008c4d1726002c62980030e6e1d847e58f31073e11bc2d7947d107d00360008c4d28c210041ff800c800731440058c5300023134a308b930022001c0758c57000a003c62f80c900de027c0018c5d1e1e19942d7846f27b23d0441f400b80160012008c005001e317c00380b3016205dca528c6b18d2170c3408f1a801f0004626800728c210142018c6323820036635801118cd002e10c80070162092c63492b70b8a525462f400580160014a3f8c52800b002c0008c4d000e446400281c7296900160078c57001a00046268007019202cca308b9300b6202c7f48fa91b221cdc3c6800508de01d411f83a90b5e0f0462f400f8ece001a006c00728c200345c9400b800e002c00a94611726003c12880ad0432314a007c007019251845c98001189a316c0e9800f25de314a007c015001d02fe0588248813f51845c9803d013d02b600380b128c22e4c128824918a5027e00380c928c201bc5c9401598b60054629809f00fa313c0408c6100fe315400380b318d248542df86d90d6613bc1fa409f85d2001c06494611726016c63191c101d231448908c56802b00046268c5b03a6001c064946117264bbc006c25100171d9c62b4001800e1d9c000800b18be12246328c57013e314c14c94611726094400380c9002a318c00680ad0f0e16bc3c74015a8c22e4c62b809f18a604c43c28c63001b00040058c5f092a319c2448c65000e03240738c51039615240fa400b98ae027c629829928c22e4c128800108de02fc39b87c11f96002c00682fd047e00541d7400da8c20034003400b817e1cdc62b809f18a60a64000846f28c22e4c1e48c6318ca0bf4242800b18cd02fea308b9318ae027c6298251000e03248308074813f000409c800f800e02c4463400b88061f0400380c928c22e4c02d83b3001e47040af880a8003002c0bb813f28e2000462f809f05fa318a04fc09f18ae0a64a308b9304a2000462f800b02ee04fc11e800701924184392409f801605dc09f809f2912316a04fc0070002317c0058177027e08f417480b30162027c62980bf0b6251ec63540bf800e0324a308b9301ca31440e4805b22363174634874904e6315204fc00b02ee51a409f4001a09e002c0bb813f047a0ba400380c9016651845c98c63238203a4628817118ae0bec17b82ff18a6316c5028251053207242d78000805312c425b8a7c801b51d4075400798c6027c0038c5f081600342d793e301fe31a4213909f0d0e00a463381cb1e2e3142014c4950ac24bf2006c00d18c231ac0038c5f081605dc03480ff01fa468c62a85fb0386314c01480bf053251845c98251245e1e4c3dd90510ca503fe0068c61010203fc05f81c318a60a64a4d800d18c20204a308b9300b600a40038c5f04a216bc7878fcd18b903fe01480bf0386314c14c946117260944a4d805b10d503f662d840b02ee074c0eb81c9189a319c62884950ac2150a006c00718be0e7c2d78c6b01fa316c0038c5f1e6200a405f949b0386314c14c846f001a517c62640fd800e317c1bb840b005201a4a308b93017e070c6298251293605dc8d18c551e120e7c2d782a1245e521c62e8fcb007a1cdc9c383cb18ca1224a028c4d03aa319a014c00718be318c0a5802918d6100407f402982ee001c62f8069029631ac2008c611fb20fec05f81c318a60a64a4d94611726094401480fd18b6468c1db8f308297052c63380bf0386314c14c949b28c22e4c128802901fa316c0038c5f00d24a720a5c0bf0386314c14c949b28c22e4c128802901fa316c0038c5f00d205dc20383ff18c631ac63082bd1fb100a60038c5f001605dc11e813f092a319c20382c918c5001e0058177000e029416382ef08de08f409f40078386314c63182fd017e0a64a308b9304a2526c00581770e4a0f246328337000e0ba40148c4d027e12140a5815f18cd00a619b9461172602fc0e18c5304a20a6463182fd29361c941e48c65038e00a462840078386314c63182fd28c22e4c05f8251053209047e587370f261f2c19b949b0e4a0f24632806f000e219c1d98c5108de052c62681d518ce10345d943378386314c63182fd017e0a64a308b9304a2526c0058177058e0bbc237813f05d2000217ec5b105910bbe17e840305de319a17ecc63017e070c629829929360d4c16442ef98c61034a308b9305de51e421242ef98c602fc0e18c53053251845c98251293623ec16442c798c60b1c164c09f18d50b1ea308b93017e070c6298c4d18c60a64128949b02ee23ec2028353079211bc23b8c6518ce156c86a42b389c606220e1c1c305720acc19342a1884e333c94441c380ce02fca4d94611726016c0bb8c631fb2318404081c318be0ff41b48c69013e3164635920d0ee6231c17d82fd053a16bc2df8c5b189a1acc0e98fe91fca0eb41d9885707920f1c2378c6718ca3174a3c86ef08b1070e631806702ee102c0e140bf98c6315c6348bbb18d202fc8698c6284e70a843c6869c84430aaca4740bf98be31a40628221017e40d463140bf84e6314c6319461172651b462880d107f6031405f80b900b6002c0bb809f20be10247dd8c6b18ce31840e580811fd23f9490291f528dd09ce13982d318c63e8c00581770846) (q (ReplayFast.packedGroup 6 0x18c1b483e91a26345668a82971a35344e02482191f9202fa1f4c07705520a8c14e8d1327ca379a1b4c0a701460ba423a812f0ed61f2c1d9836306d23eec1f48ec5054637ea6f4cdf91c5e0a8c6f44df9852e0a746fc4f439d1a1aca631c1d508ee3d0c6314c7380f602046394fdf80fa3f7a77cc0890d660df478d44e989d2104c1fa4e8d810a3be47dd83529afb3f9c7464ca19afa32840c78d529fd348d42b94fe7995e0fac7534fdda6221fd27eac6b70d722caa644c07f00f6020464447f58fea4caa7e8c061080a3f9a7e6c15b02ca0b9a7e5c6d91f793f260a1901a9f7f022469c879a9f771acc6a5c449088e00d269cc37d22fd31b66368d389a1704a40e38d0b03aa352a7dac219112b4d1444a4fad8db208642ec85930f353e6618e83589f171014a4b812e9f0f106c2a24f798db20c0c44a4f6d801a10548ac4f6988421a6a131c63b0b32098c30c4f6184ca41c27abcbb50aed3d362398b809e3f41b41b0820d001534360e581d51a1902fe05f8f209e37018c02393189e23143c28589569df7143c4af4ed79cfa4e5c6d94e978a163da20edc0c1015e079c0ed90e3161937ce359845b217137c602b821900ce021c1739185022a42e26eec07f052e3fa263cc0d1019631e26cac6310c6a287a3e6ced7143e18a45bb43cd89563d5c3e683cc9b1f16f42f14b598d6e2d62660ccc1109910ae207842a9ae3037c7ed4d318c4e2cc2675c13d02011d963c287651701339e06590a28ef310e43bc4cc18fca2eda2e4cecb100a1ae41c384b50b92154c0cb927898d73bc48fd4c69a3361434282894a98cf2a143268a8698cb33ac55548698a3e21a208fc10f023e00d25c9c1c51725216e318885a8ffb039c3fe47938d8a1e4a473c4ab11cd116601e845886ab07ac1aa4c638806524a630c4ff22f1317e31193ee98bb14049f84c5b80fe4fea62cc6372741276e01789da8f5f03a43d7483f8e3620fa42cc72110b1315e1438f8698ab01248314c538bd24e8a002c0e9000931460698d70989f032c9e34c4d88e24af261dc51322c107660d381d8986b18e486b4c178c6e4fa25f8c43927e515ae10d856a97b718945f847138c4a1c4a5e3c62519812b963128ae4978718c481f49db803a276a5dec11b26392ed62889100976718dc9224ba78c4a37c2570c4ff24412b5656a852715c123be30b861d083223ba11fc4ed047d2e560298f8a97270334a194b81839a4f525bdc27127ad0ace0f191a2835f079407b81af05652dd6357830c96af2d5c61d83c9078a30825abceaf1d1a0f2c616434b8d5a0d2a59dcc0f210e39aa58dc36f07352876283838d096e45c2403c12102ed1db625d937f100a201c408884f1b1e4a12260c4c10eda3e6243dc52710f5281631f90f493e71b3c1d4857f047216da4dec6d11a5e4b1c489c2bb118d244636084b70a0a3d6247dcd950dde35ea473c505212d225690a83268ce318b433848918d7245da442ceef027d220e3908519122645ba43cc4cd1ef121ae8ea86e290cf14647b0485f8c963bd242dc50b21b9216628c941690af12e496f483f8da23db240fc32f0c5e1ca23fec40f00151fee26384a28fa308e46e647c9887644dc84841c38e3e070a13cc62f04f11f16311929a8f7737cc65282711c251ee63dc8b7d0c9a2dfa3dcc6490c962dea3d8c07b00b6032c97d47af881e528a3d6c6250c6627aa3cdc31327664ea23c9c58324cd1e3e197808d0a1e3bec14042fb858a0bea3c6c51503023f823c1c63528390ade30e8617056e19aa24ec43b247212fc297910706e24a2424e81410ae50c2e2c4915c839f0c2c18682b9039d1dd610f8327065a0ae40f183448edb10e48cc846500aa0e6c1b7814509411d663b684b70eb21dd42a38a1c8eeb12a44f98f7113b91db63ac89f08ed34da45ba4767843e3e9419347598a8e12d425d84af143a280c7b889de8eab30d417347518afa1a84923861886370c6c264921e8e9f12c448847498952005239fd08521591c961c6838915a11a3e38f87a48d0f10c436091948c1f183c7884667838e07ca307c5150a32220a2ebc71b0ff5175619789e48b931ae474b45bda1e60eea29fc9bd0a7e0e1c4d7411182460444355454b80aa42e229fc38d1379036606c809a8a7b19245f244e388120f8222cc3cb271e3fcc88a442981e21d621e1c1bd009a06ea1dbc053009e06fa1d6c05b04a20a647d443a38ea24d0c193436da2fe305a1a9c0f70311076607b81d903110d2e87983be868f11242238f04866f1c743d242ff8c7e436217ec02f003a08c217dc62f0c961d5c45642f7826a34c2177c71f0c7e0b4c34f42df8cb242fa164c38d04690b1e189918a8563143c316872885430c4c7cb42738b124c2a121c31106b60d74909830884832cec2938b56847f079458d423da66a18620e9d0170b06207a0e1c2d306b505e6033817882ef130c8cc415f865e18d47ea414b865e18d4046850f1fb904c6322938a81ff10dc8ed40fd865a0c9c0b987fc815b1abc09393eb0706168204fc4ad002901d61328cce802b10c41c6850b08a1004692088e6801f00740888fe0801b18ec132861c80170af48fb40078e0a0702002c2b10d0a0b7a001c44d0cd6105430e40018002000c6298299054e0a9414f8c5718d6316c62a8c6918b20d1c340828305b5000e0008007015605dca3f8c5b0486) (ReplayFast.packedGroup 6 0x2572471d0830d46486211ac50b071a1dac35086a3221208d246ec6330c4a27f2469c02f15d12286316863115f5112e28a844a8e874e9409387428897005c0c088a122da048c22548af95a60e3457e48a183020edc8ce8fe0911f005c8424869898646f23a7c22905e91b961c68a6a826309640984579824246f217ac017237645b41308d4a82cf0bd410f40bb802e048c99c40678dc2474c3384017915e005c18f806680d30f1c6de4067802e318c4578f71002e15e49bd88dc80cb10c44484063863a1c849274017911e37bc00b8c87115e08444698c7102cd005e64388af00ca018c46e801708de02ec269874f11a6213428284310fca114c081831d02d9005e9c08c87115e01a40338065002e4a4437288a1062e31245ba91ad066621a2372c8dd252222bc18e86e510961ecc4298821109a1f9436188d30a0a4014229842f0d4a1aa4471851f1eb1238e361801700d2019c03284a50dae238c11c8b2705e236c2643cf75115d31ee11c83f28e171e9401f42f18e160bc2638c31d115d31b61e38d88914b0e2c2bf8ccb1ada2292631c4d1115e0194031821102dd315628883369677144c8c94a1d8e3a492a487c4d507c123f631688d78d86404243fc50f185d1dce370885b10991dae3188a1c8e87157496646879c8e348a0b3c1670206005c032806302de046425384c710fe235c28686868e5b14349b745cfa8120c9a2e2c5170ae115be090927088b7081c98a444b9a960fa6134832c8767015497f43699e3a4562161cc3f26fa3aca0b0c51b08d9037e06f8161009611b2160d31f08b62e520c6c0471e4100060008191031e3312000c001031a31ea154c5fb1c1105660428c8c829f144428b844a829b134c095c8db1ce902fe20893ff1e61029e02482191e4202fc058920d014e1b64055806321e61e6a053c219009202fc79080b1241a038c05385c502560c4c173815b1d9d04be61a94088257012479080a7016248342e785c5043202fc6b884a70db2038c055806306263eec3fa86b31e520aa2053c219009202fc79080b1241a1b6407180ab1ae2243c0318fad0b7e029c161812f1a2604ac05584a71fba1b642d782e9016602bc0a68d091b0a0f1463181591b25053605584a71fba1b6417480c9016602bc0a7814d02b3150c77782c0829b129c2b9814d08e2100c56b88fd078a31c4696414f85d2151c2a48543029b34fc76a8cb908ea101403d8c708257018c0248219017e3c84055812f094e344c7ee80e3016602bc6b88d890256151c2a485431d6104ae0248f2101c63ad46b88d8900c602ac10c80bf025e344c69984a71fba0ba406480b3015e053420384011d623a9c2a284ed025603cc6ad414d80c6012479080b1241a02ac10c80bf1f5a344c0718d331ae236240e3890f195e01ec02e80a70b7e1b6417480c910161cb47ef878101de356c0f98ced031605647a1412f825e053c0248f210162483403180ab043202fc7d685bf05d2038c03b8d71121e389c6578eaf1b12056c676874304da09c40a68df6825f012410c80bf06260124790890f01c632740248f210162483403180ab043202fc7d68d710192038c17486d90b7e029c0a7836900f604bc6628d9701de101439681d51b263eec3fa9234825f01ec10c8049017e0ba479080e3019201dc0e3812f1c72336420290e4825f01ec6b88219009202fc1748f2101c6032448783b3080a04bc1368271029a37f21d9c1c70e5a03bc670436980d605640ad8b3a858716ac6f9901a829f053c6898049043202fc80d81591a45029e03b80a71bd2012479080b1241a018c0558219017e3eb42df814d01c6243c11582191bd21b6480d82e51be23efc6be42c1894e02ac7dd86b30fea0aa67738fe911b5029e0248f210162483403180ab043202fc7d685bf014e3154154814d27160da41f442a980c6012410c8f210162483405580bf1f5a16fc0538c550b56458c07180771ae205349c5836905520a8c14e8dea85530ba44878c870552056c9cd8e3905820b0c4d242a99c7e0a5c6ff414d80923c8410c80bf06263154058920d0db20b9c2b78ef91245029e03180491e4202c490680ab043202fc2d7814d0552029c0248219017e406c0ac815b1ced04be7688d97197a056c3a18cfc814f029c05182e908ea04bc3b587cb07660d8c3cd42a9829a018c0248f21016248340558219017e3eb464580a30db216bc17480e300ee0aa414e8c6d08ea3e2c1e28e171c3e1dcc2d58df098db0a740248f2101c601dc71a814f8092086464b80be829b01dc0a682a9053a31b466893e5029e3862668c049043202fc03b8d19192f056c80d4c6d829a0a74154806300923c84058920d0156086405f8fad0b7e1b6407180771ae2243c2538c9718da345a64bc29d0552012479080e300ee4f9470b414d80ee325c68d814d1c25325e14d8c9719a24f940a68e4a99a3012479080b1241a018c0558219017e3eb42df86d901c635c44878d2b18db1dcc359816b1e363be41b98c6c992f053c0b28d28991709b40248f210162483410c80bf05d201dc6b8890f281a0da464383e987d234540a6814f1ced321e64582a3053a35946438ded0e86056c6684c8b992e0a5c6ff8c8b1ad2056c3a18cd2992f38fc64b8d7502b61d0c66e4d1580ee0fa468a436980923c84058920d0b7e086405f86d90b5e038c05980ab00ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c525504383d6079c251493f8a1e24fa7b3c50b1ecd40fe48889468f5b1eb485d8ab2a06b0cf4193493f8a0e24fa810c50712fd24ee285850f12754016287894ca003290c31489d49ffb21b440d913e9ff70e0c2344ff9957218a44f44ff78a2e201a4ffc2271919258e4ff832f12c53fd631a862713f927e646e89f90c522be27f9c51708b93fc606e8fc482ef047c0bb4fe7865e279a7efcfdf160a18a44ff4fdf8c4618bc4fe4a498a0229227eec3271ea2078c8574fd9865e262a7ebc6971f461a5433285dc9fa7030419e92ba9f7f18fc14984631f892c3e25984b9161d3eee38e943e9f5b2a0c25c8a729f3b082c01f4d09863a0cf468a820d1a113e2e32d83b90bb93d7e38f835b06ba07f465e415d82ae05741ae4d318c5a34c27a1c04f00a607023fdc589258e0dbc929413982721fea76ac4451da93cbe19c83589e5b18d44f64f2982ae15c2791d3bf02e13c7e1ae857519a215ea78dd003195d3c1e80187fc8ebb102c207875c88574554215441f8842107c86f423da42a08f25ffc26b05562ffa782c9e3065e252277dc6572565092e125933523993be636c865d048e176a014c029151e12b45404ee7943612dc96e4ed58db64d42499c63512653b467e282929d8b32bc2c68d16938f3df44e347fd844e1e6a177d37105de1ff40e1416b80660084118404782d605bc0238f0c921b02bc4864eb586820d0c0634df38e3a1c1c2ab86949abf189c3188af899a7012c0b44c63a46a1514669944c95b3031c06b842119c92b2e56c84ad1595317e05d81c097e31c7438385650d292c0638e87b5084252749f047798e0e1c1434b44bf97e212fc1cd877895f70ce46af8fec9223149c488478f8c6a1e3a574c33906b9044e089803495c7352c1b64ac990c2406a4d7c72104224e62470c4431b251d0e29188e113e90a0614086bd0e8626bc8a38b04935f1d0c4d7475186661d42520cae91592255a43fc50f0a02256a3a1c74310fe108c2fb895f863a39ba43fc87f0e861c8418e80631c6a084417e941f06660cf419d82dd176a3a040748f9c91430f7c006487fa0122134408828112be21fc9898b0490ff21fc4af89632012213435a8a41114250a2520c95f05021bf475a909d1601257e4af89af8e860a0480488530e6218ac5208f75135d29063158cee935f21344088ec492bf1d0c1409009109a20444258ef11eea099431d8eb5064e0ccc648875105922b32300c6490ce10d2668a83268503402442687a714822bec3a18ed50c02318c4fc8c2f09f6257c77d812705ce26bc16282790502096404583488c03212c778884d15f62b8c6f9860112bf2b2c0828ecb12bd2b8e1328eb5064e4bcc57b460190963bc44268fb10d7a3b4457b8eb515f2192440692ed0666147c193825918be18042be83cf289630ec56c852b15c53b563a18ed513f20cbc082895e9dab1bf480488530e622bec7688af71d6a33bc57c4eb584ca3ad49c24ed190963bc44268fb1192244fc199915315f13ad6322874b064d387e1c6912490ff04143a1c743144e1b0c5398a790c56250c70f8c7110fd387e804884d1f62387c199832704b2099429e8a769c3f40244258ef11dea3244406864514ea4e1453b474394e6400c75a851503021d0c70f4eb59d6a049c5398a270d864024426881114f229bc315941b23d63c041c18a750afa0584a258a6d099a469407f4eb594e64024426881114f229ac3158eb49d5f08a47574ec5959e3ad61c685a09d5f46740be8c8a9c3f45cc74690f111ca387c0f5844b120d1d0e21d88e10e8643c45b04e8d830245cc3a781eb11c9399e25f877895932ba42848ac89c970cbc8874ad787be185a56acad50a4614ac56b4e47843e38c271fc721200138e632292ce9c6b1c849284e1f91b6046410281ba9c3349744364883841648cc441885898c7318c9e28afa9c2f0e5c1c04c499892448a6ffc6b71fe9281687988628e1728143854dfd8a124042385c51b0e1537ee1608f509bf30c4c7b94be5901e206c5f24df78a1e141c4ae446b88d610fc21e8229044600d26f9cc870c462be2610c0b11e4523c64788c209be3327473383eb1ca137be7d7857a9bdb049c0b087bd00ae4a2a6f5d0fb2571363e3588d8e9bd3078c95842c185fa062206dc6c12021026e06d809a802f005c1604159802e05626f3c0171d19376600b8fba9a97005c6a547f5802e1fd26dec0171f7d365e00b8f1e972b005c5ca411f802e047a477c01711dd1ff600b87fc8567005c159479b802e1e6a441c01711051cfe00b873e84e7005c1394347802e0d1a355c0170d55364e00b91e48223005c088436d802e0db216fc01705bd35f600b8fd89aeb005c8c24a19802e286200cc0170031002e00b800a9adb005ca134cdb802e336a67cc01719f135a600b935c9acb005c7eb4d3f802e4eb2695c0172751348e00b92e69a37005c94f41f7802e07da68cc017267d345e00b930a9a2b005c8654d13802e3762684c01723d133f600b928299db005c7e94ce1802e468a66ec01723ad336600b915e99a7005c7964cd1802e4322662c01720cd32f600b8f5e9973005c7974861802e2182657c0171e09325e00b8f06818f005c0634035802e00d2646c0171dcd322e4479158990f18943158b0498e3250c19789dc98c718cc31589fe98933cc42f1409f813e29b2574c50d0a0a) (ReplayFast.packedGroup 6 0x2a743af92d7214a2eda484c6272431239e1028119223a06ec8a79410808b081428c8119223a01140dd485b840a046488e822b045e1ffe04c80b122a245f419347bd9a4637a401a465d9a962d820b0c5170242081495381608b6f13346f64045808a4b12233d22d121110fe58a84b315a109266058c150bf62fb20cacb0f1595027e08d900310b6047a033c6c300ce027c0ca8249087e1b8c42687e5045644043ff84670b6e3b2c9748c708b6f2a244ef942f1331119e4a99119125910fe266851702421ef4678843f1e350bae5448a85166e2662124c8e7013e065431e871d00ce0bac8b185e51fae089c115865d04d609243fd85d31fb90bae3618b0b0dc2214c410884d08ce08ac17589e10c521ffa175c6c30dc2212c3f68853104216dc2868c65243231c41758a6498cb18a47fc82eb13b9239e0ca863d2886027a396c3d507ed037e28b84cd08da1cb406f8f2288cf24b43c9894e832b462454881951506019c4a6850d0d8612b4370884d0fca511c4298731013e1ad487a84670c022ad2233c94d22422a740c9c7f32856064c96b4195813e019c26681210a2e119c236856f0d860e0c21786b50dc64494426894d210a2a743f987d92856189c1ea81951ded1cb626687bd02e205b421f81ff027d027e77080670d861ad4370884d10a6212c42a88210fda027c6328c691eb2438c47390110c52440449889df13ba1cb4175838322c63fe2473d0a3217e239c6384f598456027a2dbca6b150a16dc4cc4c65824244f4313822b0fe61ad48719097045642fc8018f5102e6407c7828513030e33c4657409f8d863b8484486e1109a204404f8a6d15222efc53e409f80ce422463486c31dc2027c84b8c650a4e3d6204fc6c31dc21b8404f884ca1131b0c0338f35a1123b845478a6d1522251c3128f3524bd422609090891dc244dc8a0508995362cec1c19125211145063139096a26f1b8442a88091e6a44d45534f358dfa3cd242dc26109bf0cb49ef835280cf1b0c033885b2196046410284df0c4e4b3458593412431058628c8205099a058494c8cd2a1ef450454144df80ce081436186df0dc6216c86584df1616009c08c822b21ee2a5c4f0942f133543de37f884d0fca45ac96680ff2595137e86586c30dc621343f987a70dfe1bf428c82050dbe29f40138a89023207040dd808b02e608ac4ef92cd0f9e29fc435827b086e17ec26f50cb8a32081408d84cd037605848a78395253243da04fcb0b0fca027c865485b80ce146410286c30dc621348ac81190376019c40887f3226e216c25688751521216e42d81730fe610c447b8ef703022a728acc0670d861b8c42688110fe644dc8c48a82a26f1464102887902361334938842f037605840b98383173e3bdc54e485b90b62a42033c067225f08ac01f406780ce44bc89b50cb95062a449748a72813f1f9440891412196027a8a0d2ad14d544de361802915021dcc553512f80ce00a48948a8312222a4242dc85b14f9019e7708067225e046c28d8cf10d86189c90c91a5245a276a897c6c30dc22134408912f26262a9a897c0672252470c54840678d861b7c8979137004e2ab43248066a26f44a4553512fa25e1b0c3708855101244a454891358a4e4dfa897c6c30dc22154404884d0fb21bfc37e851b02364ccc0f781c101160fe41c18926a2531b0c77f51218a22117288cd42f1261443e2c4944aa2130b144f0479384721e4a2dbc58304720ea42db4de982fa37a447251018c52188c4f650fb889a39da87acfe70f5a3b2c4a650e9a27e299283bc3c71825238e1c388e2963b4d9458e42eb88621b0c17548458c4e235a3ffd0bb20ed0bae2c18845075216dc17587fea1cb143c9b2893ca1c727844a38a8f21bb18a4a0e42818dbe0a02757d0031d5d112e92d844a8e9f496c3a74235896e08d27b4c71d1ed12dee0658b7a84df0b4c1374927a47a249a433c72110cd436628a91b298e701f46394fd58d6a3f527d4c6b70e51130602d8fa8875b1b4c26041d381a60eb20afc64d03a504b6287815e81e703cc0964d3fa00634fa4dec5e71379435e06a947695eb140457a4d6da55635b241dc6311075295e2838a56a1a70cbc50450cb8dfe4fd4351910ca19324dc19789d2a17f17544a550bb93c20cbc4a350af92d6511c4b950a393be0cbc4a250a193d60cbc4a85097a432235c76f49af8dbe26bc46d5073a0e611046c9508b964614244b549af935e4b82844c94d0a122a9a4a0c9410a06297a842c94d0a062a7283ec50714c541ee324883910da4dac339507794fa3b2c4a349798a1e14044bc50218a1e4082838c6b50e52404440986a10d821b0c2ce8a5888cb1194236843d023d414e07f833322e629fa71fcd151c7d0bd628a92cd236607bc049854f0a3e0bd24ffc6ff225d249e09393eb045e27fa48dc92722b6246a80ac16f20be42820cac19507ed292e3909014948f291c8298a4a948f12dc2588a46a0cf143c285896aa0cb08440b850618c4e2d3a82fc17101ea05ba82ec40f0cd141660f18f1ca0af0c9c9ef8344a0ab05f401a5053895a295a828c1890651060e92088e4827721841734101888a04ec0c18100a09f0d4c7a8504d925e02344c74b41954e141454142418482148c5a0504b886648c27f3cfe712993f667ec892c94cb253c19789e8949f299425b8a4e93b7276c65750458a0e)) (q (ReplayFast.packedGroup 6 0x20dc7788fff162649fc5a443cd8dd61c6c2f38807079a2c145218aff13663dfc11c815d06660fca403c31d2736089c0a3815d268a0c321e6c5e709a21ffc7b8880712e625ac1e68984900f0c74173871b02ba0c740ab8361055e056c08e8f710bce1bac2d585a3044e08ac7f186b305ba2ec464e80ab015e02cc8db8c0d11f6063c6ec8eeb07820f1c6ad47ad85120cb23b5c38b08460e5c728475f8d721edc40a838b0b3a1a9484140df95821d7c53b832101be2aac25a8f73150d037e19087191dde247c54a84ab150e048406f475f8ebe1c6419084d10dea1b4455f90fa8ebf29dc55589510a12108c3af832105ce39ac73781210992179c5438a9515720f361c383a907991d7e53b8ab307120c841738e5102420e5a37dd0ab0dc519769078faf1fd116de2db8a82893b127473345b7895a2a42198ccd9078501161c68a80808701140218a3481e31af4a0d40678d8212c4370806710a9010e2db804500860cc4078885b127516de02286270b6e19748648c2e8cbb08ac07845b781e2216c021433181e2010c02283310ebe15bc3138c2f0a1e140449e43319ef6432a078c045008603c42db893b0232010c102804501e216dc96683308b6f13ec37d86ff0d6a13342b7812108da0e0c2db8941173e204c87243318a162922078c331008a28c435e86e3224a2134408838d01e10cc60218045099a145c090846d07063fdc31390710b6e4324801833081e34c4c5264043808a010c07884fb208a24fc32e846702361eb2078c0f100860114897875f84564322021c0450086411449f8f7b0236295c360865d237a2cec2538383230641f232ec50714b9010e0228043145e28c411a8a288087010c02281210cba130c234838314621af4892465da52a3cd2078c627185d010e01f80450c4e03c48018229044619748788d1b00622384021876b213a293a021c6e7109a20443f287f300851976801818b0cba1d7a3b5d0cf1499010e0c5804500851d7e52386e7109a20443f287f300874c4c526804314bd03c608c923d0a3611ac1c18f7b008a1af4371912510aa3b7c52c8a6300cf202489a404581e21d7c02280670d861ad4371884f0ed6419c2b789788ed70464102876b259a1bec37f850b163913665048a0f25d227f2078c06701e227ac31a84d9214230ba26cc4d90ebd1dae91c90ca8ebf019c3af90210ed51ffe84585050a1a25fa3b5c75f00ce03c44f586350ed51eb667889da8ed7428446b44d981e213623afc0f1007d01160338ab301e21eb403380f10d861dac0228a870a16136485086e3109e3ea2022c06701e21b0c266856f1fee01140ba875e8ed71b0c5558507007e1d7e850901085d7021c04192248327061c19640f18456019c559863105d603c47fb8193150d1b9640887e50b3a1a9422a40f185d6019c55988cd0d862a5407883318a2e0484235935b087a08a41cd42eb80ce2acc31886c315561dac54382eb152a130c09084690706479a175c0670d862aac31884b10dc2213440885a1071229da0c9c38d1b8204269b0884c81e32a1c256877280cf019c07882eb021213640c98a210d864044372806701e2042426c8ff70662428a372c2eb0ebe019c078810909b2064c5108ff70d86404478283d50dc91d7e033844101e214bc26391071d42361c08484d905d6064c51086c3202220cc92a8a648dcb428c4198fe7071a49d226cc2050232447402787fe871f1b5c8b1858906ea015c1138cf885d7019c078810905d60e3c7fb8f6710890e3e07880671fee042417586c32146387c7f38331918a12e463842eb8e3a131c1028519023215ec9fb911c83273fdc7b341098456064c08488451ece03c403381090326189c36182eb0dc6189c19842eb8a320814263871d0aea14bc9a088d6832708ac26c810901e2019c361838f0dc621341758192871f136408480f10d86448469e8193902243dc43a881121ee1ad44a68fad03262a72175c84d10220e3c42988211f62131c883852f08820f3c7508d87173a0bac43a8ab089b308ac07884630dfa04246e08331909a2044198838f951221d455a433190a61cc467742f587121b920bac50f0a022522084c0f11fee019a078c06705ea03c4084817506623b9c4b488d686630cc425d8a1b11ae13ec4034331900e13ec7fa88d682eb42fc25d8c70821300fc078c2f500ce1b0c078918904565162078c4a7024211a41c1886904561b8c892884f154e2a3454e404388662edc08492d707aa136402180f103a205d217ac0670d860bd41988627071e44f43af9219118b189c36190a30dc2213442587f31f623bc4801822f1ea205cc96b8f050882061c6c990e88ebf0e3c89e83310c4e0bd403384c3024211a4801839324de32bc2d285ab0cfa340465f88a92486067c6ef8a65047224b21c7c03f066308ac17ac6c305ea1eb48948aa70a0e486401f8fe685eb1b0c17a913d12120bd489e80670d861b8442688550fb21f944049129154e25341988a8314e60e1c999819919bd064e3f28193176d0cc637e84c3024221a42348a9d07063a6c1ea83f7033e33d217ac0670d863dec17a91291682242217ac0671ef61b0c37f86e1109a1f9477f8aa715060bd454e833102110bd646286c30dc22154404811905e90cc636180671dfe3dec54186e110aa202442687f30fca04641c788c50dfe062c13682f50662) (q (ReplayFast.packedGroup 6 0x2bc7a785a9176a44ea0cac64714724f0c8ca414d863a006436f93cd032a08440a6443f8422134c46d8301863a39d20cac019063a24ec0b7817120be040c02989771c6a018c48482af06020c142d990b9032a08c416e80331e6603a40a78a4a832b018c199831d1c6a4f34111828f11be212489d85dd09f614444ac8195135e2b1c21f872508662b924acd35312b125de18e893b00324f344b9c6df0255257646d84231d9d24ee00c93cd063a1b7c25384d31c6a018c19982af05ce014c4ae823105ba418c01980e912760e741df82c312b1257618e86df09a638d49e6828f19ee39ba4accd211de5255e9cd81411f9525469cd86d902860c3249ec28325c524ee11882dd0066087405991551a8524062e388df8b7a43cc79d48d98b8e43ca0edc16f03b6335a46ac22b0db24b0c18482af21d60b7428e80ab068d23362fb822b17620314157806324110dc650c8371044e0e72464c71b108b35c4911483d8ce615b41b047bb91aa237c41688d88eff1c6c1a6877f1f1e40523bfc5f1045e08ac15782dd015612bc2d4877f12e61472034c0691b8d0f4e1e989aa8ee32fd462385fb186d07d606881f48eb32fbc61485fb183d1d5e1e38d328e2b00f4655470f98722fdc2fd8c4a88bf117c68146e5881a15d2351d2f5182519ce07491028c8f39749788c0c88f330341e48e5c88a711dc732442b908a394a00cc31d085638d403182bf066612bc00c845315be2c2432486c70c4620f2229c21100c60c7471a82af0b6612bc19982bf0e42114c23c86730c8e12ac4bb864905ce0474a108ca5045602345094673863a084471a806308a60abc2d9867288f3188c19982bf0c8e1a8c2558b4b177e19243ab44538422018c18e8e35055e16cc257898916a62cd4173843109561434081810d12a2114c3f487e3102a1fb45df847916f116ce9f6905d0ae5006621584af00c60ccc18e84a7003216cc56f896515a61924363843105ce143470c870e8b6710ac00c8623094e12bc0318333063a38d415f87210d461b942d989768dcb129c257806306660c7471a82bf0e42084417381031d2e191c35c822b0dca24ec50946e58862114c3f18ef115d2296c40646a386660afc32386a312ee260c32486c71fd61c3a351c33305ce143408186a3221a114c5a587e30c92481a351c6230d4610c45a5838b0dca41ea323c623162e16ce32486c71079006625384af00c60ccc18e8e350e420844584898912562d4c59a82e708621434081810d08a61fa43f1881510423bc43f686c70b662efc5bc84790c8a4d5400c93ed0e2a15dc295851116cd11e64958721063a38d403186c7166a10c4157821104562ba432383a108f23d447e9851f01ae211c2bb46479ea23f4c3b380d70bba16a489d45b396a61b1c58485b316f912be18e8e351dde134403b890888570c74257864709a6236c3248e77085639aa339c6491ced191e26988db16e62d4c2938e73121a3c9473544af863a1c6c4808f6f107e1aec22682e7119a12bc5b68e77171e305457986230c8e2904577895d24da41ec576882904560cbc4fb464787960f2472c91271cc912be18e871b12020b9c081883f089a3cac4bc8623095e29043b88e77171e17c411587590c8e0afc339883921ba20a44ac88c912ad191e80683611f4e3d3c3dd44af927a12d42578b110c8e108c7384979863a20fc795897915a2348456e8e7692f30c744bc88c50b5617c24bcc4b5095e2c52480c71b12f20c7448092630bce1b4438d8f7f20060cf4086811d02ae1aac1b086b30eb6062422384e510c2190c3bf497982ba3dfa480c71b063a3dfc801810d023a055c0ae8361067a0cec3ad8325031225cc38d836112021c6c1b0844d10ee139c3bf828f0c8525ce37585f1044e168c6ec47ad85ce0d4c3d68dfa8ed32c8c5898b2d0ed22ca24a8c7b921f52246081889092830b143c748919eea2ccc2868890927f29444e082391659037e06f830b863a3dd4185876b130e2c1c59986b9184a14345b88e35057e0b9c08189290456288c49dc38717a924a65838b7f16ee2f8c1c586e5107219da3b5c4a71eea0c7438d8f711f1a0b9c466890909531dac56d8acf09522bc2484c31d04224054031476b8ed632c42558b428ed72ff4591430b863a24ec73a83cd0ed624a4185831d12760f349ac8987166614345a88431127a38d4173810308a61fa43988908927b108c735493b863a0f343b593591276131c173822b1446261c08e8423013a485a49dc31d0456288c4c38b330a1a2c1c5a8843105ce040c22987e90fba0e1ca1d430b992e0c2c2fa4909857e19dc5bf476b879a2c1c5998b7707160c742fb83971cad0f367ba8f710e360c741e68f2b09a20b9c081815702ba0d8419982af100e235c3b58901845623ee16e80e91cdd235e56d8acf105a2bc23b5c71b063a0f3479582e702ae0d8415f815d066613443b543cd9ee20c741e6883f089a39dc2f885ab1976231672988c51cd523360a99222918b421c9f18845981e0f1c72f43cd9ee21c6c18e84d10ffe0f344228af115b62b3c5828af90c563e04452c431120222421f9c7ff07e62d0c5918b6b114a2da2422c3cd063a2114173485b871626e4665484589a23dc438d831d0206055c0ae836106660afc3b5880796de2d3c4168b308ed70c743b58f7110920fca3b5cb230ed62da21f9c6771072) (ReplayFast.packedGroup 6 0x29041838687148a275449c8a3f147640041978bd687e7032c0688c76879b26ac4d487331369076e18e871f06ba05bc0ed84d28553006434882d300a609241548f311fc60c746f842cb91b639aa154c01905a6014c1248691063a191a124c5ab0b65076e0f180d722d1070e0668fc281bf0a7c1538bf8801700642f584af063a1c7c005876b03b60d841ad833301be3dfc081805302ae418c70689c1139220b44e840df8032037c0e141db9efe006416984af00161ffc3b585eb0bd20c7438f810300a608c42d98033077e076c56d8acf15e227e445241db8bd61a443448b570dd60b4c0298231006600ac17e9169172a14742728f50801700642f585e9095e0c7438f82cb094e3e3c2ee8f7f0206014c0ed836106b6083419983cd046216cc3a38fa7005600cc1df83f307a6092433f800b082a36b4705825111e1092625482491d76198c96c83fb0552094460642a9980244b47028e0713b2384a124c2a904a20922154cde50552384a254c4a91d7636b2254cda718fa11e61f58daa87e7129c18e8b570cfe3aec1f98759078a30221f9c3cb079239321e6c71f063a0d6c19984a71ede3dfc1b0820d02061ab435785eb0bd212bc913863f10c20c047818ed106ae0964641864523e60e041c18ba708f22d9457641db894e3dfc029831d0e3e3e3c2f582d303b60d343a38326859700642f584af063a1c7c1658f8f0bba3dfc0818053038623542d9874706b20d6c19983cd1c1a0f4a1e6c31d0bd223120a6c14d17d10d661a6832683873dbc7bf86ad0d5e0c7438f85eb0bd212bc1699227175218fc0e18861041a0c047818357190647cc70b43578d5a1abc84f8e16860318fc1698cfd1da10b2e1808f7e80df034c12882cb206601ba19fce071c0a0f1c5fd430180321c7c37585eb01be014c0ab823127ba087434491691fa63d446fd84e50d65037e18e801925aa2ea200cc0df063a006403b8e348033037c18580190952134c1808fdb01c63b3a180c0df061617dc2fa858909a6006425487ff063a012403b80a71ae23f6c8438227045616ac4a88359016202cc18083330cd20b9c3dd81030bc6201c35d8e99067e1ad4370884d109e1f9426c881f215d0cfe1c38b3286170c74464406980d22f9a06fc30b06ae037c18e87211c6a018c1088909055e0cfc16e80ab01661ed478f85110a890c064b08adb13fa3f7c5218b07065e1b3c80840df8032037c18584a90601037e18e82e706160d5c18e80df0bee17d41e688d50b5608bc11380190ffe040c3dd895916ae2b6c5678733160d0f362d1822f044e0c749cd86d92586379c7a840df80321b7c06f435787e60c7418583cd003208ac2fb843f02e2040c3b48e35057e419c1cb835725c224a45994357889a3b6c1ab8cba8ed311342fb87ff09523b6c3dc86bd0dc221343f28cbb06ae0e0c22b876916610fce18583cd045617dc114822307e624244ae43f38b5e0c7418580190bee10fc0b8905f0db236f446f854b07e64b8406f43f3988a366475c8ec924fa3a8a1e6c31d1e5620fc11585f086170c7418583f3079a134c71a8063055e23ea2d9d14307390c2e185822b072d0f36253801907990fce18580190b564f3406f430b863a0c2c1f986df09a638d403182af11f60c741f986df09a6018c10882e7021a38d41578865051e44ec67b85550e420cf47ab43f3863a129c00c83f30b66261c5a88b3323de288c218832f11220b9a2d9c30b063a006438d84d124c63dfc081815702ba0d8419982af05ba108c46b80b307820b0a1f9c01904560fcc4c38b0716a22ccc5bb8be30a1a216a1f9c22b06160c7400c871b09a2498c7bf810302ae05741b08333057e235c403884907e50c2e18e830b0dbe16cc9e647c5863a4e6c9db814706191eee08689008bbb3e8c7d2835a861700641854357a6a64f8c7674351a22e09440a6cdbf078e372200cc019029a0c7436f834780ee421c71a88db09a639aa156c31d1c6a3e642699014829b0c7400c86df029a1774156834702570844095434784560c741a38e3500c60abc339893a868f0c744b942ad8bba0534117822704560c7400c86df0b56168c2fa82ad0422236c3dd835712b20d44836896914421af43709219109a0d1c2e3900321e634aa1a3cfb1045e089c115831d16ae258c66a8ad5246e34ac1a38381079e3e248c8435180321b7c46d822f045617d42d485a30b56089c1a884fb0f8a171c28e90031bb11f161998b5727863f7c90c8cb312c50d5e2ee80190dbe0ab410888db041a05342fa85a90b5608bc113822b063a0afc46682dd06ae02dc27d8d2b0d7a00c44808b571fbe48643e289628f77177400c86df055a08440a6822f0bea16a42d5822727361b644ab92c30206043446f833306a225645ab851d0f760d1a4acc21108450ab62ee814d04560c7400c86df11aa0ab471a8063119a0abc49dca4b0ae60b74288923491ab40540ed8358855b053411380190dbe17d418e85dd20be08bc46d890102de168c36c82ad1f324f0419985e30c8a3bca156c5f50db208bc18e82270b46236c82f89010b5216ac11588cd11aa2d5c15682dd015624346ec872595aa3b322eec14d04560c7400c86df09a638d403182af05ba08441738f4f021a03a42ee80af0e420cb48aa8f5706a613b443b45dd829a0c7400c86df0b67134c03182e7021a08ac71a82af05ba)))) (q (q (ReplayFast.packedGroup 6 0x4d7c1b180df03c62f1415182ef00da39e473e835b1a4e39a47318d0d11fe4812177c87705dd0d6e153829f1c010bbe4978bcb131d037e2d9851d09aa037a137cbc504de0d841ad42178b66147426a810305ae10941fd84090d221ebc6dc909f05a6026c1b3838305de078e0f1821681bf0b5c21283fb08121a443d781e301bd085e4b08bcb13f9037e5fb8beb01be085c12e87a30faa0f5c605436787b60d6c02d836186c20a8c6e183671ba50d8643b8e7d272e2bfa1adcba3184e0fac61c420d863a1c7c1b0820d06b6077400590031a120b9c08681570282175c2ee83b908320ed434c8caf0be5177638f84a32622106c29b8c591906413a2ebd09f1b72128a2d9c693084515de2bd85730a6a035a257c32f011a4cf222fc5350a6632f21c8c6cd04720e4221fc36f1e8910ae2af9095069d0f6e22f935287a739fc60c83c71d050f362c8835687230f540af43578cfa238401a434f9d9e3a741e58c3e868f0a044da400b820a002a191c027072d002e7ba800a863f1c1c38f87790d2a0b3c47488468633195460b8e47199d0c2e2878e4a85df1a8c73a42ad9e6247cc49141fd9a5a1d5c5e441db9cfa348465d41c38d5e0e0204ec8f30855002e005830b063a0d1a005c09d0386402c086811d063a002c31b82ad041a07f40ed82a905be00aca118230855b02740e1900b021a047418e871f001618dc5d4835d0552195c17782ad01123422177c0871a110ab685690b10b3208c2154c4d9010e1d1c4478c6e8387002c0e1809c84430f7c28e41c383860c7438f86370552083410881fd05ce014c086823706b608842f994230b460b7c30c8c5919c1088631b86550442305a11bc31d0c6e0b4c34084d9010e086c3a38ced046e34aa154c31d0e3e18dc8058ba906c20d74029810d0d021364043821b0e8e34ac684823787b6248a0e1c5eb063a1c7c31b81c3041a07f47bf81570dea1ab492482df283e1862110d30f0cc5070e2f5831d0c6e0d5c8058ba90d02014c086874709b1027604e81c3063a0b9c0ab8323087d070e04e900300160c741738053021a223c0e18221186a0dbc65742219e62507c30f831923e5070e0e18237063a0274110822b0ce639ba11bc31d1e5e0ab2110c1c300160c74173809d1faa507c1939035065a249480a8353055a134c15f834f0a220e5c384863b107a0b0c14089650f1e28020e1c31d013a12bc0cac4231cdd000e0018618813b0c7404e40f39e62170c491409d863e17d417785a90b4608bc1139003001634ac1e98267013a08340fe80c70cbe0f6c30b409d85de089c11785a3063e17d48018d2b01e608ac04e88d481e70b9c8bf86d91bce3fb204ec00b05de0c7c2fa822f2006089c69583d305ce1eec08185a90b4616ac115859b094e134c0a385470e4238d4031913b19ee1554288809d15d20aa4110832509f6032432383cd181a16bc1b1864705ce040c2eb81950d6617041c086bb079e16cc11b81c3007a01c439c873d0f7e0e440798ca118c2256a079d1f91aa2326c68f8d79031e03ca0e1cd1d193239647268d0b00f63f420cac5d70c8e2f14217837d032a08dc0e190fd1cd9070e63985771a3a35dc64c8d0b038506560ca8a448baf36a46d891f91b4d16ce51e8a3b148a03fc370431f80160bbc2d185a90bce0c7c133871b05ce16ac1178227200634ac2d98157041a07f437a80c70d5e0f6c47783808b670bbc2f385d70efe0d5a18fc32727160cec00142ef801617dc2f8831f0e3616bc2c886d105ce507c37a86b300a64c7c2a58327206a0cb4253890503120cec257815705de4234223809d08460d5c30f924d05ba03244788e6d21fa46dc2bbd11b1cb9136630c861b0112223a1e9d0b127160df42e04357863e1c6c1b042ef8b2218eca1e886106fa1872154d01323420d7a0a6c5ab16ad0066143832c80170064005812b863a1c7c422400ba0160c74005814d041a055c0fe910b0255076e91382ee829b0c7400c871f175216cc00c871f27ba0c745d4810d028e053425781db00321c7c9ee814d00160c745d4835d0552014c5f886950aee18f40f58231005632f429887ac83b719ec0ed8f50863349342e990f285531a2c67b414d828e006438f831d06ba0ccc9ee82d717523d3c081800b09a6053446b8e6f03c71a149878876829b006438f93dd063a002c931921106320b3c7f182d706ba2ea47a7814d03c639bc1a984d5010a031c1fd8685198a4f8c6be8bc504de4d7c1b182a918250c064e789c7137d0aa615188771cc6349c73e8b4d1cf10a8e6448c851bc2358c6e98d9d1bc6032c0e585fb07ae0a8c3a6426fa5ee1c3c5f5893f070e309a0a6c019063a2ea47a8400b863a006438f8845063a0b9c005831d04de38d426988db00321c7c1ad833306c208340fe810300a60aa470683011f4e3d3c12484d91a7e0cec1e98e6b0cde19fc6b2840b029a0d5c3b8904d1741136600c800b04de0c7438f835b05520c047a844a9a7c623647844357a22e0a6403780390e290c0608680530e3e0c741b0820d06b638d4913822b044618fc18088610be6196c78185931202320c1ab85e285530ce47d2426f863a0b9c00c826f0d120b4c005831d0e3e043415484d90952076c0a385dc8953050425445dd863a16ce1ae833911a913960298f330d662e542c6823089b300641698f50895308441a6815711b6) (ReplayFast.packedGroup 6 0x19149c243698b360da2479c265270a198482b436980160da4479800b0c62402442688110b420e2489e8c7107ad1d4601286e310963bc42e7c63b22a609943a84369808608a435e80250afa09942e793df06d123ce47986312012213440885a107120a02479c00b008623be31b9443001618c4804884d10220bd42d048e3811a08e463f485b8422216a470c265233a201c9ef803103112366869896a91af0b9ca0f84de91ab23d4635880e919b0e349b048c9879e096430e48c58a5620f2457ccc10dcd11561c68454914b16448b348918a1e0f5a43dc1210d9d173e11585ce8cc715fc331487780623b52432c08515b1172628585c890b7188c9cc4849815e3efa423d0031d192116363887a82bf1b140af483f8b022bd241ec43715e9207e7b6888f02fa4672403c00d1eda0f8218bc31715d11ffe18e8e3487af0f5c80847d58c9619c23e2c4bb26fd1efe0718e1a8e6b18c439a47b5a46a1ed23ddc43b22cd1ebe28584b911c51eb605991551b1d04f609e81ce8f4714c41ee8c3a8dcb1b942bd43ef8ce20fbc32293828eff162c31c861d1df64e2a3b8c62d0ee11dae4928fed242a1daa278c70509e11dc669884ad20c11dae6ab83068ed3150c86a841b0d351d6628391de8eaf214c398884d0fb21d5a1fbc50f07ed083e0ff820f05bd1d5e7718671079e1914491474d8626010a0e0c70903820814391473f9a761a6a39ac6351319197e32f89a68e670f6c33f8b568e370c340a3901a8e2b02ac05b82e128811c3ea118cae8d9f130c23446cd9dd6355c24f46a38b22312232fc65f15851a2e086811d0069177631785dc8d132f949894687a3520d9c77542c1865a4f7c160467b95820f54552417f84ce031a007c51502fe003a339c9a1133e08d44cc43cd879a490a334c6272729198e366823926ee22b21e6c3cd2021197e16289ee859b18fc05882cd056a3b4232dc50f0a0225ea30fc31d1b2d186635886168c2318b431a89908c0f03a421245fb87521f422efcc8d26b51776162886a8bb318d43168a248baf099426f45b397c6189461845778e6a4c4a151c2a3115d0b3e167803489cf2834046896e89cb138c34a44a1871a281a245c6190c36165c1f04481a63e00d208fc393023d112e16f8618859f352c167441f9e52339220ec03507be1cfa1fdc4d9010e223c56b8034874b4e749cf83a487e3428c25690ba87af1a8410b43cd8d7e1b0c52743b9a56a3da2121c24313dd0ed6583864d16050e068d4836706a50dc65ee8c6d1b090d9e060826b27bd0d861c68d810591060e0c08183089506be92081af11c90d768a8905686b70e7c81d8616805700ac512862b143d0d668f993e30d29076e2cc81da869b122c66b41db911e076c04384d8868f060428a844707be13da18fc0c51c410bf622183f085df2ccc3268b2e8387164c0e185d885bb1abc356838085af18b43188b7883b7113444786110c0e02dc0ed42d39d9e3a741e28eb2859f0f7c1c042a98c922cd2151c389070e2caa137c5111dd1090e1978954846f18cc2bf82178d6e3a12106c18911c9078e0ea8d5283b7165c26c8f3b0cd504ae1c68b34805718bc3198b7880170c74005812b0055002e015800b03b623240248fdb044e02ac0718d2b006223842fa8e6e83b700ac4648fdb01c617dc7374195a1e61282015c1050055018e364823902bd00ae015831d1c6a00ac108806320060b5c167802b0e420c74005835d098e05bc20f90df0a6615ca031c02b063a38d4015806305060a3c89d851106b200ac18e800b098e05bc6ab832c80c700ac18e8e3500560c740058063098e4192031d00300560c74005805300c60abc1a682dd01d2065464b84c7021a05bc3da849709c906563a382fd0e42131c2bb832c80c7018c0154115a1860f3206fc5ab0be5026e22681da8057002c0158339058d00ae0058f71013600ac06f409b863a0b9c04d802b001604542c48053044e08ac90e8356822b00ac2fb802b0846257a04dc31d05ce00ac04d80df863a17d40ca409b9eea00ac211831d0016043408e90030dae1aac6c98357192e08642fb932f0bbe0d1c23f842a80db32bc9a5870719e100ae0058f710e3e0c74005820d05a60b5c036939b276a1b6c121834d013643bc01586db122e06e413987c4805700ac11891632355026e36d8439251e045479984e5046202e431e85a3221e162c212902a80db0c7400580df00da026c1da82e7023a043479d821b064d026e06f820d0e3e0c74036835d1eea0b3c169800b013614dc28e87a52575026e173814102ae128a036c0df0186083400582d320060c74173805300da0ee42088419076a04346958caf1ea617cc160831f222101b618e820d0016400c06f80c305ce014c0f1810d00da14dc04d8353111e1d6a036c31d041a037c0f1806d083a1a0473741e3863a0834005900301be030c17380531f4a3dd4036871f082a04341b8815d03c60cb41a984e7249617cc73741e385ae0b4c7a78237025d057636b86ab0bc5037e10682d720060c7468a8f5e8137030c20d853706a647c43ad406d841a0b5c38f831d0016427c6dc806d069a0b9c0ae8e4480db083416b842507f6102434887af1b721a2c2d9909f00160b4c801809b059e1c7c18e846f06ba3e941738f8b00a6040c7ba810d0a3a0aa426a84412862454427281730d5a085c240826f0706)) (q (ReplayFast.packedGroup 6 0x3ccc4bf424d8cca11bc059836f1e8a3c3c0748d9f053a191406e8c7d00f6039c6ae86cd220a343c24684011b563c2c944824d09aa14bc2c88d4d0846176c81e85e52302331a246c46f06de02ac11d80ed091a25fa366c0e317c2039c6ae8daf08de03a46cf829d00b6037463e807b019202bc6d88549080e072c834852d0316063c26a86cd1a99102634080432716102449188a7161a34ec1f0917d006241424b4c71724ad24be497810512d124be283892e88d7146c093846a939b05f400c91329343002c55e499f8c461b242919306883b061c20e49858d6e25023a5c8ff22a60af47574733800e333a32cc6c70c92482a2e2c623260d132e78594190846424c1cb87a12546132a229c0d120d110ae73d84531a5110662d58396841f1c742b8820f1f1e002c4e78f7e841f002c0a480d714f5052638e85c50ae6083c6b8839702921962107c71d0b8a15cc6b8822b045e10ac12485e50e6610644c2820f074519664cf8397069d035e00585730cb21c742b886451ae6406c08680d70e960ca232cc0430cb2021c10746598086196482b499f872e17cc2e18732930b006c016842b073217843994149869e052439947ef96420e1c575414993f2178490f86d30886052424f44bd88e20f1462687c70fde12f21d8d0c1076239642d88da692c3063c6514207840e031a3b5cc7d19362e644ec8c9886730ce4188876a92bb00c401992731365255e0058042926700b41ab48dd8992280246ac7191dd9231e368927a913318bc44c4893986a015c31c82270229218610f938a8eab14ac271411b82363dfa39ac32126021d547ca88608e4b1b442f8471f886e14ac417470b828e0b9a379c3211ee51a8e36886f28d1b002c53c42bb8b12179c3689253118e031415d83bb1a5d185e27186c70c2e19143518b030dc63bd44268fb10d191a8e27186c70d462bf457c86e3109a212c7d88ef11abe44fa351c617089a191427186c70afe1a8c6b5923b1e0214ac46e862515ce448457846a3960e25742a646178be6185c34cc3131cf91a361998af726da2bfa30bc00b26611536326862511a913ee36885e90a49139631d940d0903087c3514263862a164436c82e704c6255c029848089c7002c53644a58c4e405a236c933185d10263408283271501ce7208da51c863014701803d05320f1c1288072879b08b41128034870b38b461982511b990dfe75d928906fd0c8e31e82c3a10e01dc34d41f783ee247413b42a5a0060db213bc917008507de6678265000d06ae6058c1109ae2f42004cb6314c208e44e640079f06009c003874700a6013c86c40079f06009c3a3804f00ae3e0c0d5803f004e1d1c0298049001217cc0b5941f0b22305c9d3800b1e32138c1f08d3b18b21c14003814902c6503c2368b5711b61c92004c0090357146438e924b0e8e08147a14059a57243b434a4037876e1d1a004c21b006e2ffc004865905561a62004c21b006e2ffc00487051f06009c3a38f430e3e021c7b186990cae07da01bc0090e0a3e0c0138747076e0c947a1804918ae452c38186831dba0314204840d081645448b98617283e1ac43568bbd0292058c252930d07b62612004cf83031600fc9c9870b0c6e0c8c61a812f02d6315c01b80530016507c3d290d909f613940248c17242a247415288e9201e0d1447286971c3606ac32280c9158a00240058059192a306c5ef8b250d1a075c1c286350799002600580591772325460d8bdf164a1a340eb838503e2409c7dc82770f020cd400480231c650a96005816b0d3e1a5415f88a70c8a4ae40648ac505863b3c0a88e9d178a0a8c29f86e71de635ac80e885303ae0a94761879723fe224c12b44e58c6e184c27240598016267c39a8961133a268c4d0852300b21532504c25904f1281e08d82052239124e08d93f8891b124c2468f3285234fdc1488f1494031b4c37b49f98b8647ca067c0cf1bb9265e0058996836b1c5c2f840138ec21f0423b8403002606d24f5ca89058a277a147c28f05b5276e4cd89d1a2122a5a4e7c511035e15cc0ec92589393031482049c7a04a0f8462a83e2938340941f049bf864e0abc82b496192c22682170c0e505c126ce1b38189235126be05890d09357016c0308c089353101c2028e608cd7103c33549919b52100c6d8413d85ce014c113813d1a2d1bce2f386f28e7f4f8c1e091f30e7d263e4b182e6800300046a4800118ea330a09ec6b10b1a1b6c09e8034931b0a0c00149898db64d3a4bbc62d1e591e265868d3b0a8903663c480d912ed261656a8ed8848b09146a54983971a477a4bfc057006925e6317864b24362262450c2190479165e2cb88a10bad25dea00817092e7143c8ef496b86721dae3b586d915f5258e36a871719521bd40a3893e8d131924344493f927e3ef23aac755054125864cc838b132d257e32686fd11aa2576837868892b720b454941258a3604941d993ea91133afc22a41ff8c9648a209ac13503fe05ba225c63708951a86350888892b3111467549578c7634e489149519a72305a49fcf9f061924ee057813523c1030606080c30cd924e606282bd0776178a497c50b15010c662c8831882c33dec0b049299e6600d248bc10506d1042e0be810b0375078e48b81e31a09245e0e681d11a490b461688d1492131af429049018c9a1a2247fc26520ad23ee8178d6a91eb) (q (ReplayFast.packedGroup 6 0x69c6ae400586ca0f140208547189a0ebc1d593911b5a36c42d780a5080a36ac2b08db51aba2f4c13680051b3e09c4a358d9a836f051c6d7419d87d631f20cbc15317c1063e63e80230e5505c6035816e81f705c407d818f01f2369c011872b18fa065c6d6418f9b5a07bc0c7802303e206740db842305fe32da0cec0f9033a369a0f8c0f91b4e06b40cecc7d032f008c1f588e9135e35f46d5418f82e203e46d3812109a6055c0ad8d5d17c2065c0b8815b01f2008c0c79268832f00f4068846f004601c439b87c11b5a427c6dc8da9132243020b8c12102e236bc0058ac482e3065c0ce81711b5906760cb8023243e1c5c7928dac832f36c40cb921f0e2e06720d4c18d17c106762118dac832f1b7c6d780f91b4e06740cb8d5c833b054c0a08be11a1e0f2c23984e2832f03e46d380230a9212f46d4818fa13e36b20b8c40d21aa08040f4804681f3048407c40fb82ae3572025c04b02dd03b6011818c81d3050c5f040dd82823572067c26d04e2001c6cd40a182a63572047c48708fe281201cc1411a1d008e6d680c901d2037407380e31b3e31f46ae8be100f600e402d808f1b6a008c0388ce7019e03b49968e0d0cfe02846d49269073616ac2b587450bee366c26582971b560ff481440a1811e36d40748d9f01c62f8406e8c7d0046339c99680a10b86063c6d34023811e36d40718be101ce357406e8c7d0192008c06780ed1b5e05c466380fb02ba369c6d985c3031f0e7c23c415d88c20dbc9af40fba4d2118407cc4191b6503b61e583c91b4e36cc0508da8819f072c0e3815d1b62343c6d783cb079203b46d340238e6e1f040478db501ba31f40738d5d0046033c05281cb039207140e38db11b4a3534687860f271a36ac1f58da701f603b68828da8819f1cf43c380e71aba037463e80c9043a03a406e8c7d01c62f840478db50e7a1e1c0738d5d171203b499780ce81db19fc34684230c5a151c5e6819b033a48a2067c0e91b3e037463e80e317c21ce43a280cf01da008c39d805b01ce3574064905f01f2366c6ee8b7b1322062c0c781a91a9903e60478db50166184c7f7928911f2225c6d3853f0c823a7a076c08f1b6a0ddc2f08db2819f36ac0678da9011e36d4076803101f237aa067c0231b5e1cdc3e0873b011e36d40718be100b6037463e807b01ce35740748d9f015e0ff49c893c921ae033c23784710b5e36946cd8db1256a42d4305868308421da2076cdab00461cf43c3808f1b6a038c5f080e71aba037463e80e91b3e02bc0cb80ed0a8e2e4c5e68d4d031606241f591070cca369a0cbd32d01420fac6d340ed9b5e023c6da80e301ce03b46d78d5d02de26b424a85491b6103b68f989f909c6174c37b89ad096226d2011c08f1b6a039c6ae80dd18fa03240ae8171198e03b40cb8dab004609320cbc0c901ba31f40738d5d011e36d40ae8171198e03b479885cd073d008e0738d5d011e36d40ae80c901d2367c06e8c7d01c62f8439e87870e6e016c011829b052e36946cd81f1031e0c946a641718e7a1e1c0cb415d839607240e38db11b4a343c242835481db36a439e87870e6e1d840478db501c62f8402d80e71aba037463e80e91b3e032407683fd132236ac2ad815d08de12146878b810aa235320aec55b047e43846a640ed8e6e1f0439d807b21ae033c6d28d9b01da11bc1aa8db10027004c0a38d0e81db0eac9c883630b7636aa047c0e317c2037463e803901920574047926900e2023c6d4840501da36c40748d9f053a038c5f0805b01ba31f403d80e71aba032439b8171101607146a6408f811e36bc076824d9b62156c241890c81db03a46cf829d01c62f8402d80dd18fa01ec0738d5d0192101c0e5880b0f0203b410eccc7032f065c0f840ed81ce35740e580dd18fa01ec0718be1080e03a46cf829d011e36bc0ae805b179e1cec6d9821d24d202ac02981471a1e12a4237847f090e08ec79980ed21e600d210ecc4f17c1023e0ae8da701d2367c14e80e317c2016c06e8c7d007201ec0738d5d01920f2c88a8737011e36c420381cb1015023e06480e901c6037463e80e71aba05746d38be100720f2c88a87390e8a1cec02d8d9f016602c40b88d4d031e07141f58b7b011e10a45e78dab1b3609b4663840509d245440298da90c2a18343a3837710c616b20b8c7390e8a1cdc0ae8da701d2367c14e80e317c2016c06e8c7d00f6039c6ae80c902e2435c4058da5038e343c1f58dab271a062c5bd83251b3505c620284011b524a846d5415d81d2367c14e80e317c2016c06e8c7d007201ec0738d5d019209346d4840502ba36bc1e491150e6e1f0486b880b1b4a072c0e281c71b62353468780fb81c6039c0b880fb015608742378497091e0eac1b18b94843b03ec07180e7015e02ac44583051aea0dd410e8f33002e13ac469415d849a36a420280e91b3e0a740718be100b6037463e803900f6039c6ae80c902ba1234814874509820e6e02b932d0b560e6c0b5826d175e331c2308418891b039c6ae81cb1b62156c486415d81ce35740ae81cb038e36c42428d0e82bb09346d4840501d2367c14e864501c62f8406e8c7d007201ec06484c101c62f840748d9f01564cb42d58057073600c40ae84c90be509360748d9f053a037463e807b01ce357405980ab06de19947a2846f049a23ac244847f1b62343c203823b01da) (ReplayFast.packedGroup 6 0x674064871d017a162c62c94230cfe318c0a4419d81921c743e980bd066e145c0ce863d0b16469c359831306421b720cec0c90c7a162c2d683370a2e4b4c8d385110efe1c7434f85650a3210843e98c59017a3d2c0ce8d57064a1acc36e823d060d067638e863d01921a7c21083370aca155c2b4869728460b7c0ce893b03d9067638e80c90c7a162c2d683370d3e10842b28c591e96145c1cc87d3017a1b741ba40c98192039600e80210e1d032638e819d0b161a04191938b017a0394798800b0bd6179431e836b0d22472c67185f90cde508413287091a760b645868511138e03242a287b525660f8436e80310626062417380051356191c0a384e30856078c4d4876b054e01ec40587530e6e20c462780cb0ca50676072863d0b1616b438e877d239d03962c5863d19c602f4a11871d1246195c34086850b5a015c0ce80c7197a03943d285110a2e15147aa90ef10ca0ca447282f91cdd067631e858b0c3a0a0c67180af00160b6206bc33d06bd02f600582272846162c11783571a2e067406b81a706520cb415a80bc834f067406b863d0e3a1c2428891cb1aae131c2518f19124619fc10740bda2fa113c18f8cfd098e128c2b9867f0179067611394230b1608bc1ab8d170c7a472c38e87090a2223842d681a706b60ca4472917d236a50e482140d7844e508c2c5822f06ae345c005863d0e3a1c2429a855711ca2ecc0d3834501ae18f48e5800b0b16508c68b871d0e1214442f288a10b5623848168517033a26844f78a3714f62a2c4aa89a7070e238a06bc32704d218f438e87090a22472c1948d570b16508c1178d1706ae002c0d38409098e035c28f855711f5035e2518f19124619fc06b41a7801618f438e87090a22472c6ab858b11c2145c2d68f5506b6062458681e52872128a0cec5eb26c5065e18089b0831f086c135929317e506362778eea82e3162c0068225045a50941ef803482bb097c19d832a82b33e6c00940fb811a2e1207cc6d525f103b635f86fb0b6903a638b921e81bb229c4df40cf81260a4a066c98f0daa08ac06786f50dee1c0c2f882eb0e6a0332067c6d505ce051c49f84c920060336111822905ce0434355898f0daa08ac2a588df1b7a0db4066800d14d602747ed80a70f59033617386d50456152c4c7815b14d6108c32340cba6f23052052c8a90009028666489bd00ae4252038c6451d5d01760058a8080ab02dc05c94230cd9012e34582e6808315846dc40398bd225a2011c3972126177a002c00505cd004e03b8cb4800b36b40208da9081600146d980131a1e01046d483bb0922218a002c0411b5203e46d3800500460ddc6d5872b0339004e07c8da7002636bc0118039079606a201cc1290072012c0768be08097004c0b8403981f600e40258db0807301546a680131b5e3d347a0873d032e001401c405580ba004c6d780551b6211cc0ea80711b5a00140ec815317c203ec26a80411b52151c011840b02b20a540298f5d1e2e31f403d8c4f01961cdc8ff852d1b56101c1bb93891b6901c60098129004601c202ac1290026008c02a8071831a05ba02ac0fb009715846d6404181f2369c00280230e5631f423c8023000a1cac63e8dad0742004c6d780fb0a8e012c6878475008226442b08d5d00aa501c6a640558eca2e4a025c0131b5e03e46d383c5000a050c5f08c4f0e6e1f046268db1271a0372020c023000a1cac63e8dad002636bc07c8da7078a11d486087cb0e82313c8438be08073313c0c740138026010401c8c7d08f203ec00984c71e6101060ae8da68073008c002872a802736b407d8013019a369a009c0fb0ada35742ad8db102b62f840688da9078e00f403880130e6d00166d680391b4e001463e81b31aba06b46a681c501f614640c58547004601045f0803d01a207cc3c2873b00e236cc934909b23d901060028c7d009a03ec0118041081602642318426808336a401c8da702b636bc0028c7d036635740d68d4d038a01340c580fb00460264231828d0a8e008c6cf80d503e61e147f28c4d1b6210342134039800a31f40d98d5d035a35340e2804d031603ec0118dad014200e47cd8be08073151c06881f30f0e4cdc91582870522367c6cd899118b500166d6804b1a9a00e46ae804117c200146d3805501f602946d780cd88c233dc1cb85a71b65029604280cb0316151c01180a11b520f2462787390e7a1d143c381f3271e07246d88da5081a0acc6688d9b16f6367a050c6650816247c58d8027084d012e01c808b01f614646eb4039800a369c0c580fb034e353401c81cd1b5a15842b68db11b5e3d343b1876f27a6135426b8f0b1b5501060028da70046056c0a181530095001600280cb019a02845f0400581f600146d780a51a1e056c02083830316151c0118be11b5a15b46ae81c70cce2f4c3c2873b189e49a46d9840b084e2eec0678d9e814b06dc002c0051a1e029407480dd9a9a03ec2a383cb189e1cf43c38b9301b902960028d0f0706062c07d8547004607840d38d5d040236a41e283eb1b5a36ac6be814317c211646278db10e6e1cf478a84ed0f821e1c1f281f304ce1824052914d076211bc85e4005800a11bc23a8da907d636b4a398daa800b03ec2538883031607c43e380051b5208066d683eb1b563a8478c840b01f6008c62a842683e3062c07d85471e821e1c5c086671a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e1228b74807b000421340178b0237fa004c6b91051000631e8fbb0012000431e800b0456400c021895d0ff90026a2280c10bca17ac00089a12102009c004898712ca25bc4bd80c9070e129441587df0091002606085eb288a17944d08001002e00240058ac08013189c0048b2113860e4452940098c4e420400487ef070e0f544da806314890026313803d0012057c005867a807b189c326858307aa129458c805f105606447e74017818217ac2f2803d002e0004005805a80bf0f5499087e70949016e4d083a100b62c1c1d4813916a1016e4d083a10b06193409c805e8093189c50b403d81d6005c060803d00921a442b985e5098e06741e0404980b603042f2804901d618f438e869b27c643b42d1844319ee01bc172945502d101bea2a816e80b7030400b80eb0cfe27e42638572807b030400b80eb029a06a40d6867f0d22016c01e80d301a235ba02dc05b07fe101c756405b9d52100475e403d8e3a06a40d681b101821a440a6805b0bca005c0758547007a05246c68dcb1c563e7c74381c921ae06ca01ec71d035206b40d8814d0a8e03ac00b80c10b5619fc34881b7007a19bc0e280a3039601bc71541b180f6020403e8cad1ab23fc49fb81b1213107160e981c5054e38ba0e5c0eb0c7a072c0e881d51a8e341c8e58d56838b016c40581d30f0207d46b741498a8e03ac00b80c10b5605340d481ad0cfe1a440db85e50bd6071445480271fe20c4c0a441c580b637146b08da11b9e02040e5829d08a6062c7f883eb190106de02d8e8b1d1e38746c18e9301aa072c14e9131036506b60d4814d00b603042d5801701d618f438e866f250e3ac40d690fd0d36314405481b71d1638746dd8d830102094414c81cb0f623eac653826d205906de62890fd007a371c7138ea71b12094414c8081039613020d6c0c10bca0004340893d242206b45d28dc6835b03ac6c480171d62072c0758d89029a016c2a381a9218e000449e8c89002e06b40758c79101606ce3c081f4835b43f475841a9800218f438e84351fde067606280b30016228a0a6c049000205341f28c2c829b01246168049185605340758049002e03042d58c1d0e3a15cc2ba84210a323f141f58b9a829b18f467b41499936396c1f58e4c8193261c1ea897a8183000431e80c1099a032435685ad25a63d5411591cb1365032631e80c9018213348d386b281930304005863d0b12000438e822b28721c244eb8bf0818308bc31e871d002e03ac2ba8517018216b4000822b12ba0e62060c0eb00921c7400b85750a3218f458080970d5a16342c786f10b1201642d283db0182359c271857d000215cc1bf824b019226844da8aeb160e0f547558645222620f46e8847107090326005874c8183417c0b780351aae03244404049818218f438e807700921a7c2108f20819335544b08d7e8183000431e85e51fb601dc1dc40bd829202e42a240178456005c31e871d001602f42f580c11eca1e242ad869e818302f42f5800b002e400c000863d0e3a1e240a480c10d2d02f6000814d0016005c28f819d0bca268406480bd086e2a920cec01700161e2431e871d1e261a7a0a6c14d264d052691a90471971005e00580012006005c0ce85350a66052431e871d2056168c49e81ad137d067629980012006005c38e81490c7a0e8c34d40178dae458c2c485e50c7a067491c934b002d067602b858907324b4c499414d829a191431e871d033a1a5c67f869a833b002c7e0414d8c8a18f438e819d036e1a540a685e5242105360ce81c50c8a06a40d9814d0e3a18f40db86950bca26840e691e32635073600285b11cb90716322871d0c7a06dc34a85e5228a05340ce81a903662684000851f076a03241d4924b0a2e155417784ab1cbd0536322819d0352002c0d9871d0c7a06dc34a85e500020ed40e29145029a1554925414d829a0ed20e2c71d0c7a1a5403b84c70bca0714859814c838b1c7407584c70af60c4c4e78168836f06742ab8692836717ac80c8df30d25053603b814c835308ac000800b1a76010c58681a90b4606b668b854483531c740058001008606a4586863d0d2a156c82388771d8906a631e85e50b123be40d3d00f0d290676322863d0e3a1a6c0a4c557143903260648b5081d718f438e8a1d0ad2159c2ac820f0d36000449e822b21ce0c9a064c5830d8a2cfc313864d104902f65608aa50b06193457a405f95822a944628a98800308bc38e80011e1a0c8c79080bd0c7a1c2428892351f9a083a000c19d0bd60004115863d2396002c02f867f271629ec4ee800b0d6a09640a5894280bf089c0ce85ab0e3a032431e869b0c8a17ac3e980bd0002138c8e5822b001631c42c58c590782508c53d900910963bc402f80eb22ae11b2075d009109e1ad4034c50f0c6a1ca202fcd6b24d6147c4fa826f059d000638e80c90c7a052419b85650d36067405e85670aaa14643e9858b18b20f04a1185470b5630f4115902d01d60b7c000861327bd00068168371039618f42c588a100d2187487e800105ca191a000d0230532017c9fe837105ce05440fe8001064a0f4c67988f080030004639906882931c743d2819d01921c743e980bd0b16316431e85190a2205249c589231ed20fd40d3858b0bd6032438e87d3017a3164a118eb50dba271a0d3d2150bd60ca46ab86b30dba0c4c18341498a22) (ReplayFast.packedGroup 6 0x2eb48039356817702ec0df415583960032084d0391bdd03c64099312815b3db431d826505a101163248898804b1c2c49f4015801600540dc8a930d8e08ac558804513424024012884b0b023bc42e78ab8808b00541118895001606e4549831526021b5418481030de623541998a85105a2aa200ac00b002a2aa40228eef1341011600a8aa913d240244268811008a2ac49898ab9015a18dc8e5830b129d02b64f489a3008a1b7c55d85ef05b60b141898e10808b402442687a7002a2aa44f489a32006089c117800115760b14a17862f26ce2ae4322858b0c724e2c68b8259152609e413d86ff14ca022c07f8519153e44cc1fd401593d2151c02289a1201200544268ab1044e225405682a1152502b62a38015156208bc11386b51c2a48ec1998645065205cc4768a9f22e635b44a791d121ba2ae2022d003062a4c0436a8103008a04f47b9822715262a1444a93ab10590116980805302061b5418a906321220c2419980450f9211044ad8a84808b4c0402987471f060b02014c59b122e0da413b8029008a005448b89e5002a00a407889d50eda1af405640f1922e1b0c056876d13b902b628f83690e86141c318851b071212ec371884d10aa1f6440483f92666022c0f78b1e808b011481b87a121262864132863b22a6467482c861a808b1ac421d843d100d00a6014805d071a24bc13b80150b3618c40aa820113ee0a0403a8aee805308d40148277002a166c14089f126ea01d456640298c6212ec1c481090dcd00560148f75002900a600a80291bf20da2014c0151ef609b400a86bd0c66166c744816b213a00a43718f01109a15f440880ad123a14ec36f87750bee108c92982411da500a6319909d04da07dc003824104060c9a00ac0f1008a0a4400a894b207e251200ac0f1008a00a4373884d0fca089402e8015151d0896078804500521b9c4978225046a29f2112c91120a63852078c91704da166c9da874712490116136859b008a03c418893b71f2d03c636f8ac5008a18cc373884d10220a5c9688f3f0afa36dc1c48a6f14e227fc5354045808a09dc1b4826d0e660a52022c9170c66166c1498673058a089402280f0844b245c36f823504490a5648b8294852f1af4497863320210a56319909d155208d45424293922e2a2411a8aac8523062c197863307ae24bc7ba832f0c660da41eb909d201214244978633109a20442cf857d15361eec554428d851a18c41488293065e2242149c28d129618c484e83690a0e08d41eb90a314ca1af480486d9004a1f243528f9312910a4614683690c620a4c49a86bd0a0e08d4148901085270da4318850f07ae175411a82919bf2428a146c9e70c6a25f47f38c2e841b18e43208686821f021c04480b70172431204fce67247207a41c9809f021e508c1e6409f83d2399c1c99239093a027a0f4c121098611a421c81e9041a030c09b84a3087e127a0f4d1bd08d248e47a3820d03d2077c669420da37a37e47bd84690f420832141c7e1075909cea018034813717b404d4271888a17444c4426f8b1a4b22128cd150651093e2208eea847b16ac8ec40bf8b2202fc30985e28423157c893834e83e30e344dc81f083b3094406dc26b01b61c8410881d9049d036e06d85b7122a08f42568a86847b093c1378b13201208f4426426f922a093e00580db0b6d076618b827681b7036c0ec84b909c5076606d81d904d600043b8824f12ce30bc197822b1405036e13580010ee209bc0ec824f04e2036c11583f10e42216a138c4ad03b209c411588d884e309ac0008771049e036a137c26b00020764127877104de12b44b6822b14160cbc06d426f800225d400086b504560714508878f057e1ffc4e841d983b209ae12886df11b509460908f752036010a127c24f123a041402141d9894e0762127c24f04a2143c280897084a3093c259887e849f002c58584a70af109363aa8aea8497265c34682c513b90926a0f893c828b351473a81451a01091691e846a847f246439288d480c732a4031423d8c622332116c62b07122cf2066c3150199087654489df0c5e26644f582db0b1618e411285e7150a228410e8da3047228a418a8e0a843b2a244ef862f133227ac11281c9133227ac4ef82db27ee0874211422592122a2a10ed08714d618e44858945011a2e5c64783cb19ee324a100c4b91e4d063e0e284cf001617ac31e84a70e2e24bc8c387e5133245ac1c1822b186a063c82d8844827b09cc09e41d9923a07620fec501209505c6a11817083eb400c1a441f3870e3df20f8c50b08a907b6a24844a83a7143c0e940498a0201220b0c91d02c10106073804083cb146c24941e388ce24ba028c0510cb9078638e943883b71c1430f4195888606520ecc51911cd0756316867683a718d4a1d41d18e3a107a0e6c50b06c1072e2c881da8393015c12441c58016269209fc4d11dde4eec2ba834d1e1a011c00e81e9027d06de2c48641044a10b41ab41b59c62248a0d9c22b02bd028631e916305760e4c05041b1a00641548d441ad90463b1a0d4cc410ef106763a59153059a23fa0c8c315131d057e0058a72829b0b8c62e41498bca0c6209cc6270c0503ae456889d0f2503260a588c90259030680183471a3101a6197806881472fec3778c0280df0c5418d8735036a2372031c7170bd218dc32a8c53049e1a5a02fc64b24c1)) (q (ReplayFast.packedGroup 6 0x2c13e82db005a092c01286d5005a08bc11385a31bb23bbc29d8ad51c1d00f6016800b18e2188431e863702be00f41eb8a7a807b05ac0168df71e2221fc3e484bf0db2185a012c31305ce04340298df9012a00b401e802501f2002c73a805b044622cc53d86ab0fea2c2a04ac03d004a03e448e8313005a002c0dc805b04560b9c30b87150b2e2b2202dc2db0496384201ec02d007a06e4271802501f20c4c0058df901c639d446d80010e3a04d430b827b0c6e315473180bd08e239e201ecdf906260b9c36c802501f239d401e82230456152c72b8dbd182e37e418982e700a6400c02d81d9054500f601283131cea0b9c08680531bf21b6407c900300b61aac46d800120c605ac9294025812a0684189803d01360864012891d05ce37e46de8053021a305c801804b06da05e43fa8de722c6134c831863f0eb6078204ac03d012a026e189871a812b0c4c0128247043200f448e82e71b7a014c086900300961a2c11a836d02f20de40e182f71d2a04bc82e8e6e804b00f41898024807b3de418982e70db21b5436d86ad062600b44cb800b02b604840a3932f09a60c1c157803d05b60a3c115898d013500f636c86d50db600b4000871d0c2e1e942b28e6e805b0c4c01e8095005a029c04e86472036014c090900300b6134c4b1842280b70a840dc821900960d5a01ed01b012a00b4053809d0c8e159401e909b01bd00f648e8eef00a6043404a802d014e02740a3805b0c8e33dc09480ab0b521d7401e40ab8bee037a02dc0a7012a00b4323809d19ee02ac057842102520db4847805b04320624196820d037504a60538095005a17d406f40a7812a00b484380a7028a04a4173814302b6423c16981cf8be600042fa41458daa41ac18641299fb6029c150890d210e00b4173814302b604849868e6a81bf395c83b8e62812b037c1898095025200b402b8fc92036040c090814721721b5436c85f30289037e04a831320d602541898129005a073c78383750daa0b9c081814701be05167318c13079205120e7c6d906ea3c1a01ec03d084902560e786d9062602541388895060d09c60e786d50db20c4c06f80150db61abc01683031dae038c1a1834106263dcc801802d1cde19ac2078d691a2643fc69a816e812b00cc04a41cf86260c34801837504321e6a016c02d20060dbc3cd836f012b00bc00f900306263dcc657839c805b02541bd837906ee0084018802d0066002c189891d21e61fd41b686d5228a47cc9f182e71cde0a0c2f9822b124616a41c084f10e7d0256189809482770d5c2c48230812b1e7c04a8f0921da09c480182e7172a014c358849119f2086418640959cde02540e7813b1e7a172c5ba849121523dcc1738141028e15cc165413b839e04ec2f941cf8f3e1c5c6548f8f077e122423f81ce812b39bc04a85f102770efc1de80b9027902561428e6f0f3e3cf42e5908f200612442de8f311f0604ec05982e7012a37c2142ce6f0f3e17d42fb85890b964cec78d42838daa171c2fa404b8b26012a13fd17d01b909ee1e093e323e60d6406280b308f909061248326846b08640298dd8844b137c10d835684073afc3a4420187a2278a0f9c229191907be190823e839708e4052c3210149038e7ed80e31cdd06ee144874682a334440a88dde811f102c04784a881af0cf40bd80d7037606f4142832a834b05f44ac418b8e3a14647ce923310ce2164372845f084238fa0b8c17323f902060c08007065901fe35c90b680fb1e4c40e88211f6221c489f407b801607a203cc5290c9e35aa03ac00b00ea01ec03f8079119e01f444d862f111a0b14804884d0f4e09ea03ec079119e01d4040807f00fa21344258fb11de24644465915306663bd4648820080fb402403a407980fa0004461871d00f221f428c80750f4a232c804914922b501f603a807d118600a403c891d10f901f603c887d00ea1b7c013407980ea01e44608001118618c435e90091e0201f4425858111363bc42e788ca80f301d403e889b00f222d425b80750456230c35e877280f3062c03c407d80ea1ad403f814a80f301d41158df906d2230a03ac00b039601d444d832f00f601fc03c877b0f5209fa03cc1cb001601d444d832f00fa01ec0f981030242069428688b480eb05c400588c1045601d403c81cb0406002c03e808100f6230c0f7863122720e3411a87f6840701f428193731c4507ce7bf820280f301f4040807910561fe403a913909c207be1018719001622d40f788ba80eb01d400588be80f3080c040807f045607cc8c88605123613ec03c41f38016232a0f7c5170505072e0f7800b10f905c603a820303de002c03e8081117e2eb43fb882302e2232c8a985d706664c040e5889e82e3002c8ad822b118501d60058075119e08940f98bab0c5a1f6c3eb88131de205c42e7859f118508d63ee83f680eb002c10181f3044a1c5c31d92db116a07bc43e8509010201ec0b88075118601e41c6857f178508960f9863b0406002c4608719287d07ce10181ef0016020403d807f10fa232c313850f044a233c38b942d0c7e4b6c28888b5118207cc45d86d308821acc2be918e83e7002c0f988b0844b002c0f7887d0a1e020403d807f232220ac3ef91648407002c468420191ea01e20fbc515030246ec11489cd04c2352c13992a521b62d820f7c00b1f0623420e5c07d0102) (q (ReplayFast.packedGroup 6 0xa431b91ca814300b4005809b0e9601e204dc05b00c2002c0168c7106d206ca03cc06100ef002c016804280b700b4030805b12ad01be324806480b70184037805b005a0a0202dc06f00c218dc016805a80eb05fc0f6406f80c2002c016822b132e277451386c300de1a342ee8dc10c8a21349c587a7141101be030802d0016289c361822b13ba00040138a71128618d46fe4025845600b4005831900490196413886f20f214f2030c00b14f5016e0af809b005100ee31a9242804b00940218c350706162c31e86b500aa009c0328055004e00940218c350b1618f41c186b5007627740648942807700940218c350b1618f41ad88a900024024429879700b62aa451787d104720e9c12a88ab0075016e0128043186a0e0c037802500aa009c25d805b00f200ea02dc043186a0e0c2c586b50c7a018201dc025008622a461a858b0c7a0d6c93282390bf60b9480e8ccd1bbe054415f816302ca03bc5ef803b0ca2016a032c92d0192262a01dc6b5186a0e0c2c58055004e009431e803b00c3274c064893680771af461a83830b1618f41ad806f2062499411c8d6b1dea212c17280ed203a37345f58ccd03ae0cd43d986a70b0a161c03084030076034c17980ef00c901be35a858b00aa009c31e89e90192253a02ac00b032217ac38b907f00aa18f411580a100de275c03a82ab161a46c4193406f8bd61c5c02a822b0b16514480783211cdd01562f5863d0e2e1a7c34b840f00023e8483f8913014201547bf85250de61c2419081030d5a1aec49781db07461be42d6815928a2129c9f188e907064cbc1a2819700ee265c03784570fc61fb44cd83a908624ef423d40b5816a02e42a140d981b2269a06dcaaf10a2211454c40d9934208e451b40bd80160672055c00b1525027635c8782812b00b404e8a85012a2a2c51481cb1331025605586df04560252055c09d150a020454489df0c5e1f3c02f409d81022a240558a8314d602745458a290d860e24a0d40ab84560274545808114521b0c54486e310a61cc4021859113be08744cc87cf1132407432282330369027604e8a8301562a1c05e80d90cc223fa06cc09d150602ac5439385017b0274541899901022a2453589eb045902ae0408a8914d61604324883a813b020454480ab00ba24bc4cc85e7145222dc364809d150e188c2e2899f0a3e149c53f8a7d036e2e4416d89eb2146260a055c71901530c84351409d8bce1b4461a809d1226224c3fd409d8b1221842ed409595062a2c13b8a290d861d42040c0ab00ba020453f852301522a2c05e809d01b2025454290311ad63a04426864506661fcc49183cf1a6e2eb2040c0a9151602f44ef86b50156017404089450f0646e206cc0bd13be02a454580ab00ba24bc04a8a8718ce18a491d8d6b185e29f428f852321462e4453f40bd817a08ac54140a9812a2a144cc8191015103364149186817b02f406c80cd150e02ac0148a8b033a3e0c85140d981560254542857f125e18c410b40cd8c4a1adc055892f2626204c394809512be2a1205ec0bd03222a2a05ec09526ea2a12055c0ab15164024426881100022a0c04a8a850afe18c42cf40ab812a2a144cc8eef0153072c51440a78002027454589df150602545428999115a203c40c88010f3229ac0168a29047227cc331879504a629f41d083c9057e1dd4262839706a1027654189df0c66025484e8a84812b02540008a8309f62a2c35e914711de2a1a04dd1cb06d1025627d802d012a2a0c8b18383151608ac4ef85890c7a1ad402187330192251204aca8b005a00a203bc0010cde264c0c7899480eb069c34b406f80020174337818f136d004e31e800100ee1efc009400d84ca3db4006908d1381019603a8fc680b701d411d404580ea4b9201ec0751b2100b618993b3007a3ed4012803d0432400c02d86d90b7e1acc6ec8c8d268e00b4012803d0152086480186d90b7e1acc6468dd900b60114812806506660254173810300de057c115891d070101be271806f049a2c1c3638576812b00944a889230bed01be27186c101b63bfc56788af15cd019636c803d004a086480185bf1bb21b6417382f7065224741a9405b807a0114012805b045617cc11182290b7e400c3fa405b85ce00f480182c700a6086409d8f9e807b0a8448e800b004a011403281cf0db2400c84785af00b600b41738df9023a04340a1814103920db401e82270002237c6de82db049638245fd8e071c0a40b41fe83f3223500f601285f702d63d2401e814f0e110196173891d005a002c02d8c710206138c02280250242134c0e488db125e394c36380d9193e0fb490c806509cd016e0228025005a265c00582e70456014c2f985f704461b64847830901ea400c0f3803515c61aac87989511f6e178c0a181470d0219fc7c38e0d041e09ac53d4045808a08ac801806f0daa0114173805300b60c248018223061a03d40f380050456009401689970286221448e89630be22b8c29d8ad506a630448ce875b0d95016e77786d5008a400c1118025112a16fc35981f3085e00b4115815f007202a41318c8705ce040c00581f10199011636a800b008a0b6c38b8ca90dea484438d4045805a016c0af8025132e002c17482e700a61d1c1189063042a00144b185f10d1a092c2d78de50d3a0a7c3c5879d04b6097498988111072011202dd003027a) (ReplayFast.packedGroup 6 0x672007c02d001d010e13381f4807704cc24c8928804b03cc156400f808601dc2c590030dbe00ec00785ab004a05241178227191a04843679324804b010c01d800f0b56249c03b822f2006089c115800b0dbe016c16d85f500ce009435e86e310a6213c3cb8069131624c403280ed0dfe443c09089db167603fc00a40698d7a1b8c4298797109e08ac16d85ab124e400c35a80691fb20ac44964069858a0192012c5ab124e0092032c5ab044e08bc12b806b067e408c17285df0845009635e86e3109e08ac35a89ed00d2254a007c03b0086089c11780770c72162c801822b00161ad461a802526960e0c08f800f13da03244a9851b0f79003e021800b00ee00ec0128c350706400c31c934b195e003c11586bd0dc6214c398884d0fb230d41c186392696162c4bb807107de1f543ab86710a0227a44f28645002a01943d18d4280e30b1433b400f84561af437188530e6221343ec884f0c72162c35a81c50c22262c03483ef125a1404007801480cf18e408a80f28077002c35e805b008608ac04a84b90dc2214c398884d0fca1f6403380770dbe00ec03b822b0016016c4bb86390b1608ac42b850b070e1ebc00a83ef018220ca033c043045e01dc31c858b0456002c02d82e52012213442987d90e62019c00a809500e225dc28583870f5e0fbc3c6883280e3016c00580430456025425c80770d7a1b7c01dc027029200047b3803b0972402442a880910961ecc4298821109a1f9442786b5070e114435286a9012601a44c589e900e22792049d00910aa202442587b310a62084496894f129601c611c8b2705e21f1201dc9d3219200ea033d009109a1f94005805b10ae0252021c05b0086402442688110c620e242d040438016010c51880cd02c23dec55380671521010e005805b01260254804884d0fca010c0c1807081270334518407190ae0052032c6391226024a01cc64700b500a6132863b064e415c18f82bd0915005600a8f8301ea00a400a8065004e2a72014c06501a603d401c80430c6e00548e5802880cb034c03280f50072010a032c0d300e2019401c80f5145a1b0c11580f113c618bc290407181ea2a8a032c0f5154600e407a8065020603c2032c065020e034c31580150d7a01c4435410781a61af4371884d102203d44f1810700b5040e00a80f50e9503e61c4805a81eb041400a40efa6064d847fe880e81d71aac08881a48073247400ac05b01d600e40778b5f002a196c1c486311e6d00e602d80ef002a1bcc19080f5094e03e425584b5020600e459c891f16a9040e4e2891f139500e6190802d020600e407480ab014a08e452a410380b60e2c190823f125e3ce45ad40f98de6002c04a40f58de6002c04a800b1292143402d80f5002a18c43af40f5801603bc54e40f184022a8a077c22b001605d400580ef154603bc00582db002a08044f18977129202344b99317110e2e12077c0eb00aa034a075c0eb005a0da2076c6b5056103ae016800b01d6033452f40eb80164024427822b1292278c35a8068802b0054076806580162a7200ac065002a034e0058aa4802b03b41b480d311ae25ac00a8aa081a70c4c1b44065805a002c0768a9d01d6034c4798a2d15421b240778aa30c9203c403240ef89f603ae075800b153d03ae00589490016267407686fd01d62a740778191062a1b541d28aa281df28b403e8aa122a606741998c7b154503b611580d381a603ae197800b13c5034e0058948802b402442688112626005419c8a9c802b1bf4804884b1de221347d885f90456089c89f868725860052066c2e90086034c31b8369129a1ad407189e7051a052c12c80cc81c7454c13280dfa2fa09fc76840d385d20da48028043156a034c47e8ab481a73f9c9b988f310be2ac2066c0011f76472c16040a9871a1372050c00b134d024e10f940a81230aa45994063870e1bf4282806308ae1fa43f287dd100a0fe40cd855280c71bf40cc819f266646bc1fc405b8122016c03187190642134437a86d10125026e80a832880c700b4005805b013629c445980a10152057c03180799f6e13247bf83210d16487c08e810d0b2a1c14839822480c7250c2848a270d92016c271852700c631c427d88f30d1a2f1c53b406389c6149c35b8a270d92016c368807900c61a3431590490c8a192453b84812815018e35b805b1eca018c2538a770c4a0332054c07900b6026c2f38589085a22cc054822b044e04ea054c05b013601e466485e70da21d9c3fd40a19f06016a04dc0910127002c53a4091801616bc02d802d132e072c51340798126265c03c868d00b60644048863f0c6e18844ea89fb00fa27f2049c0790d1a18dc0058a77132e01e4346805b0322024402a815f0016289c0758a748123016c03c84fb0d1901e6005802d0eea265c337809100f217c404980e3051e4cba049c32100b501e602d807906421654801804a80f3024403c800b14ee016c368800b0e0e18ec190802d0eea0b9ca0f931f20ae0c9c0b58053018a198449c90732391024603c800b0c7229da03cc00b0cde1c1c381862100b61924030815f0fc2092c13a8a750e0602a2030c60111ee20e202fc0910126454c40f8eb480b7018435e809b00f2016c37f86fd001600b4050818301a618e4013822f044e1a3412586e300be29bc53a80ff022a138a069c02d013601e4030815f0502)))) (q (q (ReplayFast.packedGroup 6 0x1d6a1190b104d200d400580c900aa067c0bb858b029a4a3400080551246191411580270d8a19e40b080750742040411c85b9103a03fc04a8131013a0442080c055023d01d62d5826e80870404a118075008609440c280c68203195c0d9892280eb162ca118101039e061403a41cf829a0cb410d8267006a031c0d39241036904062c5814d251a508c080417780aa03ea080c187006200bc472868b0201032602a80270c7a508c1158227001605dc08880550c7a162c2d6838301fe025435c80c882ef05849a5817683970f3c60b819e80b70f1c02d41c989aa14720e2c4d50a81070e26a83e6802b13cc00a41b989ea00520dbc4f7002906d627c801483670f7400a4185830a00520d3c3df002906961ec8014834314c400a419b8a6e00520ccc5390029065e2978014830f061c00a4181830200520c9c447002905fe224801482f3145400a41618a2600520a7c51100290536220801481071b1c38f4079a00601e2025c5950095017e041805e81af07e406b40438162010a0a5c62b167903be285888881bb19c47ad86a11071036e1ea852b029903660cb81610ade052a031c00b00b603fc0bc80630156036403f85810c4a0e249428b59102e066ca0a40638016018c06d807f045618d408840db8c62018a040c02922a5018e005813101fe016c04080db0a4e1524004807b012a018c2e440db810201fc35b800b02f203fc02d838917aa044406e81e926e6036a06ec00b026203fc02d8ac5012a018c0d040d98016020411580bd8c520442040c00b017a04bc02d81310456063c07f80d90b92020206cc00b026208ac0c7811102f203fc090808d01ba201406f937f01b2129c4288ffb24f1037e0a7852710d2002206cc00b005a04c411581110242037440280ff011a4dfc4288775205a443c06c8b8281bb03fc088808d0fb250740e9838316761b3c0a7853b205a2e1a05ec62d001608ac33782db02ca063c005866f02f2108c98b40a99af21bbc6c5406b8422016a014c0291bf202f401480a9045601fc055819901ba002c31f900301be0914035832d070600540bf817309b902f60148199001618fc7bd80de815300a46fc80bc80ef10cc250402981ba24bc0cc83330016400c196822b0452088c0b9807f00ee01ac0be8015006a03bc01480ab1c4615340cf8fb7002a05fc054813c81df247403bc199001618fc06f807709be406a03bc22b00fe088c114832d0016400c20e8077032602ac04a8ae3071a03bc0cf419984ca24f40cc416782ce01920ccc0dd0016099419282b504b218fc0168345063e08ac0f588e9034a00540cc8130834b1c9c0d2870509ea3a942794199815613542918fef1d81037606e8199034e18fc8e58ff31f7600040c481b31da23da41968eeb0b8217ca0d9c0dd033218fc8e5871d059a000403f825904ca02ac689902f174d069e31f91cb0e3a0b34689869e8333037431f8fbb000201fc7f9800b10920964132818901562e7c407881b033237520d2c0ab00fe1a6c3228189174d03760d2834305aa002c06e41a58c7e3eec8e582cd0002002c1a283132036092486641a182962174404937e8253002409885270b02016c428928519f64dfa055c00b0251024e29580931c51003e00780aa814b003c0524091801e024203fc00f00fd01de007807680d3003c03440a1801e028206cc00f01b1036e00780da833f003c4d0419d801e0c3a0ccc00f0cf5065e007865a8323003c545418f801e090a095c00f0255062600782a28307003c2ec417f801e2d720bcc00f22f500ae007802a82eb003c3e64165801e197a0b0c00f1d2d057e0078d9482b3003c3dc4151801e4d620a7c00f2645052e00789808293003c2d94145801e24aa09ec00f162d04ee0078b52826b003c5a34131801e2aba097c00f158504a60078ac0823f003c51b411b801e2832088c00f13dd041e0078b728207003c53440ff801e255207dc00f134d03d6007896e81e7003c59a40f18fe23bc46218f8481db376c00a40e388760052056c88f0159010e062804281a745cc00a40cd8db20032028cf7b040a3e4426681e500a2281a060c38700b502ae534928114cd02965998091107d024e1998d37286d01fe0058ab680ef0b5c3348d9504ca46741118229083901ae28a8181237645cc423874f04be07dc2988cd9262a3ad2034c62123960b5a032ce551c9e135c6a7406196ae016a004c06700c213ec004806100ce0644515899b00ca2a5437e807e80cb0184032806a80c301ac0348061152a18ec01680e280c301dc5488061152d01fe03e80aa80ef08ac035407180d61904485806680d7019c0048f83217501a67c180668013019c0048a9700d2002454b806700d613ec055406b933608e42d782e9014a019a032c06500cd01a60c88a2a801319bc004806700d207bc54740698a0e0024548862b0cde1adc03388bd0f6e1cc467781ff0eb248a454a80ab13b61914368826309c9002603386f300ce015454b8009152a19243118095232e1cc411589db0ce90026004883900ce01540348947045640b403589e105b6276c07d406b80ce015454b899b045625044f0406980ce015454b899b0c5a046c04a807f0f5608ac4f089db04f204c433a400980ce015454b862d0c7201a44a3890b02360254497800880d3019c02a8a970c5a3b2c379809480cf003c54c40658322) (ReplayFast.packedGroup 6 0x146c8018007045e249c01681270726089c00587bc800f041403f800f002200cc01b8019002201740118105001e017c03f8633000e0c9c196833302e604c4291879115c10046008812305ce015c02780210036007c28d846502c6317a01bc0110042006c00f8023020a003c01f807f0e0e18dc091804f18be015c173803302c61192019c165032204bc1c6814a8023003c011803f2006004400c8033046100460078023007e1c1c01b81050c6e01442c8801100be01fc319874720c60c9c196833302e601fc098812f1c46148c0048e3901b901460118105001e00fc02f807f033e1d1c8018231065a06040198637025e0bec07d4033805e00cc2cc8034802324bc007803f0a02078c0084023801601dc801800f00a2146419b82db02ca081408c8f43004606242fb8e2480a3003c0284035806a09a426c861d082a243a01bc181006e0cb203bc07f001e241c253807700321c0c32181810a32400c194832d23520ad400f8fe1021206f40fd8cd91a2606842b84077801e01fc48384a700ee4c2439080850c8501de04480ab07aa01fc007800900ee022c1c1838d1cce0172045d275025d01de1ea85010b0214647bb80a708660e3403b80ef02e22f0a042c519041621640c580d70109022605583d50a0201fc2c08e3b0fee208c09c825901f9021637290f88107003c072817480d3243c862405f820a017a008c18101c6049428d818100220fa40898fe080bf003c088405d820a064200cc181200605e4384801900be01a41f4801100ba05fc194832d006a0ad4198405d82f200441f480150ac60172034c00f1ea1017e98491cb001e030c0d080c9079e06cc208841506522394055815123520ccc8c6912b033d00660bc800f007e017c00c81b3019206dc20d861880bf4e4c196401982f2003c01f801107d2006402ec3c3021600d200cc179003203240ef90748033003c01f801902f200441f4805d076e348c01a917d065a03b40bf8615251a513a02ec0c703ba0ca200cc1f9040d00460c981a7036d003e0078463020a1464801801102f605f400c832500ba02ac31d80690682017c7b082e11e8601d644780cd000501a631d900323623c74067405d8022003c0828019066606040b9822b00fe00b402e8069013e296c1ea8649101a3ecc2fe40698b02189432483d51632025202ec011001e041400c817b005a0d1415c85f908c60c7c9ed822b00fe1894199817d030205cc801805d07aa44ac0cf82290d564b3a02eca1502750066007801900ba10bc43c405d864e00440c08173045601fc12c82650156160402e4019802206040b98105045601fc8a98327015609642c0801900bb480c09c401988660252008c329001e0064034822b00fe4674055858108c6147c008900300ba10bc196825904c204e4646882b014a1fe40fe405d801e00640348519139a0172034c1eb020a400c28c83c30e5e0ecc104855d0ac2239475a841700c1017600784630456041400c919d03d6147c199807f11ca02ac152832d04b205643894019801e017443c800f040a006400781050a3206f403a88e50116003c1158069002201fc02f832d015609642c0813910561f7c280872c80eb08ac0c44019801e07ec0078519003206f202ed19d065a096435886af066600440078463045601fc02e807508860dcc879843d0106021432280910bc60e340b3408580fe02ac2c0814904b217fc4138823102621c4042812b0cb221d409e408584b22e9a041c0ab00fe067c0ac86c517b501d60079003065a09841438519017501761be81c28023003c8018519065208a44e6832d04e6097c0c981b7002a06940f58cd9262a3372007c00f030206140078179030201d40ae845b02ee004406481b7016a0662008c0830666003c0c0817900ea057422d8fed045601fc02e863101560f3c0448ea11a8244ac68a819f034a104c00880ed0d5e1ac413992c10bc5020e00780d280eb003c0bc81810e461c24194822b00fe0174318800f02f20604199807504c20a2c0de81bf24b2077404280c9036e41d40c9817f0105021605583cf2256067c36c902525d60f8c0768083822e3cea03ac1810659017600781812339003e007919d001e0614115807f015618c4280805d001e0514083852307aa447c0cf808302060cb412c82611baa20ac3fc822900ea03ac1ab408387aa148c115807f0b021adc36480830d5249dc19487f9066621cc9ab405d801e08ac03f80850156192405683d501b617f409a88271ef6204c43a805c815b02ac324822b00fe148c196825922ea1c4a042d19d001f0414007813081070f544178083086604ec7bd80f2801f24740dc817d02e60214114800f0e9602b48a9400f89fa02ac00781cf10da1fcc0cd41cf8a464bb40e6c00b025d06e60b981b9010202aa0dcc22b00fe1404014858103361fdc4118f890271066e1ea8bad1c764b5c09a8f7b00b906660c9817f045209ca008c17902ba116c0bb81b7002200520bbc14d02ee00520c2c0290651033e0678c8a82ef06640cd8cda81cb18840a8822b24e503260c08179037102be173822b015e01fc12c82650d1202aa057d3df065a03dc9e7409d88660732024c0491082180203ac1071dca04ea021c0e50b1605349469423008602c403a81a7001645f41948187006a09a482b4075808602bc2c5814d251a01d40c3800b11c9)) (q (ReplayFast.packedGroup 6 0x396c1f58c9a80070004005802d00060c847c1801280070004801800b005a1bcc1908f7f1f06043400180550456231c65785ab0b52168c17e801500220d7401280170e121ba481282b7084602cc7ed800e802f000438286f504420b7200ac0011efe0c84005802d002e471a001c0011efe0c84005802d0006005400bc9cf0ad2011a00ac0010de60c8411f83970e32247c7bf813f19d2426c0e8815302d642a401c400380020c847bf810d023a3e0c379800b005a1dd4801801120ae086ca0f868b00061bd411e819511be1c5c2f88423009638f401c91551fb5000e0008f7f20060c84016800b1f06004482b821b0d16507c08e81bb001a1bcc35786ad01c21064001401380261b4c0748079026e17c4472824f214d004e17381430282453c04d4011816230847ed816e801b002c016827f0481000e00086e90da21b4c00682c30d3605bc0738002801b000437486d10da627e41d18f0305b9001e0038bd88013118411e40078002016c6bd808f0151000e9f1930f05b90006003822b001a000c0908007002200040048014801b0104003801100020024006818f01b2000c009801706660ca40b98063026203fc428808d0eee068a00bc007002200040068003002600b452d871110e62024031800700220004006800901b2000c009813110a2153a00ac0df026100460048111001a0024008808d01fd00460e6818300120b6c0b2800d031e03648ef801d170900360088002800f001c004800d00fe002400b80090222005400480fe802b01fc07c815f0012063c06c807f0d6e005200bc111001204bc00480ff130a03ea007c06b0b560182004cf750007002c04a800f01fe003c004802301b2000c088818f02ca1ae438087ab095d003e48e800f003e0064003822f06ba046410280b101324472004c00d0011005611b812d0396005a004c0950036063c06c80230d7221743f58015001210c40104023804618d402040238016003200ec8871715006600f800f007d00361158003001a006400e8023026201fc0558027012a080c004402780520ca40c3832704b201fc05592ab029a08a46c98901033d008e001801900260074115807f001a04a4055401d829e117200cc00300520c9c12c801902e608ac03f800d0156160400780d9027220ac3fc8df525ae00bc0044019830a000a006c0810007003c00c8023233a003407b80530005003600c800d1ec20994011914d22a618ec08782e705f2272486290251591003600c8023001a00741734003a33a09948a68e910c76043c447815500060634452401da33a09948a6863b021e03dc0268074801b0064011919d04ca453431d810f001e003400e8031030e025c0598068801b454c17c800d009e223a011c02322fa003c00c82650c763b4400c8265137d008e8a98019805a02ac0978019045605240098a5b045601fc2c088b900dd0066115802300fe02ac2c081490032204c17a859c804708ac0118159089a17bc34c4023825e400c0078ac9062645fc0578192803304bc013811e802b002c011801f007e00643838015005e001c00c863d003e02ac09780c1009100560a6819703020052011c00b006604bc0198023005e1ae40c1802a805f004c04a402b82ca067c06c818f0f6e1cc449040238046162433e90031f6e32ba011c03301b201fc01180ab005604bc61181108057008c7db86d7200600ac35985950d16402a015c445005e0532011c0330056004c7ea86d70b2219f4359814d00460964a0f831d02ca044406c818f1df900ce01a80330dae305c2c88ccf0d6600b410f80be806700d401d803700661a3a01bc0350076010c2c580372006004c68b80d900c604c404a8ac5023e46fc291843301e2200a020c00b022100ee009819f01b200ec005818e8077057c03f857f1faa1edc40a82c9008100de0cf803501b2004c000815f066e01fc7ea814f0afe00dc3e1818f042d00de06c80370f6e205401d8041846e046a01dc57f059100de2bf809d01ea0cbc08d40358156400c01a838f00fe002c0c780d9137500be7a8802f06ce4f3a01ac00b0026067c05580a1017a00b40c78035015601f40804035815603647ea81750f6e06b442140338026010c00081c8802f005c0554013802601ea013c6c900dd004e1158121004e1bcc91c80130846002c0b282db1c6d004e00980278b5621ea009c1210d9e130c1ca81212472466438281610b4a004c01386d71d6e00cc0e281df269100ce31e934b087237e424f849b0076021c05b800b20ad009e09091990e0a48e431e934b0de6004c0138059006605a40b684a30082077c109869e8067048491c863d26960e548cc81610b4a04cc0198037284600d201bc705205626bc303866d0ef100ce05c806c805f00bc7a9821b27be4f3a011d3df279e0cb2010c095033a0304228401f800e18e400cc1050036003c00f86fd025e059408c801923ba1fda00cc00f0036059448e811f025e001c11780190022017421984ff00421464098852301e220dc0ea40218e1207047f0872327ee05cc26d851f0a562d142638070803f03ec00c801100ba1ae427f805f003604bc31788430fe2007c0038979033e08bc0498227022a019a00fc00f007e4c2404180ab0036247400c801100ba13fc003822f025e047c07d82271ea2192403e81b102e6067c3868fb700e1006e01380068023) (q (ReplayFast.packedGroup 3 0xc37782e70dd600240ad8039001e055c7c1802d0016051c3ba8005094e24140098007002a0c9ca508e4900222f040518c09180a11dc06a840300890056000800309a2002c016831f22fa1092009c00b005a34746038d771caa39340e3847701a2100c01e80451c0a09fc720400f8002000c37782e702ae056c08684c9005a002c0a386eb00121dd400286ed20061acc7998b950096168c1a58f6b204a00342f8803904da19bc674867f120606bc91f800f064a01cc0098d1d180e35dc6798e04802700043778005094e001c0088bc101960bb45194011800a016c68f8e07277a20d2007c0010dde06d40d5806500b6) (ReplayFast.packedGroup 2 0x500020c840018e6e800b000400183211232000419082e700a6000c005802d084626bc38b805509f6415c006941f037606a465b40038002002c01680030dde1bac17380530992043400285bd11be031410d9056800b000400186ef05ce056c268802d00161bac0048039000a23a447240058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34689 : (runProg 6 (evenMask 217) (s34689,get4 s34689 0) p34689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34689 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R Z5256 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1993 7),(R Z6834 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2743 u61 61),(R Z7687 u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4076 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u18 18),(R Z5610 u32 32),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2219,Z6964,Z2219,Z2219⟩,⟨Z2911,Z7773,Z2911,Z2911⟩⟩,⟨⟨(R Z436 u89 89),Z4603,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1384,(R Z5699 u100 100),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7168 u52 52),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u93 Z635 93),Z5040,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1706,Z6029,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z7454,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5307,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2076,(R Z6858 u40 40),Z2076,Z2076⟩,⟨Z2772,Z7708,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),(R Z4322 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5628 u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,(R Z6998 u28 28),Z2239,Z2239⟩,⟨(R u57 Z2939 57),Z7812,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4699,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5766,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2402,(R (R Z7252 u28 28) u40 40),Z2402,Z2402⟩,(R u126 Z3306 126)⟩,⟨⟨Z674,(R (R Z5121 u32 32) u84 84),Z674,Z674⟩,⟨Z1765,Z6727,Z1765,Z1765⟩,⟨(R (R Z2586 u18 18) u52 52),Z7581,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R Z5448 u100 100),Z942,Z942⟩,⟨(R u121 Z2121 121),(R Z6877 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2816 126),(R Z7733 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4443 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R Z5648 u32 32),Z1183,Z1183⟩,⟨Z2271,Z7045,Z2271,Z2271⟩,⟨(R u57 Z3021 57),(R Z7834 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4960,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1590 93),Z5797,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2451 u127 127),(R (R Z7285 u40 40) u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3359⟩,⟨⟨(R Z704 u94 94),(R Z5153 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1816 u100 100),(R Z6754 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2644,Z7609,Z2644,Z2644⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),Z5486,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2177,Z6895,Z2177,Z2177⟩,⟨Z2864,(R Z7751 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),(R Z4490 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),(R Z5680 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2321 u61 61),(R (R Z7132 u28 28) u40 40),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u76 Z590 76),(R Z4998 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1658 u94 94),Z5829,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2489,Z7416,Z2489,Z2489⟩,Z3422⟩,⟨⟨(R u71 Z742 71),(R Z5238 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1919 u102 102),(R Z6808 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2664,(R Z7630 u52 52),Z2664,Z2664⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z799,Z5273,Z799,Z799⟩,⟨(R u71 Z2007 71),(R Z6841 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2748,(R Z7691 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1109 82),(R Z5614 u32 32),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2224,Z6976,Z2224,Z2224⟩,⟨Z2917,(R Z7787 u40 40),Z2917,Z2917⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4624,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1389 u89 89),(R Z5705 u100 100),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u62 Z2364 62),(R Z7197 u40 40),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z647,Z5054,Z647,Z647⟩,⟨(R u38 Z1724 38),(R Z6409 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2535 121),(R Z7469 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5433 u32 32),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z2080 u102 102),Z6862,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u62 Z2781 62),Z7714,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4350,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5633 u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R Z7011 u40 40),Z2243,Z2243⟩,⟨(R u57 Z2947 57),Z7820,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4716,Z493,Z493⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5775,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2409 63),(R Z7256 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3321⟩,⟨⟨Z680,(R (R Z5128 u84 84) u100 100),Z680,Z680⟩,⟨Z1773,Z6735,Z1773,Z1773⟩,⟨(R u82 Z2599 82),(R Z7590 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3531⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3854,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z964 u84 84),Z5465,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6881 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2827 63),(R Z7738 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z334,(R Z4451 u32 32),Z334,Z334⟩,⟨Z1205,(R Z5665 u100 100),Z1205,Z1205⟩,⟨(R u76 Z2278 76),Z7099,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7838 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4983 u32 32),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1638,Z5803,Z1638,Z1638⟩,⟨Z2461,(R Z7302 u40 40),Z2461,Z2461⟩,Z3378⟩,⟨⟨(R u7 Z713 7),(R Z5161 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R Z6759 u40 40),Z1827,Z1827⟩,⟨Z2648,Z7614,Z2648,Z2648⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),Z5506,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2186 u122 122),(R Z6899 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2875 u127 127),(R (R Z7757 u28 28) u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4506 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5684 u100 100),Z1341,Z1341⟩,⟨Z2332,Z7149,Z2332,Z2332⟩,Z3102⟩,⟨⟨(R u76 Z594 76),Z5014,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1672 1),Z5839,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z7433,Z2495,Z2495⟩,Z3428⟩,⟨⟨(R u71 Z749 71),(R Z5242 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1923,Z6814,Z1923,Z1923⟩,⟨Z2697,Z7636,Z2697,Z2697⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),Z5282,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u71 Z2016 71),(R Z6845 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2758,(R (R Z7695 u28 28) u52 52),Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4154 u84 84),Z287,Z287⟩,⟨(R u82 Z1121 82),(R Z5619 u32 32),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2230,(R Z6987 u40 40),Z2230,Z2230⟩,⟨Z2923,(R Z7801 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u90 Z472 90),Z4654,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1421 90),Z5756,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2377 126),(R Z7225 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z657,(R Z5070 u84 84),Z657,Z657⟩,⟨Z1736,(R Z6609 u40 40),Z1736,Z1736⟩,⟨(R u121 Z2544 121),(R Z7479 u40 40),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5437 u32 32),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u57 Z2086 57),Z6866,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7719,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4423 u32 32) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5638 u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z7018,Z2248,Z2248⟩,⟨(R u121 Z2961 121),(R Z7824 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R Z4924 u32 32),Z519,Z519⟩,⟨(R (R (R Z1521 u26 26) u29 29) u32 32),Z5783,(R (R (R Z1521 u26 26) u29 29) u32 32),(R (R (R Z1521 u26 26) u29 29) u32 32)⟩,⟨Z2429,(R Z7270 u52 52),Z2429,Z2429⟩,Z3335⟩,⟨⟨Z687,(R (R Z5133 u84 84) u100 100),Z687,Z687⟩,⟨Z1790,Z6741,Z1790,Z1790⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5469,Z976,Z976⟩,⟨Z2157,Z6886,Z2157,Z2157⟩,⟨(R u63 Z2843 63),(R (R Z7743 u28 28) u40 40),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4463 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R Z5669 u100 100),Z1222,Z1222⟩,⟨(R u76 Z2287 76),Z7107,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3046 121),(R Z7845 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4987 u32 32),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1642,Z5812,Z1642,Z1642⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7355 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3386⟩,⟨⟨(R u7 Z720 7),(R Z5174 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1874 38),(R Z6769 u28 28),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2655,Z7619,Z2655,Z2655⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3884,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,(R (R Z5591 u32 32) u100 100),Z1079,Z1079⟩,⟨Z2194,Z6925,Z2194,Z2194⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R Z7762 u28 28) u40 40),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4566,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5689 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),Z7155,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u76 Z598 76),Z5021,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1692 65),Z5848,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2501,(R Z7439 u40 40),Z2501,Z2501⟩,Z3445⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5248 u100 100),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6822,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R (R Z2715 u84 84) u100 100),(R (R Z7650 u28 28) u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5290,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2022 71),(R Z6851 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2767 u125 125),Z7701,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4182 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5623 u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2235,(R Z6993 u28 28),Z2235,Z2235⟩,⟨Z2927,(R Z7808 u40 40),Z2927,Z2927⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4675,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1427,Z5761,Z1427,Z1427⟩,⟨(R u126 Z2390 126),Z7244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3302 126)⟩,⟨⟨Z664,(R (R Z5117 u32 32) u84 84),Z664,Z664⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6721 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2551 121),(R Z7484 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5444 u100 100),Z926,Z926⟩,⟨(R u121 Z2112 121),(R Z6872 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2803 126),(R Z7726 u40 40),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4434 u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5643 u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R Z7028 u40 40),Z2256,Z2256⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7828 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4954 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1580 93),Z5790,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2440,(R Z7278 u40 40),Z2440,Z2440⟩,Z3352⟩,⟨⟨(R Z699 u94 94),(R Z5149 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1808,(R Z6746 u52 52),Z1808,Z1808⟩,⟨(R Z2638 u52 52),(R Z7603 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3611⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1023,Z5475,Z1023,Z1023⟩,⟨Z2164,(R Z6891 u28 28),Z2164,Z2164⟩,⟨Z2855,(R Z7747 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),(R Z4480 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R Z5674 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u61 61),(R Z7123 u40 40),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3059 121),(R Z7849 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4993 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1653 u94 94),Z5819,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2484,Z7377,Z2484,Z2484⟩,Z3413⟩,⟨⟨(R u71 Z733 71),Z5214,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1908,(R Z6783 u28 28),Z1908,Z1908⟩,⟨Z2660,(R (R Z7625 u40 40) u52 52),Z2660,Z2660⟩,Z3672⟩⟩,⟨⟨⟨Z194,Z3939,Z194,Z194⟩,⟨(R Z1098 u18 18),(R (R Z5595 u32 32) u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2210,Z6939,Z2210,Z2210⟩,⟨Z2905,(R (R Z7766 u28 28) u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z422 65),Z4590,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5694 u100 100),Z1374,Z1374⟩,⟨(R Z2347 u125 125),(R Z7164 u40 40),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z3123 u122 122)⟩,⟨⟨(R Z625 u29 29),Z5032,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1700 65),Z5860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,(R Z7446 u28 28),Z2505,Z2505⟩,Z3454⟩,⟨⟨Z787,(R Z5252 u100 100),Z787,Z787⟩,⟨(R (R u38 Z1950 38) u40 40),Z6828,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2719,Z7672,Z2719,Z2719⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),Z5268,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1995 7),(R Z6837 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2744 u61 61),(R Z7688 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1103 82),(R Z5611 u32 32),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2220,(R Z6966 u40 40),Z2220,Z2220⟩,⟨Z2912,(R Z7777 u40 40),Z2912,Z2912⟩⟩,⟨⟨Z440,Z4610,Z440,Z440⟩,⟨Z1385,(R Z5700 u100 100),Z1385,Z1385⟩,⟨(R u62 Z2358 62),(R Z7170 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u93 Z637 93),Z5045,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1712,Z6049,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7461,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5308,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6859,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u62 Z2774 62),Z7709,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4330,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5629 u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,(R (R Z6999 u28 28) u52 52),Z2240,Z2240⟩,⟨(R u57 Z2940 57),(R Z7813 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4702,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1439 76),Z5770,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2404 63),(R Z7253 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z3315 u127 127)⟩,⟨⟨Z676,(R (R Z5122 u32 32) u84 84),Z676,Z676⟩,⟨Z1767,(R Z6729 u52 52),Z1767,Z1767⟩,⟨(R u82 Z2590 82),(R Z7583 u40 40),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5450 u100 100),Z943,Z943⟩,⟨(R u121 Z2123 121),Z6878,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2821 u102 102),(R Z7734 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4447 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1186,(R Z5650 u32 32),Z1186,Z1186⟩,⟨(R u76 Z2272 76),(R Z7063 u40 40),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3022 57),(R (R Z7835 u40 40) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4979 u32 32) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1591 93),Z5798,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2452 u127 127),(R Z7286 u40 40),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3372⟩,⟨⟨Z705,(R Z5155 u84 84),Z705,Z705⟩,⟨Z1817,Z6756,Z1817,Z1817⟩,⟨Z2645,(R Z7610 u52 52),Z2645,Z2645⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,Z5488,Z1056,Z1056⟩,⟨Z2180,(R Z6896 u40 40),Z2180,Z2180⟩,⟨(R Z2872 u127 127),(R (R Z7752 u28 28) u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4494 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1234 u84 84),(R Z5681 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2325,(R Z7133 u28 28),Z2325,Z2325⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u76 Z591 76),(R Z4999 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1659,Z5830,Z1659,Z1659⟩,⟨Z2490,(R Z7421 u52 52),Z2490,Z2490⟩,Z3424⟩,⟨⟨(R u71 Z745 71),(R Z5239 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1920 u102 102),Z6810,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,(R Z7632 u52 52),Z2665,Z2665⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z5274,Z800,Z800⟩,⟨(R u71 Z2010 71),(R Z6842 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2749,(R (R Z7692 u28 28) u40 40),Z2749,Z2749⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨Z1112,(R Z5615 u32 32),Z1112,Z1112⟩,⟨Z2225,Z6981,Z2225,Z2225⟩,⟨Z2920,Z7797,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z467 76),Z4631,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1390 u89 89),Z5753,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7199,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,(R u63 Z3231 63)⟩,⟨⟨Z652,(R (R Z5060 u32 32) u84 84),Z652,Z652⟩,⟨Z1726,(R Z6513 u40 40),Z1726,Z1726⟩,⟨(R u121 Z2538 121),Z7470,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5434 u32 32),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z2081 u100 100),Z6863,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 Z2783 62),Z7715,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4351,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5634 u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z7012,Z2244,Z2244⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7821 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),Z4724,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5777,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z7264,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3322⟩,⟨⟨Z682,(R (R Z5129 u84 84) u100 100),Z682,Z682⟩,⟨Z1787,Z6737,Z1787,Z1787⟩,⟨(R u82 Z2602 82),(R Z7591 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z5466,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2131,(R Z6883 u52 52),Z2131,Z2131⟩,⟨(R u63 Z2830 63),(R Z7740 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u32 32),(R Z5666 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2280,Z7100,Z2280,Z2280⟩,⟨(R u57 Z3032 57),(R Z7842 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4984 u32 32),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1639,Z5805,Z1639,Z1639⟩,⟨Z2467,Z7304,Z2467,Z2467⟩,Z3382⟩,⟨⟨(R u7 Z714 7),(R Z5165 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,Z6760,Z1833,Z1833⟩,⟨Z2649,Z7615,Z2649,Z2649⟩,Z3651⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1072,(R (R Z5588 u32 32) u100 100),Z1072,Z1072⟩,⟨(R Z2187 u122 122),Z6900,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2876 u127 127),(R (R Z7759 u28 28) u40 40),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z386,Z4554,Z386,Z386⟩,⟨Z1355,(R Z5685 u100 100),Z1355,Z1355⟩,⟨Z2334,(R Z7150 u52 52),Z2334,Z2334⟩,Z3105⟩,⟨⟨(R u76 Z595 76),Z5017,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1674 1),Z5843,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2497,(R Z7434 u28 28),Z2497,Z2497⟩,Z3430⟩,⟨⟨(R u71 Z751 71),(R Z5243 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1931 38),(R Z6816 u52 52),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2703,(R Z7638 u40 40),Z2703,Z2703⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,Z5283,Z808,Z808⟩,⟨(R u71 Z2018 71),(R (R Z6846 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,(R Z7696 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z290,(R Z4162 u84 84),Z290,Z290⟩,⟨(R Z1126 u94 94),(R Z5620 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2232,Z6988,Z2232,Z2232⟩,⟨Z2924,Z7802,Z2924,Z2924⟩⟩,⟨⟨Z473,Z4655,Z473,Z473⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5757,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2380 126),Z7227,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z658,(R Z5093 u84 84),Z658,Z658⟩,⟨Z1746,Z6713,Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z7480 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5438 u32 32),Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z6867 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2790 62),(R Z7721 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4424 u32 32) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5639 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z7020 u52 52),Z2250,Z2250⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7825 u40 40) u52 52),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4925 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1553,Z5784,Z1553,Z1553⟩,⟨Z2432,(R Z7273 u40 40),Z2432,Z2432⟩,Z3337⟩,⟨⟨Z689,(R (R Z5134 u84 84) u100 100),Z689,Z689⟩,⟨Z1791,(R Z6743 u40 40),Z1791,Z1791⟩,⟨(R Z2634 u52 52),(R (R Z7595 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3862,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5471,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2159,Z6888,Z2159,Z2159⟩,⟨Z2848,(R Z7744 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),(R Z4474 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z5670 u100 100),Z1223,Z1223⟩,⟨(R Z2289 u100 100),Z7117,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z3047 121),(R (R Z7846 u40 40) u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4988 u32 32),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1649,Z5814,Z1649,Z1649⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7359 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3388⟩,⟨⟨(R u7 Z722 7),(R Z5209 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1877 38),Z6772,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2656,(R Z7621 u52 52),Z2656,Z2656⟩,Z3666⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,⟨Z1080,(R (R Z5592 u32 32) u100 100),Z1080,Z1080⟩,⟨Z2196,Z6926,Z2196,Z2196⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7763 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4570,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5690 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R Z7156 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R Z3119 u122 122)⟩,⟨⟨Z599,Z5025,Z599,Z599⟩,⟨(R u65 Z1694 65),Z5850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2502,(R Z7442 u52 52),Z2502,Z2502⟩,Z3446⟩,⟨⟨(R Z780 u12 12),(R Z5249 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z6824 u40 40),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7651 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5294,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z2023 71),(R Z6854 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2769 u125 125),(R Z7703 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4203 u32 32),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5625 u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,(R Z6994 u28 28),Z2236,Z2236⟩,⟨Z2928,(R Z7809 u40 40),Z2928,Z2928⟩⟩,⟨⟨(R u76 Z479 76),Z4683,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),Z5763,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),Z7247,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3303 126)⟩,⟨⟨Z666,(R (R Z5118 u32 32) u84 84),Z666,Z666⟩,⟨(R (R Z1761 u100 100) u102 102),Z6724,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2560,(R Z7568 u28 28),Z2560,Z2560⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,(R Z5445 u100 100),Z930,Z930⟩,⟨(R u121 Z2115 121),(R Z6874 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2807 126),Z7727,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4435 u32 32),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5644 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R (R Z7029 u40 40) u52 52),Z2259,Z2259⟩,⟨Z3018,(R Z7830 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z532,Z4956,Z532,Z532⟩,⟨(R u93 Z1581 93),Z5791,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2448 u127 127),Z7279,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3353⟩,⟨⟨(R Z701 u94 94),(R Z5150 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1813 u100 100),Z6747,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2640,Z7605,Z2640,Z2640⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),Z5479,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,⟨Z2857,(R Z7748 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),(R Z4482 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),(R Z5676 u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2318 u61 61),(R Z7126 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3060 121),(R Z7851 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4994 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1654 u94 94),Z5820,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2485,(R Z7378 u40 40),Z2485,Z2485⟩,Z3415⟩,⟨⟨(R u71 Z736 71),Z5215,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1909,Z6786,Z1909,Z1909⟩,⟨Z2661,(R Z7626 u40 40),Z2661,Z2661⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3955,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u18 18),(R (R Z5596 u32 32) u100 100),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2213,(R Z6941 u40 40),Z2213,Z2213⟩,⟨Z2908,(R Z7767 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5695 u100 100),Z1375,Z1375⟩,⟨Z2348,(R (R Z7165 u40 40) u52 52),Z2348,Z2348⟩,(R u62 Z3191 62)⟩,⟨⟨(R u93 Z628 93),Z5034,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1701 65),Z5864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2506,(R (R Z7448 u28 28) u40 40),Z2506,Z2506⟩,Z3455⟩,⟨⟨Z788,(R Z5253 u100 100),Z788,Z788⟩,⟨Z1977,(R Z6829 u28 28),Z1977,Z1977⟩,⟨Z2735,(R Z7673 u40 40),Z2735,Z2735⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z5269,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1996 7),(R Z6839 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2745 u61 61),(R Z7689 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5612 u32 32),Z1105,Z1105⟩,⟨Z2222,(R Z6969 u52 52),Z2222,Z2222⟩,⟨Z2914,Z7778,Z2914,Z2914⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4614,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1386,(R Z5702 u100 100),Z1386,Z1386⟩,⟨(R u62 Z2360 62),(R Z7178 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u93 Z641 93),Z5047,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u38 Z1713 38),Z6057,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u57 Z2521 57),(R Z7463 u40 40),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z897 82),Z5310,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6860,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u62 Z2777 62),(R Z7710 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4334,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5630 u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R Z7000 u28 28),Z2241,Z2241⟩,⟨(R u57 Z2945 57),(R Z7815 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4703,Z484,Z484⟩,⟨(R u93 Z1487 93),Z5771,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2406,(R Z7254 u28 28),Z2406,Z2406⟩,Z3318⟩,⟨⟨Z677,(R (R Z5124 u32 32) u84 84),Z677,Z677⟩,⟨Z1770,Z6731,Z1770,Z1770⟩,⟨(R u82 Z2596 82),(R Z7588 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5452 u100 100),Z958,Z958⟩,⟨(R u121 Z2125 121),(R Z6879 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2825,(R (R Z7736 u28 28) u40 40),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4448 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,(R Z5663 u100 100),Z1195,Z1195⟩,⟨Z2274,(R Z7077 u40 40),Z2274,Z2274⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7836 u40 40),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4981 u32 32),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1604 u127 127),Z5799,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2453 u127 127),(R Z7288 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3373⟩,⟨⟨(R u7 Z707 7),(R Z5157 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1820,Z6757,Z1820,Z1820⟩,⟨Z2646,Z7612,Z2646,Z2646⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1058 93),Z5489,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2183 u122 122),Z6897,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2873 u127 127),(R Z7753 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4495 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5682 u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2328,(R Z7147 u40 40),Z2328,Z2328⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z592 76),(R Z5000 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),Z5833,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z7423,Z2491,Z2491⟩,Z3425⟩,⟨⟨(R u71 Z746 71),(R Z5240 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1921 u102 102),Z6811,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2693,(R Z7633 u28 28),Z2693,Z2693⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),Z5275,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u71 Z2012 71),(R (R Z6843 u28 28) u40 40),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2755,(R Z7693 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4139 u32 32) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u82 Z1114 82),(R Z5617 u32 32),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2226,(R Z6982 u28 28),Z2226,Z2226⟩,⟨Z2921,(R Z7798 u40 40),Z2921,Z2921⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4638,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1391 u89 89),Z5754,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u62 Z2367 62),(R Z7200 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z653,(R Z5067 u84 84),Z653,Z653⟩,⟨(R u38 Z1729 38),(R Z6525 u52 52),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2541 121),Z7471,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z909 82),(R Z5435 u32 32),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6864 u40 40),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7716 u52 52),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5635 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z7016,Z2245,Z2245⟩,⟨(R u121 Z2955 121),Z7822,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4908 u32 32) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5779,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2423,(R Z7267 u40 40),Z2423,Z2423⟩,Z3324⟩,⟨⟨Z683,(R (R Z5131 u84 84) u100 100),Z683,Z683⟩,⟨Z1788,(R Z6738 u28 28),Z1788,Z1788⟩,⟨(R Z2607 u122 122),(R (R Z7592 u28 28) u40 40),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z5467,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2136,Z6884,Z2136,Z2136⟩,⟨(R u63 Z2836 63),(R Z7741 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4456 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R Z5667 u100 100),Z1212,Z1212⟩,⟨(R u76 Z2281 76),(R Z7105 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3033 57),(R Z7843 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4985 u32 32),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1640,Z5807,Z1640,Z1640⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7322 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R Z5170 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6761,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2651,(R Z7616 u52 52),Z2651,Z2651⟩,Z3653⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z1076,(R (R Z5589 u32 32) u100 100),Z1076,Z1076⟩,⟨(R Z2188 u122 122),(R Z6912 u40 40),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2877 u127 127),(R (R Z7760 u28 28) u40 40),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z387,Z4558,Z387,Z387⟩,⟨Z1358,(R Z5687 u100 100),Z1358,Z1358⟩,⟨Z2336,(R Z7153 u40 40),Z2336,Z2336⟩,Z3114⟩,⟨⟨(R u76 Z596 76),Z5018,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1675 1),Z5844,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2498,Z7436,Z2498,Z2498⟩,Z3441⟩,⟨⟨Z754,(R Z5244 u32 32),Z754,Z754⟩,⟨(R u38 Z1943 38),(R Z6819 u28 28),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2713 u100 100),Z7639,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5285,Z811,Z811⟩,⟨(R u71 Z2019 71),(R Z6847 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2764,Z7698,Z2764,Z2764⟩⟩,⟨⟨Z294,(R Z4170 u84 84),Z294,Z294⟩,⟨Z1129,(R Z5621 u32 32),Z1129,Z1129⟩,⟨Z2233,(R Z6990 u52 52),Z2233,Z2233⟩,⟨Z2925,(R Z7803 u40 40),Z2925,Z2925⟩⟩,⟨⟨(R u90 Z476 90),Z4666,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),Z5758,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2384 126),Z7237,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z660,(R Z5095 u84 84),Z660,Z660⟩,⟨Z1758,Z6715,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R (R Z7481 u40 40) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z919,(R Z5439 u32 32),Z919,Z919⟩,⟨(R u57 Z2093 57),(R Z6869 u40 40),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7723 u40 40),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4431 u32 32),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5640 u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z7023,Z2253,Z2253⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7826 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4930,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u63 Z1571 63),Z5786,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2434,Z7275,Z2434,Z2434⟩,Z3341⟩,⟨⟨Z693,(R (R Z5136 u84 84) u100 100),Z693,Z693⟩,⟨Z1802,Z6744,Z1802,Z1802⟩,⟨(R Z2635 u52 52),(R Z7596 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5473,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2161,Z6889,Z2161,Z2161⟩,⟨Z2852,(R Z7745 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),(R Z4476 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R Z5672 u100 100),Z1224,Z1224⟩,⟨Z2295,Z7120,Z2295,Z2295⟩,⟨(R u121 Z3048 121),(R Z7847 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4989 u32 32),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1650,Z5817,Z1650,Z1650⟩,⟨Z2481,(R (R Z7360 u28 28) u52 52),Z2481,Z2481⟩,Z3390⟩,⟨⟨(R u7 Z723 7),(R Z5210 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1879 38),(R Z6774 u40 40),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2658,(R Z7623 u40 40),Z2658,Z2658⟩,Z3670⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3903 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1084,(R (R Z5593 u32 32) u100 100),Z1084,Z1084⟩,⟨Z2198,(R Z6927 u40 40),Z2198,Z2198⟩,⟨(R (R Z2902 u40 40) u64 64),(R (R Z7764 u28 28) u52 52),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4571,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z5691 u100 100),Z1372,Z1372⟩,⟨(R Z2345 u125 125),Z7159,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z620 u29 29),Z5026,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1695 65),Z5857,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2503,Z7443,Z2503,Z2503⟩,Z3447⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5250 u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6825,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7663,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5296,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2024,Z6856,Z2024,Z2024⟩,⟨(R Z2770 u125 125),Z7705,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4235,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5626 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,(R (R Z6996 u28 28) u40 40),Z2237,Z2237⟩,⟨Z2929,(R (R Z7810 u40 40) u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4686,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5764,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2396 u102 102),(R Z7249 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u126 Z3304 126)⟩,⟨⟨Z667,(R (R Z5119 u32 32) u84 84),Z667,Z667⟩,⟨(R Z1762 u100 100),Z6725,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2581 u52 52),(R Z7576 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5446 u100 100),Z938,Z938⟩,⟨(R u121 Z2117 121),(R Z6875 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2809 126),(R Z7728 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4436 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5645 u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2267 u12 12),(R Z7030 u40 40),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7831,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z535,Z4958,Z535,Z535⟩,⟨(R u93 Z1582 93),Z5793,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2449,(R Z7283 u40 40),Z2449,Z2449⟩,Z3355⟩,⟨⟨(R Z702 u94 94),(R Z5151 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1814 u100 100),Z6748,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,(R Z7607 u40 40),Z2642,Z2642⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),Z5481,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2173,Z6893,Z2173,Z2173⟩,⟨Z2858,(R (R Z7749 u28 28) u40 40),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z364 71),(R Z4486 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u84 84),(R Z5677 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2319 u61 61),Z7127,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z588 76),(R Z4995 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1655 u94 94),Z5821,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2487,(R Z7413 u28 28),Z2487,Z2487⟩,Z3417⟩,⟨⟨(R u71 Z739 71),(R (R Z5235 u32 32) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1911,(R Z6788 u40 40),Z1911,Z1911⟩,⟨Z2662,Z7627,Z2662,Z2662⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4071 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,(R Z5608 u32 32),Z1100,Z1100⟩,⟨Z2216,(R Z6961 u28 28),Z2216,Z2216⟩,⟨Z2909,(R (R Z7768 u28 28) u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5696 u100 100),Z1376,Z1376⟩,⟨(R u62 Z2351 62),(R Z7166 u40 40),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u93 Z631 93),Z5036,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1703 65),Z5866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z7450 u28 28),Z2507,Z2507⟩,Z3456⟩,⟨⟨(R u76 Z790 76),(R Z5254 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1990 7),Z6831,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2740 u61 61),(R Z7681 u40 40),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,Z5270,Z798,Z798⟩,⟨(R u7 Z1997 7),(R Z6840 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2746,(R Z7690 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4094,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1108 82),(R Z5613 u32 32),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2223,Z6971,Z2223,Z2223⟩,⟨Z2916,Z7779,Z2916,Z2916⟩⟩,⟨⟨(R Z462 u12 12),Z4622,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1388 u89 89),(R Z5703 u100 100),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7195,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u93 Z644 93),Z5052,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u38 Z1723 38),Z6089,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2522 57),(R Z7466 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z5431 u32 32) u100 100),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6861 u52 52),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7713 u40 40),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5632 u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7009,Z2242,Z2242⟩,⟨(R u57 Z2946 57),(R Z7818 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4711,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5772,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2407 63),(R (R Z7255 u28 28) u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3319⟩,⟨⟨Z679,(R (R Z5125 u32 32) u84 84),Z679,Z679⟩,⟨Z1771,Z6733,Z1771,Z1771⟩,⟨Z2598,(R Z7589 u28 28),Z2598,Z2598⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z5464,Z961,Z961⟩,⟨(R u121 Z2126 121),Z6880,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2826,(R Z7737 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),(R Z4450 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u32 32),(R Z5664 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u76 Z2275 76),(R Z7097 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7837,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4982 u32 32),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1637,Z5800,Z1637,Z1637⟩,⟨Z2454,Z7300,Z2454,Z2454⟩,Z3375⟩,⟨⟨(R u7 Z710 7),(R Z5160 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z6758,Z1822,Z1822⟩,⟨Z2647,(R Z7613 u40 40),Z2647,Z2647⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),Z5504,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2185 u122 122),Z6898,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2874,(R (R Z7754 u28 28) u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),(R Z4498 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5683 u100 100),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2330,Z7148,Z2330,Z2330⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u76 Z593 76),Z5012,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1666 1),Z5835,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,Z7427,Z2493,Z2493⟩,Z3427⟩,⟨⟨(R u71 Z748 71),(R Z5241 u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1922 u102 102),(R Z6813 u40 40),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2694,Z7634,Z2694,Z2694⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),Z5281,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u71 Z2013 71),(R Z6844 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2757,(R Z7694 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z268,(R (R Z4142 u84 84) u100 100),Z268,Z268⟩,⟨(R u82 Z1115 82),(R Z5618 u32 32),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2228,Z6984,Z2228,Z2228⟩,⟨Z2922,Z7800,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z470 76),Z4650,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1393 u89 89),Z5755,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7217 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z654,(R Z5069 u84 84),Z654,Z654⟩,⟨(R u38 Z1730 38),(R Z6565 u28 28),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u121 Z2542 121),(R Z7472 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5436 u32 32),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2083,Z6865,Z2083,Z2083⟩,⟨(R u62 Z2787 62),Z7717,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4422 u32 32) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5636 u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,(R Z7017 u40 40),Z2247,Z2247⟩,⟨(R u121 Z2956 121),(R Z7823 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4917 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1520 62),Z5781,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2428,Z7268,Z2428,Z2428⟩,Z3326⟩,⟨⟨Z685,(R (R Z5132 u84 84) u100 100),Z685,Z685⟩,⟨Z1789,Z6740,Z1789,Z1789⟩,⟨Z2613,(R Z7593 u28 28),Z2613,Z2613⟩,Z3547⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3860,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z968 u84 84),Z5468,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2151,Z6885,Z2151,Z2151⟩,⟨(R u63 Z2842 63),(R Z7742 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4459 u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5668 u100 100),Z1217,Z1217⟩,⟨(R u76 Z2284 76),Z7106,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u57 Z3034 57),(R (R Z7844 u40 40) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4986 u32 32),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1641,Z5811,Z1641,Z1641⟩,⟨(R Z2477 u64 64),(R Z7354 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3385⟩,⟨⟨(R u7 Z719 7),(R Z5173 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z6762 u52 52),Z1871,Z1871⟩,⟨Z2652,Z7617,Z2652,Z2652⟩,Z3656⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3883,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1078,(R (R Z5590 u32 32) u100 100),Z1078,Z1078⟩,⟨Z2189,Z6913,Z2189,Z2189⟩,⟨Z2878,(R (R (R Z7761 u28 28) u40 40) u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4562,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R Z5688 u100 100),Z1361,Z1361⟩,⟨Z2339,Z7154,Z2339,Z2339⟩,Z3117⟩,⟨⟨(R u76 Z597 76),Z5019,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1689 65),Z5847,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,Z7437,Z2500,Z2500⟩,Z3443⟩,⟨⟨Z758,(R Z5245 u32 32),Z758,Z758⟩,⟨(R (R u38 Z1945 38) u40 40),Z6821,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2714 u84 84),(R Z7644 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5288,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z6849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2766 u125 125),(R Z7700 u40 40),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4171 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5622 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2234,Z6991,Z2234,Z2234⟩,⟨Z2926,Z7804,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z477 76),Z4674,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1426 76),Z5759,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2386 126),Z7239,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3301 126)⟩,⟨⟨Z663,(R (R (R Z5115 u32 32) u84 84) u100 100),Z663,Z663⟩,⟨(R (R Z1759 u100 100) u102 102),Z6720,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2550 121),(R Z7482 u40 40),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3512⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z922,(R Z5441 u32 32),Z922,Z922⟩,⟨(R u57 Z2095 57),Z6870,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2800 126),(R (R Z7725 u40 40) u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4432 u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5641 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z7027 u40 40),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7827,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4953 u32 32),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5789,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2438,(R Z7276 u52 52),Z2438,Z2438⟩,Z3351⟩,⟨⟨Z696,(R Z5148 u84 84),Z696,Z696⟩,⟨Z1805,Z6745,Z1805,Z1805⟩,⟨(R Z2637 u52 52),(R Z7600 u40 40),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3603⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3866,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5474,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2162,Z6890,Z2162,Z2162⟩,⟨Z2854,(R (R Z7746 u28 28) u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z361 71),(R Z4478 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z5673 u100 100),Z1228,Z1228⟩,⟨Z2310,Z7121,Z2310,Z2310⟩,⟨(R u121 Z3058 121),(R (R Z7848 u40 40) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4992 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1652,Z5818,Z1652,Z1652⟩,⟨Z2482,(R Z7372 u40 40),Z2482,Z2482⟩,Z3412⟩,⟨⟨(R u7 Z725 7),Z5212,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,Z6775,Z1897,Z1897⟩,⟨Z2659,(R Z7624 u40 40),Z2659,Z2659⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3923 u32 32),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1090,(R (R Z5594 u32 32) u100 100),Z1090,Z1090⟩,⟨Z2207,(R Z6936 u28 28),Z2207,Z2207⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z7765 u28 28),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R Z5693 u100 100),Z1373,Z1373⟩,⟨(R Z2346 u125 125),(R Z7163 u40 40),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R Z3121 u122 122)⟩,⟨⟨Z621,Z5027,Z621,Z621⟩,⟨(R u65 Z1698 65),Z5858,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,(R Z7445 u28 28),Z2504,Z2504⟩,Z3452⟩,⟨⟨(R u76 Z785 76),(R Z5251 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u38 Z1949 38),(R Z6827 u52 52),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7668 u40 40),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,Z6857,Z2064,Z2064⟩,⟨(R Z2771 u125 125),(R Z7707 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4319 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5627 u32 32),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R Z6997 u28 28),Z2238,Z2238⟩,⟨Z2930,(R Z7811 u40 40),Z2930,Z2930⟩⟩,⟨⟨(R u76 Z481 76),Z4695,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 Z1433 90),Z5765,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,(R u126 Z3305 126)⟩,⟨⟨Z669,(R (R Z5120 u32 32) u84 84),Z669,Z669⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6726 u40 40),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7578 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5447 u100 100),Z940,Z940⟩,⟨(R u121 Z2119 121),(R (R Z6876 u40 40) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2813 126),Z7729,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4439 u32 32),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5647 u32 32),Z1182,Z1182⟩,⟨Z2269,(R Z7032 u52 52),Z2269,Z2269⟩,⟨(R u57 Z3020 57),(R Z7833 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,Z4959,Z545,Z545⟩,⟨Z1585,Z5794,Z1585,Z1585⟩,⟨(R Z2450 u127 127),(R Z7284 u40 40),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3357⟩,⟨⟨(R Z703 u94 94),(R Z5152 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1815 u100 100),Z6751,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,Z7608,Z2643,Z2643⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),Z5482,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2175,Z6894,Z2175,Z2175⟩,⟨Z2863,(R Z7750 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),(R Z4488 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,(R Z5678 u100 100),Z1232,Z1232⟩,⟨(R Z2320 u61 61),(R Z7130 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3071⟩,⟨⟨(R u76 Z589 76),(R Z4996 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1656 u94 94),Z5826,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2488,Z7415,Z2488,Z2488⟩,Z3418⟩,⟨⟨(R u71 Z740 71),(R Z5237 u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1914,(R Z6791 u52 52),Z1914,Z1914⟩,⟨Z2663,(R Z7628 u52 52),Z2663,Z2663⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4074 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u18 18),(R Z5609 u32 32),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2217,Z6963,Z2217,Z2217⟩,⟨Z2910,(R Z7771 u40 40),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5698 u100 100),Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z7167,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u62 Z3193 62)⟩,⟨⟨Z632,Z5038,Z632,Z632⟩,⟨(R u65 Z1704 65),Z5869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3458⟩,⟨⟨(R u76 Z791 76),(R Z5255 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1992 7),Z6832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u61 61),Z7684,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34689 ok34689)
