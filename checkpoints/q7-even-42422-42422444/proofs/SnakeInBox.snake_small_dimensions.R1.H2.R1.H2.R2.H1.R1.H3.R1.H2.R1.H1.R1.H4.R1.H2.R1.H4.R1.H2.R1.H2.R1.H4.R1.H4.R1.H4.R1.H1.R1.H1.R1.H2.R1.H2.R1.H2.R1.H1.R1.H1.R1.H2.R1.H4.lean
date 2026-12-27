import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182202887) (lf 7453340380972290916390) (lf 90117)) (node (lf 15369281699) (lf 1035951066443415576) (lf 15369281699) (lf 15369281699)) (node (lf 1062970472097464460) (lf 8265096210403906191418) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 91264834125832) (lf 2023651) (lf 2023651))) (node (node (lf 112710479093893) (lf 864791193073483830) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 131955086819440) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189259) (lf 9150611986836148224064) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 7010555458514021908492) (lf 3178761) (lf 3178761))) (node (node (lf 10537312403) (lf 136353133191288) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 1053947873035026472) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 8855491114249139077204) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 828753600967917590) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 126454307012632) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 9150449851752004452406) (lf 12819292335) (lf 12819292335)) (node (lf 131407411765419) (lf 909817292534661156) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473761) (lf 8191102054232423186464) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138823) (lf 136348502523928) (lf 909820588183830570) (lf 1138823)) (node (lf 819750800901554310) (lf 116558702215208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192783) (lf 8486511182484352008250) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 12348686344) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 4362477609) (lf 1053962170041974874) (lf 4362477609) (lf 4362477609)) (node (lf 120410684874907) (lf 125358016594006) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 8191029990041315360788) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279848181766) (lf 123154362794070) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 1035944469373550632) (lf 12953526455) (lf 12953526455)) (node (lf 8634112179769926238370) (lf 1117019159478976598) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408193) (lf 101165136642070) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 864791188308672536) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272048) (lf 9150539923744552026166) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906726093) (lf 666609712007053320) (lf 15906726093) (lf 15906726093)) (node (lf 3441003) (lf 8781559994178788212768) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 119857237549146) (lf 909823887121399856) (lf 2483134469)) (node (lf 58827831861283) (lf 1035927980323160118) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698586323) (lf 1008918479602712640) (lf 14698586323) (lf 14698586323)) (node (lf 1007709) (lf 6272559594774731063308) (lf 1007709) (lf 1007709))) (node (node (lf 3288473609) (lf 1035930178205564986) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 1117021360918298730) (lf 3691405347) (lf 3691405347)) (node (lf 15101304989) (lf 1053967670821339236) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 7453250299084138692628) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1035951068658057312) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 1035951066443415592) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400242012121219142) (lf 8486529217773582450784) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162443) (lf 999881586957221910) (lf 3162443) (lf 3162443))) (node (node (lf 106113677893777) (lf 1035930175722176536) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834057990211) (lf 8855446061760190873654) (lf 47834057990211) (lf 47834057990211)) (node (lf 132507192090855) (lf 82467935666184) (lf 132507192090855) (lf 132507192090855)) (node (lf 3473779) (lf 792723699068698660) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79790579942186610048679940) (lf 105562444922920) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094042149) (lf 954868684588482624) (lf 4094042149) (lf 4094042149)) (node (lf 14832803989) (lf 1053947873035206720) (lf 14832803989) (lf 14832803989)) (node (lf 16510599358) (lf 675616915288408076) (lf 16510599358) (lf 16510599358))) (node (node (lf 10134659219) (lf 1053947874981527616) (lf 10134659219) (lf 10134659219)) (node (lf 12349489316) (lf 954865381221548072) (lf 12349489316) (lf 12349489316)) (node (lf 15101321375) (lf 8412697198885266473044) (lf 15101321375) (lf 15101321375)) (node (lf 3522857) (lf 6493974572352735019030) (lf 3522857) (lf 3522857))) (node (node (lf 8043618172539877081226) (lf 1080992562758418538) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148511) (lf 837769592020877366) (lf 34638576148511) (lf 34638576148511)) (node (lf 16712081637) (lf 82471626653704) (lf 16712081637) (lf 16712081637)) (node (lf 3359063) (lf 7453340374375221149722) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 131955086458904) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 8265006138411358617658) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792661942320) (lf 747687700647411720) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3441021) (lf 765703201487142950) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 105562176487448) (lf 909818389160575014) (lf 155659)) (node (lf 30239321546787) (lf 1080989262411497496) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 8855392020763685584954) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 101166478606344) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1026937273742819412) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905995) (lf 9150639008433912496192) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 14295474325) (lf 981901276328181844) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 13690912808) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 1035947767908483158) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 747680006884605974) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 100059182333976) (lf 4228112411) (lf 4228112411)) (node (lf 35738356260897) (lf 1008918478931623990) (lf 35738356260897) (lf 35738356260897)) (node (lf 1071986469458493610) (lf 101166210785318) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3391845) (lf 7453277327278972731424) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 100066027552775) (lf 855785096081817648) (lf 1204363)) (node (lf 8486322024707295297670) (lf 125354795368488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771728) (lf 8486529196882861523002) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023607) (lf 909831583300042760) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 62125695639569) (lf 1035951070067343456) (lf 62125695639569) (lf 62125695639569)) (node (lf 990912328639266970) (lf 136353133035606) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 828750302298767380) (lf 3211543) (lf 3211543))) (node (node (lf 100065692762246) (lf 126450683002891) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 119852807929896) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382180388) (lf 8412724223781565628506) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749209) (lf 981884780365135896) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 1035927976699150390) (lf 4765294659) (lf 4765294659)) (node (lf 1080994218402152652) (lf 909804095508938760) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3211631) (lf 7010510435711887654948) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10000375941) (lf 126454307012619) (lf 12348604484) (lf 10000375941)) (node (lf 837765199679471754) (lf 864793393506025530) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569875) (lf 1117004870659801152) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 666609715228344332) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 1116994971229945914) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 112162400288808) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 1080990368097239142) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211553) (lf 101165002522644) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 1053967664244621352) (lf 104466155389082) (lf 104466155389082)) (node (lf 16577847527) (lf 8634112177562782056544) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 6493992588950267789338) (lf 3178833) (lf 3178833))) (node (node (lf 864779649745649808) (lf 112163071459352) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027664488512300269574) (lf 8855464076158700388406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 999881586956746760) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 855774093717782564) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1138699) (lf 9060401192) (lf 1138699) (lf 1138699)) (node (lf 11068532865974057385996) (lf 1026926278626541632) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 52232641372183) (lf 8412697187890150195264) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 12349374612) (lf 1026922976333217832) (lf 12349374612) (lf 12349374612)) (node (lf 1843297) (lf 9150566961834990714964) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 720658409120333846) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230805) (lf 1117021359777448042) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732412989545260630046) (lf 8633913996089433210934) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136355549855972) (lf 122054045843464) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359067) (lf 6125057710773940551712) (lf 3359067) (lf 3359067))) (node (node (lf 11476983971) (lf 1026937269984591896) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 9150449853951027707962) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194289) (lf 855774093314916360) (lf 16175194289) (lf 16175194289)) (node (lf 3383707) (lf 792724798580326438) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 116557561364504) (lf 8191264187117543702566) (lf 548883)) (node (lf 56628540153895) (lf 1117019159478976536) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 1080966172667199546) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 101166881308680) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 100064886964278) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 119857237147734) (lf 16040452267) (lf 16040452267)) (node (lf 104576584816600607743361050) (lf 1008922878454530132) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 6124994653782087483412) (lf 3244301) (lf 3244301))) (node (node (lf 30238247673875) (lf 1026937272601968724) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322663) (lf 126457528238120) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772459235) (lf 1026943867054456918) (lf 15772459235) (lf 15772459235)) (node (lf 3506491) (lf 7453250300183650320406) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 116553870016536) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047702560) (lf 1080976072969682998) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7584194667) (lf 101166881873968) (lf 7584194667) (lf 7584194667)) (node (lf 3539301) (lf 909828290536620064) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 102265051504698) (lf 101166881570864) (lf 1597587)) (node (lf 26940786647049) (lf 837769596718497846) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 8634112156672061128762) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 111056043720712) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 954865384912748602) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 1035953269090599012) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869909) (lf 1053962173263200346) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 6125057704176870785044) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 136348502523990) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 131948912230440) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 8486529214475047567450) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 82468070260758) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293657) (lf 1053942375476805656) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929839) (lf 101165002031112) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375473) (lf 747687703466000420) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 136349911965816) (lf 122058139484240) (lf 73735)) (node (lf 8633913991695749628042) (lf 981886983817871418) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 8412670166292385923136) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725))) (node (node (lf 96767761850508) (lf 105562176667712) (lf 96767761850508) (lf 96767761850508)) (node (lf 12282388643) (lf 1008906378532012072) (lf 12282388643) (lf 12282388643)) (node (lf 52232909938767) (lf 1117024662674407536) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 8191264177221939052564) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 1117018060974129252) (lf 120407060603027) (lf 120407060603027)) (node (lf 499771) (lf 1080990361923141672) (lf 499771) (lf 499771)) (node (lf 135805726941351) (lf 9150639026026098540640) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 7453232287984164061210) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880453079184) (lf 1080969471201902616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 9150620988537844842550) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 738678302235164680) (lf 16040943791) (lf 16040943791)) (node (lf 3473785) (lf 909817290051633188) (lf 3473785) (lf 3473785)))) (node (node (node (lf 614411) (lf 123154631229480) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1116998271174115392) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 8412724209487914467392) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7010501415318493364236) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 123158993305607) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 1116994970222805032) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457348640) (lf 8855446078252865290324) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391789) (lf 6493992586751244533782) (lf 3391789) (lf 3391789))) (node (node (lf 121506572181645) (lf 100066027552792) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 7822284278442500816950) (lf 12953575611) (lf 12953575611)) (node (lf 109412288176133265261609002) (lf 792716005641420822) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 738678305187987488) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 1117009263874179096) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 1008918479200059450) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974947) (lf 90165322481672) (lf 974947) (lf 974947)) (node (lf 9060401163) (lf 855785095410728998) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1138821) (lf 125353386082328) (lf 8781442906086034505770) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 100066027552808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 8634058113476532584506) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 104465953177608) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 131951865233494) (lf 1450033) (lf 1450033)) (node (lf 121510733373595) (lf 1080980472492589140) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 675621312529612820) (lf 3244303) (lf 3244303))) (node (node (lf 47832447000599) (lf 1117009264881107028) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 116554004594728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 1053967664244621398) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 792716003158392854) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 126450682626072) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 8412670160794827784246) (lf 106115691389105) (lf 106115691389105)) (node (lf 925805) (lf 111063023444042) (lf 925805) (lf 925805)) (node (lf 3457383) (lf 7453340377673756033056) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 116558702665812) (lf 1071953475719954480) (lf 1409359877)) (node (lf 1400875) (lf 100066027814966) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 9150666026733141884986) (lf 6107619411) (lf 6107619411)) (node (lf 1007723) (lf 5682263784414951669772) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 1008908580172857402) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880016) (lf 1053968767111741542) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832853197) (lf 1035951073288568928) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 828753600833699860) (lf 3522841) (lf 3522841))) (node (node (lf 1261021641035644936) (lf 1117012563415990362) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 94905178124558541550600218) (lf 1053962166686400552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 61029808365607) (lf 9150621008329054142554) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 999881586957139990) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 954865381221548056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042021381) (lf 9150566945342316298294) (lf 55531042021381) (lf 55531042021381)) (node (lf 110620845065368920025317422) (lf 747680004065902600) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3482023) (lf 7453250307880231714852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 102263641554984) (lf 909831583702794302) (lf 1237127)) (node (lf 7315267627) (lf 1053944577855930426) (lf 7315267627) (lf 7315267627)) (node (lf 12544308438262509764628) (lf 9150539929242110165056) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577716415) (lf 6272568601973985820684) (lf 16577716415) (lf 16577716415))) (node (node (lf 3422724115) (lf 1026926277485690944) (lf 3422724115) (lf 3422724115)) (node (lf 12416606373) (lf 1080963973643681832) (lf 12416606373) (lf 12416606373)) (node (lf 12913148743045081579550) (lf 1053958868151484500) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 7453178242589612261398) (lf 3309863) (lf 3309863))) (node (node (lf 6862900449933387776138) (lf 1080990361923141643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 1117024657037197352) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 9150639028225121796196) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 7453250302382673575962) (lf 3424597) (lf 3424597))) (node (node (lf 2885984291) (lf 119860458373144) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 918839889582620730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 87965493886984) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 6494019617145101828134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1663115) (lf 128651921014824) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 123158993797216) (lf 3154468903) (lf 3154468903)) (node (lf 2040021) (lf 9150593972437638709312) (lf 2040021) (lf 2040021)) (node (lf 3482023) (lf 747674508655378444) (lf 3482023) (lf 3482023))) (node (node (lf 46730922074117) (lf 126457528238091) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503578662) (lf 981890277923356712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321377) (lf 8855464092651374805076) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 7453223278585886048278) (lf 3178801) (lf 3178801))) (node (node (lf 990878240020267148) (lf 116558702215192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015911309471) (lf 8412580088802280210486) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407546245291) (lf 765696606900404250) (lf 131407546245291) (lf 131407546245291)) (node (lf 3318163) (lf 747685503637438496) (lf 3318163) (lf 3318163))) (node (node (lf 2751766533) (lf 1026940568519524376) (lf 2751766533) (lf 2751766533)) (node (lf 129757137707210) (lf 1080976073238118458) (lf 129757137707210) (lf 129757137707210)) (node (lf 1007699) (lf 101166210138120) (lf 1007699) (lf 1007699)) (node (lf 10470121496) (lf 101166210482214) (lf 10470121496) (lf 10470121496)))))) (node (node (node (node (node (lf 155653) (lf 100064618266648) (lf 91264163282982) (lf 155653)) (node (lf 15369281669) (lf 1053965465221333016) (lf 15369281669) (lf 15369281669)) (node (lf 129757137707148) (lf 8412670162993851039802) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023635) (lf 999890383049900040) (lf 2023635) (lf 2023635))) (node (node (lf 702640716170477700) (lf 112162400952374) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 136353133330552) (lf 7449600047) (lf 7449600047)) (node (lf 51133398278219) (lf 8855473088855513284672) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 7453277316283856453644) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 1080969471201902632) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 9150639019429028773972) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 747680006079299606) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 128653330300952) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 954875283403079734) (lf 12819292319) (lf 12819292319)) (node (lf 129207851638955) (lf 909817292937314340) (lf 129207851638955) (lf 129207851638955)) (node (lf 3490145) (lf 7453250305681208459296) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204359) (lf 136348770959384) (lf 909820588586516522) (lf 1204359)) (node (lf 1035923583015338118) (lf 10469687336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 8634085135074296856634) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040055) (lf 122058139484168) (lf 2040055) (lf 2040055))) (node (node (lf 1433739) (lf 1035927976698888203) (lf 1433739) (lf 1433739)) (node (lf 7583703081) (lf 1080983767806247002) (lf 7583703081) (lf 7583703081)) (node (lf 999920078253867210) (lf 126457528238166) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 123154631229526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1053958868151468072) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1080992560946430038) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 101165136658454) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 112162400288792) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272032) (lf 981884780365398070) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175177957) (lf 738667307118723080) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 6272640672762163413028) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630618117) (lf 123155772432480) (lf 104465953243198) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1053942378832674870) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 1026932878112227392) (lf 14295916739) (lf 14295916739)) (node (lf 1007677) (lf 6493920523659648335884) (lf 1007677) (lf 1007677))) (node (node (lf 5435957257) (lf 1053944576446644282) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 1117024659453182064) (lf 3959840787) (lf 3959840787)) (node (lf 14832804045) (lf 1080989268585611364) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 828759098391920660) (lf 3293467) (lf 3293467))) (node (node (lf 10404224882845061103626) (lf 1035951066443415563) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 1053965465221333032) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400242012121219110) (lf 8634103170363527299168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 1071939182068891670) (lf 3195211) (lf 3195211))) (node (node (lf 123705863938193) (lf 1053944574500093976) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151012419) (lf 9150593966940080570422) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194347) (lf 82468069883912) (lf 16175194347) (lf 16175194347)) (node (lf 3506547) (lf 7453277329477995986980) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9739988966106397196292) (lf 13691314216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288637453) (lf 105563585953856) (lf 3288637453) (lf 3288637453)) (node (lf 120960574963860) (lf 1080969471202082880) (lf 120960574963860) (lf 120960574963860)) (node (lf 15973728446) (lf 6051225687487578062860) (lf 15973728446) (lf 15973728446))) (node (node (lf 10403094675) (lf 1053947875249963072) (lf 10403094675) (lf 10403094675)) (node (lf 12349489300) (lf 102260353220648) (lf 12349489300) (lf 12349489300)) (node (lf 14967070927) (lf 8486484175180238897236) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 828750302432985110) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 1117021358502264839) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1974501) (lf 87969184874504) (lf 1974501) (lf 1974501)) (node (lf 3408215) (lf 909811792493494298) (lf 3408215) (lf 3408215))) (node (node (lf 11476967587) (lf 136353133035544) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 8412580091001303466042) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792527724592) (lf 765702099425329160) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3473789) (lf 8781415882289246978086) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 13691314200) (lf 91264834388006) (lf 286731)) (node (lf 56627600613411) (lf 1117018059967332376) (lf 56627600613411) (lf 56627600613411)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 855777391849848840) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 954863185889493046) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 1053958871507091540) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 9150666030031676768320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 909804095912099852) (lf 3326217) (lf 3326217))) (node (node (lf 14295408773) (lf 1008922871206674439) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669463) (lf 119860458373160) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913024067) (lf 1053962166686400598) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 8191102048734865047574) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 102258474024984) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1026932877441138742) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062978719843958954) (lf 101166210834470) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3424613) (lf 855785095008075808) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 100066028216374) (lf 101166881472560) (lf 1335435)) (node (lf 26940786663461) (lf 128653330300968) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716473473078771728) (lf 8634103149472806371386) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 4698177544) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 1053965468576858208) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 999919527894007962) (lf 1008926176989413466) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 720657308937617428) (lf 3227927) (lf 3227927))) (node (node (lf 100066162565254) (lf 126453166162006) (lf 100066162565254) (lf 100066162565254)) (node (lf 1531963) (lf 123151745466408) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 8634085152666482901082) (lf 15906676963) (lf 15906676963)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 1008906378532012056) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 1053942375477067830) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 738671705165299720) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 747687702660694052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 128653330538602) (lf 12348686404) (lf 11074117765)) (node (lf 1053937981793255562) (lf 112162669559866) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981901281160872082) (lf 954868679890862144) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 892989) (lf 666609715362562060) (lf 892989) (lf 892989))) (node (node (lf 10805715085) (lf 1116994971498381370) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 954863182198259752) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 1117019165116268646) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 999900282278887444) (lf 3244321) (lf 3244321))) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 1080989262411497512) (lf 102816283967642) (lf 102816283967642)) (node (lf 16040911015) (lf 8855473106447699329120) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 7453223280784909303834) (lf 3211601) (lf 3211601))) (node (node (lf 1008894837821505680) (lf 954868679756480536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 9150611981338590085174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 1071939182068416520) (lf 16175194287) (lf 16175194287)) (node (lf 3408249) (lf 7453340379872779288612) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 5771689995) (lf 106507) (lf 106507)) (node (lf 11068532865973654683660) (lf 1035933477881299008) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 65427317907479) (lf 8634058116775067467840) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 6051252709085342334988) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 116561923891284) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1035930175722176552) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 8412724220483030745172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 8191075027137100775446) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1117024658043895920) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 8855274924974350483510) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925227) (lf 909804098395127820) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 6493992592248802672672) (lf 3391835) (lf 3391835))) (node (node (lf 12013854883) (lf 1035944469373550616) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 954875283671515194) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177905) (lf 90164517175304) (lf 16175177905) (lf 16175177905)) (node (lf 9060024331) (lf 7453277330577507614758) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548899) (lf 9060401176) (lf 999890383050244134) (lf 548899)) (node (lf 56628540137507) (lf 1080992560946429976) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 1116994970223034426) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 96761721257992) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 981884783385329718) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 123155772080214) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825607806998102042) (lf 1026937276964044884) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326221) (lf 6272568606372032331796) (lf 3326221) (lf 3326221))) (node (node (lf 47830433718291) (lf 1035944471588290644) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 128656551526440) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789635) (lf 1035951066443415638) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 828759098526138390) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 119852807553048) (lf 10805829787) (lf 10805829787)) (node (lf 11806208975238779502624) (lf 1117004869988712502) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315742821) (lf 101166881923120) (lf 7315742821) (lf 7315742821)) (node (lf 3359079) (lf 101165807829024) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 105563586355264) (lf 999900284157935664) (lf 1597603)) (node (lf 1333091880732508196) (lf 864791194482769974) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 9150620990736868098106) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 999910174259494920) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 102263641784378) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131954281685166) (lf 1053967667600113764) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510321749) (lf 1080983771027472474) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 6493992585651732906004) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 136348770959446) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 136347495612456) (lf 32439015923739) (lf 32439015923739)) (node (lf 129757741858980) (lf 8634103167064992415834) (lf 129757741858980) (lf 129757741858980)) (node (lf 3342661) (lf 82468741349398) (lf 3342661) (lf 3342661))) (node (node (lf 10625612834976808763408) (lf 1080963973643681816) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897103) (lf 909808493555515400) (lf 62129856897103) (lf 62129856897103)) (node (lf 3408241) (lf 6494019616045590200356) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 100064618266664) (lf 130854232637520) (lf 188423)) (node (lf 3288686629) (lf 1008908581582143546) (lf 3288686629) (lf 3288686629)) (node (lf 12544308438262509879364) (lf 8486457142587358347328) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1933532) (lf 8781316788803793485836) (lf 1933532) (lf 1933532))) (node (node (lf 1204243) (lf 981890280943468608) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1026920777309929512) (lf 12282388627) (lf 12282388627)) (node (lf 105784551419033653416149022) (lf 1008922871206690900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 8781559987581718446100) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 1117018061242564708) (lf 120409073885339) (lf 120409073885339)) (node (lf 532541) (lf 1117019159478976552) (lf 532541) (lf 532541)) (node (lf 1108016365720846502) (lf 9150666047623862812768) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342675) (lf 6494019610548032061466) (lf 3342675) (lf 3342675))) (node (node (lf 1008911880453062800) (lf 1116998268757737496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 8855491097756464660534) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 747685501624123400) (lf 16040911055) (lf 16040911055)) (node (lf 3506553) (lf 8191264186018032074788) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155211) (lf 125353386082344) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 116561924030548) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248573974) (lf 8486511185782886891584) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326211) (lf 7453223273088327909388) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 123158993305611) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 112163071459368) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401323032608) (lf 9150593983432754987092) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440941) (lf 828752501456273430) (lf 3440941) (lf 3440941))) (node (node (lf 720662262378037388) (lf 102265050841112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575607) (lf 864791189785149494) (lf 12953575607) (lf 12953575607)) (node (lf 109412288176133265261412394) (lf 101165137043478) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162463) (lf 6272640670563140157472) (lf 3162463) (lf 3162463))) (node (node (lf 8338730055520019054755) (lf 123151745466392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 1026932877709574202) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 1071946878649925640) (lf 974931) (lf 974931)) (node (lf 123154362793995) (lf 101166210383910) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1204357) (lf 126452897726488) (lf 909828291207708714) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 102265050841128) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 8855419042361449857082) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 12348588040) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1026920779659116598) (lf 1302673) (lf 1302673)) (node (lf 3288719401) (lf 136349911810134) (lf 3288719401) (lf 3288719401)) (node (lf 122610245066955) (lf 1117009269511618644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 675621312663830548) (lf 3260687) (lf 3260687))) (node (node (lf 47830836371475) (lf 1117009265149542484) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 981901273039798312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 1117018059967332438) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 8191147084731138834454) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 128649974317080) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 8486457137089800208438) (lf 106115691389089) (lf 106115691389089)) (node (lf 893029) (lf 130854232744046) (lf 893029) (lf 893029)) (node (lf 3539303) (lf 909815090625675296) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483101701) (lf 10470088790) (lf 909823886718713904) (lf 2483101701)) (node (lf 3959808043) (lf 981884784794615862) (lf 3959808043) (lf 3959808043)) (node (lf 5839151123) (lf 954875284074168384) (lf 5839151123) (lf 5839151123)) (node (lf 1007707) (lf 5903624713299868942348) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 1008908580441292858) (lf 3288473613) (lf 3288473613)) (node (lf 131954281685136) (lf 1080990364876013670) (lf 131954281685136) (lf 131954281685136)) (node (lf 14832853149) (lf 1053965471798083680) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 747678906701889556) (lf 3162395) (lf 3162395))) (node (node (lf 1261025489527685128) (lf 1117012563684425818) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 94905178115550791936065562) (lf 1080983764853276712) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 56631493189671) (lf 8855491117547673960538) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 909809593470238742) (lf 3260743) (lf 3260743))) (node (node (lf 106113677910173) (lf 981886979388424216) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459212463387459588) (lf 8412724203990356328502) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13503521126143666798638) (lf 765694402843820040) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3539313) (lf 828759099465662500) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 102263909990440) (lf 8191264200311683235902) (lf 1368199)) (node (lf 4093992997) (lf 1080966175620202554) (lf 4093992997) (lf 4093992997)) (node (lf 14832804051) (lf 981890277923536960) (lf 14832804051) (lf 14832804051)) (node (lf 16040845503) (lf 6493929530858903093260) (lf 16040845503) (lf 16040845503))) (node (node (lf 1812127763) (lf 1035933476472012864) (lf 1812127763) (lf 1812127763)) (node (lf 12416606357) (lf 1116992771199516712) (lf 12416606357) (lf 12416606357)) (node (lf 15101321435) (lf 1080980466318360660) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 693636811356061718) (lf 3326247) (lf 3326247))) (node (node (lf 8043492070650799079562) (lf 1117019160485757030) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 7084387493895012302902) (lf 35738356244511) (lf 35738356244511)) (node (lf 16712081639) (lf 9150666049822886068324) (lf 16712081639) (lf 16712081639)) (node (lf 3473749) (lf 7453277323980437848090) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 123158993305624) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 7822284280641524072506) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856716849) (lf 87965628104712) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375485) (lf 828755801064947750) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155085) (lf 131950455947304) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 125358017052772) (lf 4228243499) (lf 4228243499)) (node (lf 2040033) (lf 8486529200181396406336) (lf 2040033) (lf 2040033)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795))) (node (node (lf 1243006692703223812) (lf 128656551796842) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512784544503578646) (lf 1008911876090232872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304993) (lf 9150611997831264501844) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 738672807629848598) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489035404) (lf 119857237147672) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325111) (lf 8486367065097252634678) (lf 12819325111) (lf 12819325111)) (node (lf 130307900137643) (lf 909811794976522266) (lf 130307900137643) (lf 130307900137643)) (node (lf 3342687) (lf 747685503771656224) (lf 3342687) (lf 3342687))) (node (node (lf 6778331173) (lf 1035947767908483096) (lf 6778331173) (lf 6778331173)) (node (lf 120960038027404) (lf 1117004870257147962) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007667) (lf 91264028819464) (lf 1007667) (lf 1007667)) (node (lf 2684551175) (lf 999900283486847014) (lf 2684551175) (lf 2684551175)))))) (node (node (node (node (node (lf 286725) (lf 100059182202891) (lf 91264834371622) (lf 286725)) (node (lf 125355399856260) (lf 1080987063388209176) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 8486457139288823463994) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1071947978161569800) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 112162400288779) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 981901277469032532) (lf 11879702699) (lf 11879702699)) (node (lf 51133398278171) (lf 9150620994035402981440) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 116557561380948) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 1116998268757737512) (lf 135802505339063) (lf 135802505339063)) (node (lf 6778806339) (lf 9150666041026793046100) (lf 6778806339) (lf 6778806339)) (node (lf 3473719) (lf 747680006213517334) (lf 3473719) (lf 3473719))) (node (node (lf 6375612447) (lf 131951865233432) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 112162400550966) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1071986469458690250) (lf 792724801734443046) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 10470088744) (lf 8191264189316566958122) (lf 1335431)) (node (lf 1035927981061849222) (lf 119857237147688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791076880) (lf 8855446063959214129210) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130743) (lf 130854232637448) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 1053942377423388726) (lf 1695883) (lf 1695883)) (node (lf 7583834161) (lf 1117012564825276506) (lf 7583834161) (lf 7583834161)) (node (lf 999920078253867162) (lf 128656551526486) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227925) (lf 6125039689778361270292) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 125353654517846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1080980466318344232) (lf 136902151184567) (lf 136902151184567)) (node (lf 13134604257418382426180) (lf 1117021358502264918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473729) (lf 909828289865531414) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 954863182198259736) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 1008906378532274230) (lf 106115624206496) (lf 106115624206496)) (node (lf 16175177933) (lf 765688905285599240) (lf 16175177933) (lf 16175177933)) (node (lf 3539307) (lf 6494001601647080685604) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630683653) (lf 125354795655268) (lf 909831590682116158) (lf 4630683653)) (node (lf 129204361715875) (lf 1080963976596946998) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295916691) (lf 1053954475876499520) (lf 14295916691) (lf 14295916691)) (node (lf 958557) (lf 828743704692031500) (lf 958557) (lf 958557))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 11289668611578869858322) (lf 837769590141796392) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832803997) (lf 1117018065604640868) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 7453277320681902964756) (lf 3326235) (lf 3326235))) (node (node (lf 10404368998033136959498) (lf 1053965467167572064) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466155454634) (lf 1080987063388209192) (lf 104466155454634) (lf 104466155454634)) (node (lf 16040911075) (lf 8855464099248444571744) (lf 16040911075) (lf 16040911075)) (node (lf 3244363) (lf 7453205266386399789082) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454621) (lf 1080966172666970136) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 8486529194683838267446) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192090799) (lf 909809593067159560) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539315) (lf 8781442902787499622436) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740061023700435124228) (lf 116557292929064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865974057386020) (lf 981890282352754752) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 52232641470535) (lf 1116998268757917760) (lf 52232641470535) (lf 52232641470535)) (node (lf 135255903944894) (lf 6493947545257412608012) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12013707411) (lf 1080969472745799744) (lf 12013707411) (lf 12013707411)) (node (lf 101167016476820) (lf 981886979388424232) (lf 101167016476820) (lf 101167016476820)) (node (lf 14967070879) (lf 8634058127770183745620) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 720658408449245206) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 1117021359509012586) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893935505438) (lf 8412553067204515938358) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 2040037) (lf 12349038600) (lf 2040037) (lf 2040037)) (node (lf 3424599) (lf 8191264180520473935898) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 981901273039798296) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 8486367067296275890234) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194349) (lf 792723697592205320) (lf 16175194349) (lf 16175194349)) (node (lf 3506557) (lf 828759099599880230) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 13691346968) (lf 999890383050162214) (lf 548875)) (node (lf 30239724216359) (lf 1053968763756265496) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449747535) (lf 981886979388653626) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 93463186325512) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253963) (lf 100064618528822) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 1080980469271363668) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 116561923457108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 8191264172823892541452) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 1008922871206674443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 123158993305640) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913024035) (lf 1080983764853276758) (lf 6913024035) (lf 6913024035)) (node (lf 3440955) (lf 6494019608349008805910) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 105557411561496) (lf 4228112407) (lf 4228112407)) (node (lf 35738221944865) (lf 1035940076695896118) (lf 35738221944865) (lf 35738221944865)) (node (lf 1071985919098699946) (lf 909818392046288934) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457381) (lf 101165807730720) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 100066027552779) (lf 101166881488944) (lf 1597579)) (node (lf 22542605918217) (lf 131951865233448) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756624) (lf 8855464078357723643962) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2039929) (lf 130849266237448) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 1116992772475125814) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 1080987066341130336) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 1026940575498928218) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 7453205263087864905748) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 131950455947350) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064422427) (lf 125351037157416) (lf 33539064422427) (lf 33539064422427)) (node (lf 15369789605) (lf 8855446081551400173658) (lf 15369789605) (lf 15369789605)) (node (lf 3178821) (lf 855766397270605846) (lf 3178821) (lf 3178821))) (node (node (lf 35736342700049) (lf 1026920777309929496) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570601027) (lf 1080963973643943990) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929895) (lf 747678904554258440) (lf 62129856929895) (lf 62129856929895)) (node (lf 3309935) (lf 747687702794911780) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 128653330571370) (lf 12348686406) (lf 11074183301)) (node (lf 1053944579064422538) (lf 954865386053599290) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 8043735284817523802176) (lf 1744981) (lf 1744981)) (node (lf 761917) (lf 7453151215494289850380) (lf 761917) (lf 761917))) (node (node (lf 11879456909) (lf 112163072041024) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 100061329932328) (lf 1466515) (lf 1466515)) (node (lf 53332690034775) (lf 1080992567120494698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 7453340371076686266388) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 1035953267681312868) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 1117018059967332392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781927) (lf 9150621011627589025888) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 6272640667264605274138) (lf 3244369) (lf 3244369))) (node (node (lf 1008911880453079196) (lf 1035933474257109016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854511622) (lf 8634112154473037873206) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040943847) (lf 765696601867108360) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 90165322760228) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 119855827861544) (lf 221195) (lf 221195)) (node (lf 11068532865974057336844) (lf 1053947876390813760) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 12618104422856248672326) (lf 8855419045659984740416) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 720652910756888588) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 13691347030) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 1053944574500093992) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332555735073) (lf 8486511196778003169364) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326251) (lf 6125057705276382412822) (lf 3326251) (lf 3326251))) (node (node (lf 121506840682645) (lf 1117024658312331376) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691405487) (lf 9150422830154240180278) (lf 106115691405487) (lf 106115691405487)) (node (lf 61030076604459) (lf 909804098797781004) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 738678304382681120) (lf 3440987) (lf 3440987))) (node (node (lf 15235080355) (lf 1053958868151468056) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 112162668986426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124990128) (lf 90164651393032) (lf 132507124990128) (lf 132507124990128)) (node (lf 100064618266635) (lf 792724799251415078) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861528) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1117021358502264856) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 8265123232001670463546) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 909823886718533640) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 981884783653765174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 125354795368534) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350219) (lf 1035944476218802260) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 6493929535256949604372) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 1035944469373550603) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 131955086458920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 1053965465221333078) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 792716002487304214) (lf 3211583) (lf 3211583))) (node (node (lf 10805829783) (lf 123151745089560) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 8043735279319965663286) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 893035) (lf 12349038662) (lf 893035) (lf 893035)) (node (lf 3408231) (lf 999900283084193824) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 13691486343) (lf 7453340386469849055280) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 112162401124406) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5704933443) (lf 8855491099955487916090) (lf 5704933443) (lf 5704933443)) (node (lf 25233924212) (lf 1071967769371164680) (lf 25233924212) (lf 25233924212))) (node (node (lf 1187857) (lf 102263910219834) (lf 1187857) (lf 1187857)) (node (lf 131953275027600) (lf 1080989265364385892) (lf 131953275027600) (lf 131953275027600)) (node (lf 15101305051) (lf 1117012568046501978) (lf 15101305051) (lf 15101305051)) (node (lf 3424537) (lf 7453223277486374420500) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 1035947767908483083) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 1008926169741606952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892455) (lf 8855464095949909688410) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 909809593067552790) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884619280) (lf 1116992771199516696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 124258908455107) (lf 8634058111277509328950) (lf 124258908455107) (lf 124258908455107)) (node (lf 62129856897071) (lf 81369229328392) (lf 62129856897071) (lf 62129856897071)) (node (lf 3441009) (lf 828755800930730020) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 100059182333963) (lf 909831583300091966) (lf 319495)) (node (lf 4094042155) (lf 1026922980091658298) (lf 4094042155) (lf 4094042155)) (node (lf 12544308438262509879316) (lf 8634031095177303195712) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577847519) (lf 6051207673089068548108) (lf 16577847519) (lf 16577847519))) (node (node (lf 1543675923) (lf 1008911878707740736) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1035927976698888232) (lf 12550824099) (lf 12550824099)) (node (lf 12913153249393756454942) (lf 1026937269984608340) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 6272586621870053474326) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 1053968763756265483) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 1080992560946429992) (lf 1564735) (lf 1564735)) (node (lf 16175128805) (lf 9150621013826612281444) (lf 16175128805) (lf 16175128805)) (node (lf 3375445) (lf 828755800259641370) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 116561923440664) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 9150639002936354357302) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 792721498568917000) (lf 16040911023) (lf 16040911023)) (node (lf 3539321) (lf 8781559996377811468324) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1269899) (lf 126452897726504) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 13691486294) (lf 4228259887) (lf 4228259887)) (node (lf 1843413) (lf 8634085138372831739968) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 123158993657952) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 954868679756480552) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321437) (lf 8486529211176512684116) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 738672806824542230) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489084564) (lf 105563585773592) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575599) (lf 8043645207327418089526) (lf 12953575599) (lf 12953575599)) (node (lf 109412288167125515646877738) (lf 101165137092630) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3244383) (lf 6494001599448057430048) (lf 3244383) (lf 3244383))) (node (node (lf 1351717) (lf 125351037157400) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 1035940076964331578) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 765703198936973320) (lf 974899) (lf 974899)) (node (lf 10470088728) (lf 101166210400294) (lf 10470088728) (lf 10470088728))))) (node (node (node (node (lf 1335429) (lf 128651921014808) (lf 999900283755282474) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 105563585773608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 9150566947541339553850) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 12348604424) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 1008926173768187994) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610245066907) (lf 119860458373206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 119855827861590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1008922871206674472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 1053968763756265558) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 8781442895090918227990) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 131948911853592) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 8634031089679745056822) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177963) (lf 909831586185822270) (lf 16175177963) (lf 16175177963)) (node (lf 3359083) (lf 909815091028377632) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630585349) (lf 10470121558) (lf 96762392526896) (lf 4630585349)) (node (lf 3959775267) (lf 1008906382558887990) (lf 3959775267) (lf 3959775267)) (node (lf 6107586627) (lf 112163071639616) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 6051198665889813790732) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 1026922978950807610) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1117019161895043174) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 1080987069562355808) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163))) (node (node (lf 1261025489527668744) (lf 1026943869403299936) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 94905178124557991190806554) (lf 1117012562409111592) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 65428391780391) (lf 9150639022727563657306) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 8191264178321450680342) (lf 3293511) (lf 3293511))) (node (node (lf 123705863954589) (lf 1008908577555300376) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459221259480481796) (lf 8486511180285328752694) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13503521126143398363182) (lf 792716001010696200) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3359091) (lf 7010555471708161441828) (lf 3359091) (lf 3359091)))) (node (node (node (lf 22541666164741) (lf 105562176487464) (lf 8781560010671462629438) (lf 22541666164741)) (node (lf 2885984269) (lf 1116994972639232058) (lf 2885984269) (lf 2885984269)) (node (lf 14295916693) (lf 1026926274868330560) (lf 14295916693) (lf 14295916693)) (node (lf 16510730462) (lf 828744804203675660) (lf 16510730462) (lf 16510730462))) (node (node (lf 5570224147) (lf 1035933474257109003) (lf 5570224147) (lf 5570224147)) (node (lf 12013838485) (lf 864793387331960872) (lf 12013838485) (lf 12013838485)) (node (lf 123710025195679) (lf 1117009263874195540) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424553) (lf 6125039690877872898070) (lf 3424553) (lf 3424553))) (node (node (lf 8043618172539944263818) (lf 1117019159478976523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211743) (lf 918836590779252790) (lf 35738356211743) (lf 35738356211743)) (node (lf 1974503) (lf 9150666050922397696102) (lf 1974503) (lf 1974503)) (node (lf 3490133) (lf 909828290133966874) (lf 3490133) (lf 3490133))) (node (node (lf 3422871587) (lf 125358016593944) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 864793388808405050) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171728) (lf 909815090625380360) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3391869) (lf 7010528451209908797478) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1206973497100812292) (lf 136348502523944) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 126457528680550) (lf 7449468971) (lf 7449468971)) (node (lf 16644833492) (lf 8634103152771341254720) (lf 16644833492) (lf 16644833492)) (node (lf 3547567) (lf 8191102043237306908684) (lf 3547567) (lf 3547567))) (node (node (lf 10182981044251920580612) (lf 131955086458891) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512780695877238806) (lf 1026926274868150312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709958095008) (lf 8634112170965712289876) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195187) (lf 6272640665065582018582) (lf 3195187) (lf 3195187))) (node (node (lf 1302559) (lf 123155772080152) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8633941017687197483062) (lf 12819325103) (lf 12819325103)) (node (lf 131407411962059) (lf 909811795379175450) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 7453232291282698944544) (lf 3408225) (lf 3408225))) (node (node (lf 55528088969221) (lf 1053962166686400536) (lf 55528088969221) (lf 55528088969221)) (node (lf 129756131049612) (lf 954865381355978810) (lf 129756131049612) (lf 129756131049612)) (node (lf 811059) (lf 91264163037192) (lf 811059) (lf 811059)) (node (lf 9060024344) (lf 1071957877524906022) (lf 9060024344) (lf 9060024344)))))) (node (node (node (node (node (lf 548869) (lf 102263641554968) (lf 1071947978161815590) (lf 548869)) (node (lf 1368103) (lf 1035953265466703896) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8634031091878768312378) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 792726996127137800) (lf 1859795) (lf 1859795))) (node (node (lf 918820095354028164) (lf 112162400985142) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879702695) (lf 1008922875233304660) (lf 11879702695) (lf 11879702695)) (node (lf 51133398212635) (lf 8855491103254022799424) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 999900281742016524) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 981901276059746388) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 116561923440680) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806307) (lf 1026940568519524438) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 7453232285785140805654) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 136349911810072) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 981896881167351862) (lf 1581121) (lf 1581121)) (node (lf 1071986469458690218) (lf 792724802137096230) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3375461) (lf 792721500045443104) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 10470121512) (lf 8781559999676346351658) (lf 1597575)) (node (lf 1035927981531652230) (lf 123155772080168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513271052884099088) (lf 9150593969139103825978) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023655) (lf 104458168549384) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 1053942377691824182) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 1026943870812586080) (lf 62126769446953) (lf 62126769446953)) (node (lf 999920078253801626) (lf 131955086458966) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 6493974571253223391252) (lf 3162391) (lf 3162391))) (node (node (lf 86871553228934) (lf 126452897726550) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 1117009263874179112) (lf 16711688377) (lf 16711688377)) (node (lf 13134604257418382426148) (lf 1117024657037197398) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506497) (lf 101165136740374) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 100061329932312) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 1026920777310191670) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676941) (lf 792710503452475400) (lf 15906676941) (lf 15906676941)) (node (lf 3162479) (lf 828753601907441700) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630814725) (lf 125354795688036) (lf 999903583229689918) (lf 4630814725)) (node (lf 129205167022243) (lf 1116992773615976502) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569923) (lf 1080976073640771648) (lf 14698569923) (lf 14698569923)) (node (lf 958525) (lf 7010429357724455305228) (lf 958525) (lf 958525))) (node (node (lf 5436088337) (lf 1080966174479351866) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 864791188308672552) (lf 1499315) (lf 1499315)) (node (lf 14832738461) (lf 1053968770332967014) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 909828289731313684) (lf 3178785) (lf 3178785))) (node (node (lf 10404369013426501148682) (lf 1080987064931844192) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 104466155454618) (lf 1035953265466703912) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007335) (lf 9150612004428334268512) (lf 15504007335) (lf 15504007335)) (node (lf 3342667) (lf 6272631660065350516762) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454609) (lf 1116994970222805016) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 8634103147273783115830) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 82468740972552) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 909828290805055524) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098951421958) (lf 116557561364520) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11068532859376584917004) (lf 1008911880117026880) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 47834326425623) (lf 8265123235300205346880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 828747003226963980) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1080969473014235200) (lf 14161191059) (lf 14161191059)) (node (lf 11946721428) (lf 1008908577555300392) (lf 11946721428) (lf 11946721428)) (node (lf 1008928926708908190) (lf 8855419056655101018196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 7453205264187376533526) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 8486340043499488362550) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2040049) (lf 8254963720) (lf 2040049) (lf 2040049)) (node (lf 3490135) (lf 8781559990880253329434) (lf 3490135) (lf 3490135))) (node (node (lf 15235063971) (lf 1008922871206674456) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 8633941019886220738618) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192107185) (lf 101166075904008) (lf 132507192107185) (lf 132507192107185)) (node (lf 3539325) (lf 792724798446108710) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 909818389563260966) (lf 286739)) (node (lf 56628003282983) (lf 1080990361923141656) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 1026922976333447226) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 909820588183601160) (lf 991349) (lf 991349))) (node (node (lf 385055) (lf 100061329932299) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1117009266290393172) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 981901280690258004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 8781559983183671934988) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 125358016593960) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 1117012562409111638) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 828755799991205910) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 13690535960) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047702576) (lf 1053954475205410870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1941613) (lf 909818392448942118) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 101165807747104) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 100066028249142) (lf 909828291610361904) (lf 1335443)) (node (lf 26940786663433) (lf 136349911810088) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 111055641034760) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 112162669420602) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1117015863360159840) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510321755) (lf 1035947774753685594) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 8191075026037589147668) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 131950724382806) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576115755) (lf 126450683002920) (lf 34638576115755) (lf 34638576115755)) (node (lf 130307497681061) (lf 9150593986731289870426) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195205) (lf 7453340372176197894166) (lf 3195205) (lf 3195205))) (node (node (lf 53328528744465) (lf 1035927976698888216) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 1116992771199778870) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929871) (lf 792714901499052040) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342703) (lf 7453232293481722200100) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 136349911933048) (lf 111063023091786) (lf 1105927)) (node (lf 1053944578863022218) (lf 102265051070522) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 8265096213702441074752) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020074998952721350716) (lf 666609716033650700) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 981884780365135912) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034767) (lf 1117021364139524202) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293473) (lf 909808493958610964) (lf 3293473) (lf 3293473))) (node (node (lf 102814874558611) (lf 1035953265466703883) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362575931) (lf 1053968763756265512) (lf 4362575931) (lf 4362575931)) (node (lf 131407143526567) (lf 8855491120846208843872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293521) (lf 828753601236353050) (lf 3293521) (lf 3293521))) (node (node (lf 8265006124671624773776) (lf 1053947873035026456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 8855473083357955145782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 909811792090447880) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 1071946878650204196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 123154362794024) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1080969474155085888) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 9150566950839874437184) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3252619) (lf 7453205258689818394636) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 119860458774618) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 1080966172666970152) (lf 34638307680279) (lf 34638307680279)) (node (lf 1585320401457348688) (lf 8634085149367948017748) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375405) (lf 6272631657866327261206) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 10469310488) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405471) (lf 918839889314185270) (lf 106115691405471) (lf 106115691405471)) (node (lf 109412288176133265261609034) (lf 720658412006014998) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 7453223284083444187168) (lf 3473755) (lf 3473755))) (node (node (lf 12013887651) (lf 1080980466318344216) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 981896881435787322) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007735) (lf 909817289648668680) (lf 1007735) (lf 1007735)) (node (lf 116557292929035) (lf 8781442903887011250214) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1106053) (lf 123154362794008) (lf 7453277332776530870314) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1117024657037197336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 8412697184591615311930) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1071953475719790600) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 128653330301014) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350171) (lf 1053958874728317012) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 828744804740546580) (lf 3211535) (lf 3211535))) (node (node (lf 47830836387863) (lf 1053958870366240852) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 136353133035560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 1035953265466703958) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 7453277321781414592534) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 125351036780568) (lf 12819112095) (lf 12819112095)) (node (lf 1441187618913386528) (lf 8265096208204882935862) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7584194661) (lf 111063023394890) (lf 7584194661) (lf 7584194661)) (node (lf 3424615) (lf 1071957877122252832) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 13691486347) (lf 96761721421872) (lf 872488965)) (node (lf 1333091880732491784) (lf 954863187030343734) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5704933395) (lf 9150639005135377612858) (lf 5704933395) (lf 5704933395)) (node (lf 2039993) (lf 5534689831825006821388) (lf 2039993) (lf 2039993))) (node (node (lf 1140957193) (lf 981886982677020730) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 1117018062383415396) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832853205) (lf 1026943874033811552) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 6494001592850987663380) (lf 3490073) (lf 3490073))) (node (node (lf 1261025489527685140) (lf 1053962168901124186) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 94905178124558541550665754) (lf 1026940568519524392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61029808365639) (lf 9150612001129799385178) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 82468741365782) (lf 3211591) (lf 3211591))) (node (node (lf 10625756967207516225552) (lf 112162668757016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021443) (lf 8855419040162426601526) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076833871) (lf 999880487445102600) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457393) (lf 7010528450110397169700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 100064886702120) (lf 909831583300108350) (lf 581639)) (node (lf 3288686605) (lf 1035930179346415674) (lf 3288686605) (lf 3288686605)) (node (lf 12544308434414017740820) (lf 8855392024062220468288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577847487) (lf 6124994649384040972300) (lf 16577847487) (lf 16577847487))) (node (node (lf 1812111379) (lf 1026926277217255488) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1053942375476805672) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393488019486) (lf 1035944469373567060) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 828747003898052630) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 1080990363466727526) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 1117021358502264872) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711999717) (lf 8855491123045232099428) (lf 16711999717) (lf 16711999717)) (node (lf 3391829) (lf 7010528444612839030810) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 13690912792) (lf 2617548835) (lf 2617548835)) (node (lf 12175328519692063694858) (lf 9150666024534118629430) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8855513644349823500462) (lf 101165807435784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3187075) (lf 1071946878650286116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1400971) (lf 126450682626059) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 119860458913882) (lf 7449485359) (lf 7449485359)) (node (lf 16711950549) (lf 8855446067257749012544) (lf 16711950549) (lf 16711950549)) (node (lf 3449251) (lf 828753600296828940) (lf 3449251) (lf 3449251))) (node (node (lf 46730922074131) (lf 125358016913508) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437260579116744491030) (lf 105558888153128) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025212065) (lf 8634103163766457532500) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 738672806958759958) (lf 3522861) (lf 3522861))) (node (node (lf 990879889489084556) (lf 13691486232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575583) (lf 8265006136212335362102) (lf 12953575583) (lf 12953575583)) (node (lf 131407546245323) (lf 82471627128854) (lf 131407546245323) (lf 131407546245323)) (node (lf 3277151) (lf 828753601639006240) (lf 3277151) (lf 3277151))) (node (node (lf 55528088969251) (lf 126450683002904) (lf 55528088969251) (lf 55528088969251)) (node (lf 130305886871693) (lf 1053954475473846330) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007715) (lf 792724797103849480) (lf 1007715) (lf 1007715)) (node (lf 10469179403) (lf 909828290939273254) (lf 10469179403) (lf 10469179403))))) (node (node (node (node (lf 1597573) (lf 131950455947288) (lf 7453340383171314171946) (lf 1597573)) (node (lf 127005875298467) (lf 13691486248) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 8412724206189379584058) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 111063023042568) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1026920779927552054) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 1026940572277702746) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 123158993305686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 675621313334919188) (lf 3326223) (lf 3326223))) (node (node (lf 84023517438318590189256710) (lf 119856096297046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1026937269984591912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 1080990361923141718) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 855785094336987158) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 136347495235608) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 8855392018564662329398) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726117) (lf 909831586588475454) (lf 15906726117) (lf 15906726117)) (node (lf 3391851) (lf 8191264183819008819232) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 119857237516378) (lf 1071953475719970864) (lf 1409392645)) (node (lf 7181131819) (lf 1026920781068402742) (lf 7181131819) (lf 7181131819)) (node (lf 102157552558725185994768402) (lf 981896881838440512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007725) (lf 6124985642184786214924) (lf 1007725) (lf 1007725))) (node (node (lf 2214731785) (lf 1035930175722176523) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1080992563899269226) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 1117015866581385312) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 8191102047635353419796) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1026943867054456872) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808136231) (lf 9150666044325327929434) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 8781559988681230073878) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454623) (lf 1026922976333217816) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 8634085132875273601078) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503516619794991923246) (lf 101165136265224) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391859) (lf 792723698934480932) (lf 3391859) (lf 3391859)))) (node (node (node (lf 22541666230281) (lf 105557411561483) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315218445) (lf 112163072213056) (lf 7315218445) (lf 7315218445)) (node (lf 121510330785941) (lf 1035933474257289280) (lf 121510330785941) (lf 121510330785941)) (node (lf 16510730430) (lf 7453160222693544607756) (lf 16510730430) (lf 16510730430))) (node (node (lf 5570256915) (lf 1035933476740448320) (lf 5570256915) (lf 5570256915)) (node (lf 12416491669) (lf 112162668757032) (lf 12416491669) (lf 12416491669)) (node (lf 15101321423) (lf 8265123246295321624660) (lf 15101321423) (lf 15101321423)) (node (lf 3457321) (lf 6272613643467817746454) (lf 3457321) (lf 3457321))) (node (node (lf 8043618171440365453450) (lf 1117019160754192486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 7822257256844736544822) (lf 34638576148527) (lf 34638576148527)) (node (lf 2040039) (lf 9150666053121420951658) (lf 2040039) (lf 2040039)) (node (lf 3539285) (lf 999900282681540634) (lf 3539285) (lf 3539285))) (node (node (lf 6644097059) (lf 126457528238104) (lf 6644097059) (lf 6644097059)) (node (lf 129206509478091) (lf 8043645209526441345082) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171696) (lf 999887084514967560) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3416479) (lf 7453250308979743342630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 837769595577647158) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 128656551936106) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 8855464081656258527296) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 1243039678052057092) (lf 136353133158520) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512784544503480342) (lf 1035933474257109032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1859683) (lf 9150621005030519259220) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6494001593950499291158) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 125354795368472) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 8855301946572114755638) (lf 12819325087) (lf 12819325087)) (node (lf 131407411962027) (lf 101166076616740) (lf 131407411962027) (lf 131407411962027)) (node (lf 3440993) (lf 747685504442744864) (lf 3440993) (lf 3440993))) (node (node (lf 6778298373) (lf 1026943867054456856) (lf 6778298373) (lf 6778298373)) (node (lf 1062970472097464460) (lf 8043735281518988918842) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111830139851395718072385586) (lf 909818389160312840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 2684551179) (lf 855775193229410342) (lf 2684551179) (lf 2684551179)))))))
set_option maxRecDepth 524288 in
private def p34020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5a8eed02f045e387a8edc6030cc147667fb82f31e491d1e38e8746a3af1a348eac7d70d75474e0f08204a2ab4554121508580ee42128e8c0c90816025234dc69b0129465e02a9196a35302f489b469980a2025402886990f8e1aac8d4811ca39f176c21351cd871606ca8e5c06f228d472639a86808ceb01440388675236d471e04a87430d2d46b61d791aca24b449404a51c584f243ba8e1c7370e871f643a151c180ee0a1405943f180f20fc2893c095224e047a1f9c07907e546fe02d8287016546ee0c4806d237546f617986d8a377036c1799146a373090c0078142a36f101c02883af079546d602883caa36346c404a51b38e92109a8d8c6992296019234fc69f012946be0288133023d46b62b683d8a3570d5c0d951a985d60882849c4eb2125469e8a5874c8cdf01443375179826645e28d2c6950129468e8798218a333466404a47bf8fbe1efc2ff51a180a208b401d8060a33f0cc41b1519d826602fc11782730db1466e275842aa20305f404d80ad0b7a0d9c2ec838705711b66028912d0ef21b6410b800f000a4402896c0510d121abc8965125a24a086a8ccc69b0e331eac38c519781b6061c037833105e6050c8c091290d7d442600a8095221219aa8cac0e105c5464e3bc86eaa32301640d181268e631f1c398518f8bd2425a8c6c0e122ad1cfe38e873ea31717a415c51898d2e02528c3c331221702548858142a127025421590930d29461601c8051017e018c8add15b01f5460e8b68396a29b45340d9511983c244628c0c0db023945fe2578439099a123a873c05b21cd45f61a982a1072d45ee15082a3190d1c2e3ef870aa2f3014405f81810366047489486caa2ef1eac374517586420c628b9c7510e3a1a4a8b8c0cd056145be03980cd227945b63e687228ce319c43a8516b83ea0b9a8b4c287044118c631891678c9e1f2c3ef87dc8dbf1ee436f47a98f5216fa876c09521da018a319c60f086612c4319467b8cf61d72873c28721cd1dae3ef876aa2cb0a9c1c75163a2521b9a3e6c7cf0f991a7634e8094a2c30c841d1475781ea0b8a384c7df0ead19fe1c7867f0e11457e0e283a4a2bb032c875515b8d461f64341515780b206848ab515985be05d28abc3030249455604a91090dc91b8e3eb86e2a2a70e1c155515183b614fc10e514f8f8e1b528a6c6cb22971f1c342514380aa08bc8a15149826606ca8a3c053012a449c09151458fd21c228a1c03900c11a3e3ec868ea11317fc32790890f79450634a86e3012a0504121513f8a4e43de2ff90f70f0d44f60258082a2771f643725125a24a1b5289cc055226144de0bf9121812a01f434a87d70d1919d639f8671812a19d434f46698da21b6433486710d021cf489047398d320252337c0950d2a1a64334866f0d021ce4890d12100c944d604a83cb0d3244ce3e38738a263076c10c512f81b6448a896c06100060472895d1270129448e8918094a2531f1c35551278d5644963e38698a2471a6c855811c8df719c437d5121800e0f2a875c07302d643aa88fc7d70d4d4476030911b812a43b68768680a2330a4c02d83010441445e3d586c0a22b0c041705113870e06ca87ed0fd0da144460c3811ca21f1f5c368510d8fb21af239ac7d70e69442e35e91098fb21a5a883c6c70369057603a815ca20b026c158510381c20492356c6ad0f561b5a880c11d00c243fe35390fd8fae1a0287dc1b301f61b2487cc7d90d4543de3f487bca1e301dc87850a180f2428287ac6710db11e7e3ef879ea1e71b6404a86710d3943c6147824ca1df076c10b50ed8fae1a52875c049010543a602d829321cf078411050e580b60a4c0f082228f6f177c33cc6790f6d058603a81608e0f171c32f467d8cfa1c1a871c1eb03da1832861c4c7218518ce22a875d0c6619ee33d87d2a1c3185c31750cfa19e1c2233bc7cd0cee1c8c1c750df858e0b8a38fc64d072119fe33f871ea1bb1c7c37fc7e90dfd436e25c8652a1b3046417d47598f9e1d6286bc6230cbd435626f90caa1a7046409b46b78cf61ada388c7710f0a1c42868c7550ed31fa43b450cf8fd21f223b0c7e90ec143361a3834905aa092a865c2af055a02ca864c02f00621482863c4c700fe070c0bb50c583e20a4412550c3838201fc0bb50c18c4242fe08c846ea17b0a3c12450bb851a092a85cc4c30b4e0fe285bc5a109720f941fc50b58f9a1f3c3bf50b38c2610c422941e583ca078c1a550b1868e0d2c03b81e3051e092a857c371068d42b604f80af039542ae3d586aca1530b2417050a7814a02ac01a50a58c9e1e2c3e787e0a14707940f3860ca143106c1f9509f883e02ca84ec0e70895426e0cc84e68ee71f5c3b9509981c204320e9c4bf080507360e9809b0399425e067839f05714256212873521271f5c3a444f78332072c27b8652a123193c1c787dd0fbe1c82847c203040200d2846c4c70ca5422e327876921131fa43ed50878af24216148824ca10707a412450818c1e18c4293907f8f961e263ef8788a0fb099483dc64f0dea1ee43f15079897e194a83bc4af091d41d630786190c6541ce078815a8c6b183c31a50718c1e41be30d8632a0db29bc1a78a5aa0d7110c2228034a0d316545aa50678b320a942f150658c7a0afc1ab834f0669418e257863b099a10e42465061854a1664132505f842208ca317c60f0c5d) (ReplayFast.packedGroup 6 0xf2a1eac07107a90f2602b83c8879f015c1e743cd80ae0f320a3c06d028d087602a821c8433015410c421b80aa086a091c0530245047e029811e8243014c090411d80a604721e9c07107a50f5e03883d680fb01ac03e44578c26115a22cc61308b111563098454848701bc12143d980e20f6219ac63d0669124631d8490891f18ec24747ad8c7641da19ec63d06790cee31e833a867318f419c43378c7a0cda229c61308a51e9e1a990608a53184429445258c221492293c6110a4d1e5e3e787968ecb1f3c3b247038f9e1c0a36ec7cf0db91ad63e786b48f171f3c3c547a38fbe1f12378c7df0de11a963e386a48f0b1f5c8d246678fae199a3a0c7d70f4d1cae3eb87408e531cac39447138e561c4a37bc72b0ded1b8639586e08d731cac35c47838f0a1e0a3b8c7850ee11d9e3c287668ebb1e143ae479d8f721e8a3ccc7b90f311e363dc878c8ce71fa433947938fd21e7238ec7e90f2510fe38e843e8f571c743d7477b8e3a1dea3a8c71d0ea11cce38e87328ef31de43d647778f561dda366c7ab0d990b163ec82c48cd71f64335472f8fb21cba327c7e70c9d1f6e3f2864e8f8b1f7432747c38fb6193a3e0c7e30c9d1ef63f0864e8bff1f142ff47538f8617fa37ec7c10bfd19ce3de85fe887f1d4c21f42c58dfa0b1200ac673002919ae33580148ccf199c00a5131817e01448a651118662062413d8362a1df01440bf80c1026a08bc01c914ca18b01548e250bd81b6014c88850bb80b645a2843c63b22fd420e03b90c4a0e701dc85d46d180ee42f21f6c07907d9021e0398086810b01cc042422180b608821f7c07907dd08a602d8228844b016c112422380b6088a113c05b044d094603b8250849301dc124424b80ee092a126c07704991af603b9082849f01dc12746bb80ee421a096c0590259049e02c81268d4701d4839415b80ea056a0acc07502b1057e03a815e812b025435e9001206a47447cc8f61203e367c6ce8e29087a47fc766468584a63f2c16f9044887b08bc062817f03b601b4139805501ae04d48f9803922860e3434086830d0a1f5c3ec87c70cce1aec36886a30d9600549028145226243bc07e81b50a1610f4199861f04b212cc844520984ba0b7c7e1514da29a0182903c03722070b7c73946f5818200e406b86f48dd7065402c91028d7b025435e8f5b1fd6405c0368189066209fc0ed82430dd61de4361920523fe3b12902c06d01ae050a092c059032a422c09246bd812a1af47ac8fdf1c1e06248e88f83071647cc8ff8ec0a407147401a51ff81c204a602c8128a3ef0b7c7dc51eb81821bd68ad91428dcb1ee437a46bd812a47dc02c86bd0dca373c7a291ff23d63a8a900c2df1e9547fe1c5818323e7030409a914d228546e636581b28dcb01648dc86e523d7038409451b984ea076c06b86968dcb09d403781db0662090c37287d90e2a06248f98eac8d7b01bc13a8f511efa0624198838b23d61f6435e86e5237147f609a86c1036547ee0609142a3ef02548e8c195025701640955181840a45062d38652a1d7032c041c0730105422e069869780de062419886968d8301bc36686c90f561f6437486bd23711a9e0368189066209fc0ed82f323ed1a5e12186eb0ef21b0c0a143c3831201541799180812b025434b9001206a3d8480f8e291e5e41141e1813302623e648ae8ecc87871b041e191d0865b036c0c380c100da1a0434287d70f8e1a9c35d86cb235e050c0da832d04b2418c257908a8787036c06081db00da08bc13980550072450c34087d70cce1b448a0801504320f0c82b46c1818208bc36090eb1f314746766825323f11a568e8840b09d61a543eb86c70e9206e41528428a1d704cc06d818700da01540a286bf0f8e1a1403346c181961b0409890eb1d991b0606d81870d8147e616f8fca8d830304036915d1d9a450c34087d70d76051234bc0950d2e3fac7ef8dff1ea23c1c03783310312036c3608142a3d71c541b251cd85be3eba89ec06f00e6090c0ec913d1f5d1b0606d818901820cc403782750d7e1af436087c70fb21eac35286c90dd2090c00291eb1efa04cc8e651ef85be3af28f5d15d1d7a04c407d46ab81b60624198806f0d56050a8efc71b06d146668cc83688d57014435f87c70d56460409981311efa457475e4697812a015413f91df05e63b6478b8f1100da062419881db04861b9437587d90ef21a5c38a86c323d63cf48f78ee723e70e2c1b251ef8312032c0cc91ef070e0724036816b0286035c74e51ef84fe0d928f5d1d11e75477e13f91df1b9e3d6c76c80c1045e06348ce86d91e8a04c48ae8ea2a3bf09fc036818923f2477a8f2c2df1d89477e0c4827f202e3c44707919d045e03047c186d58db204c48ae8ec08cdb066427c81ca812b47bc8ef91eb23de47940c4806d00aa09fc8f98e15202e3c5c741833103b6036c05b803704861b9c37287c70fb219b436a8697002a087404a83c3207547ce13f818900da47cc8fcc33103b647de12191f58dca1f6438a8368a3e73c447078e7f031209fc060822f0db204c4760901b05be098c7dc51f1882a40828f7d035203e47b612b8e88a3d73d6c8f4ce6904ae3d628f3c5c30cc5477e8ef91e59fd63f7c8f1c2571cf545de8bb86c0a3bf0bcc78b8f1104ae397a38dc7790e35467e13f80550312467c8ef90eea3c30da48efc6d50f8e)) (q (ReplayFast.packedGroup 6 0x441a8d2c785236545ee38985fe8d9f02541c68e6f0d9e094c8f15153881238ba8a6c1a509cd44f620685db0d3a39ce3bc85ba8d9f05fc0ed82711ce6026c6d98e3101ae45dc19586cf0df704bc89e46d78d8e06da367c09b013a03140bf805504e201bc36b8385070e06cc36386cf0f0a176c20591a48daf0bac18186d71b891b3e04d809d04e21b3c36386fb22a647d281ad1df070939ce12981a71bde012c8dd80829cdf0e3404a84291cde08bc8f74e6f845e3774117822b032e032c8ee839b039237bc0b7804b0ca602142d085a522f5397e0b581c88deb0b241a544298dea10a412b8e6e88531bd4214838d012a39cc04e903523e647f406082710736463412b819703b601540378e8b1cbe061c06d917706560e1417590c521ea1a74746c40b081a453474651fda3e6065c12b8e4d026245a472f5035a3e6094c0cb80c104e20e6c8fa868100c2481c81a51f583b6443c371821704860bac1958384a06b03048fd8061006e3932739c6f51ce640d28f9c2571d0939ce12b82531ce60b7c742514d8cb63a3a81ac09504ae1bd47428197073645fa37ac429012a453437a91f3206a3ab28f9c1311dce46747c846f5a29a1bd481acf9104a640d28bbc14322ee090a37ad14d08520e3437a8eaca3473e74206840b1f42196c7cf514d88520e3404a914d23e6457476381311e4a065c8d1830d05c547ce065819701820154138806f073607440e4816b22d247cc01c813109f23cec79e818b081646c28f9ce9d1d9e13a40c384f91da2102c8f8c7850e921f7a8a6d14d23e1468e8d1812ca3e3457437a8ec6a29b032c0cb839b03a20724260816b229a3ad612986f51d6910a621491ef84ae36a28f6ce1f23c70b7c6f7442988523772877d0ef0dcd10a621480c91c61477e14b865c885302541c682531bde387c0658197073607447188429227b45a46e2442989d20e6c0cb81db00aa09c4037818709f238cc205869d0f0a43d43a4821708520bac2ed8e35052e44f41c251d187520f2a8e7c197039147162cb87a2a37702142638174a36b1d2421251af881610348d251ad8b42194a8d2ce330cb638d28a6d14d0ca5468e07582e29b1f169c84646d7a18a1ab485e438d812a1b5c7be838d1bfe3fdc8d181351b1d468e6ff82311fee3ebc3e391ee8ecf1d9c3a946a18d4203ea8cec3032337068409551858d221a9407d438d8dae3df41c68dfe9b1f3af4099918d1e0d0e361c68ff69b1b05fc01c9130871b0e3475e825323990cb606d813302fe1a048ea832d02890e3602880c502fe363c6c6827100de04d406b803900c244c434086830d0e0e348ea878521f21b340a280fd036a10cc25884cf091a1da412c87c28daf1b5c8f1517f839207442608178a2d30c0c095515b8c9e1ca41c846d7812a1b5c8ae8ebd1fee035c17583031e0e37fc0988039217a1aa635490f901f54536025914d010a168415289cea2a3062c3c2514d809602142d285a11425450e03090ff21791b5e04a8ff707361b5a89ec2d906951b5e7fb86858c6e0ca21b1d15b00c1025604a82eb06c61a1436b503585be3dba342c363206a1a141178e0e8d0b40d43428e7f227a383a88dd11b23f544b689686d2a27b00dc05d8065226f1a0c896c68f00f940d61b18685012a0bac81a82571cd143be8a790c4a06b076c13990350dce1ba48a78719042e08bc7148273066206241b4503584860cc48f6468586c6025434282eb0daf40d47ad8189202e1aae198827b03b64182342c363012a1a147ac901f1c1e06243558f83071643bc76082eb203e08bc139901b0dae085c880c1d723ed1b5e1c586d70e320d9a355c273045e0304355901f031201b402a915d1d8200e480d80cb018244048d85125a2960192880c1950daa0c840e846d589f247c48124689842e43d434480648d57407c0c482eb0daa3c42342c363012a1aac8808e291b3a367c7b08f99087a1a14766510183b609cc1759101045e37746e7838b0662444438ac24322761c52880c1db04e60bac86286d30dae44ec38c824306623d141c5818306cd1aae17586ab1c5208bc06090c521ea1a248ae8ecd00720192355c1db04e60bac355822b045e37bc6e7804b21d605ac34b80d71b651aae35581950196076c13990c50da644ec121833104a63d2c02580850106131c093802f23011aae0ed82730d5608bc6e78331031241868fa82428d57076c13990c50da643d489d82430662373c76c915d0182063489681311d450c7606b87e0862b0c54302831c86c73f7c7f591e31ea240040c48fdf04f60cc47f5809505d637fc06086ab1efa0e2c1b190610e2a3af489d824303b23ebc16f8ff68d573d443558f07032a06241989125220205ac75e5125819609ec0e4913d070e1ba438c8362a2033d4406b818904f60cc40a191df0d851a6602d86988d2b032434a507788324402830c17f23f91fa602a91a28fcf015489247e5817244da3f1c0c9239d19d620786748cd3015c33447e184f61a5a3efc0c308491f76205919a8fb301c48d647d784fe46ea3e7c05722a11f1e06b91848f8b06048d747b9830246723d7c40923690196028806480c30144030406380a2018a033c05100cd15ce31c85728aeb18e42ba45718c7215c22b7c6390add124e31d8492891b18ec246414380da050a10bc055042d05160368144829301b40a443cb80ae) (ReplayFast.packedGroup 6 0x467e2d0858aa13f09e40ed91a104b61a0488786e3218a44e4121861f06660bec82ad0dd071d0d8e06b803906c5410682083871c2a4152820c387073e41140ed919f05d61bac84f4d6b93360f062d0908c8173476482082790db20bcc6b58f9907823a2401b80b900c10f066b5827920821b64179904501b60f047e59197a2de012c04284c722b135ae13c90410db20bcc82280db07823f2c8cb91dd1d1235ac8f2c2df1d9947768b7804b02de0aec6cb8084878309e436c82f303b601bc02a803b23421a0488f87850cce047c1e09056a32f465c8ecce151e5d465e1c382790db20bcc822839f20ab3e64898803d20a9051e0ec8095028e465c6e751af8b9e19728cbc27903b6465c04d80cf1bba38c40bf91af239f371470f918d227a36cc19580d722ed46be0bf828904f2076c037805501b645dc19591cf070a0bac85e90ab235e1a6a8e7c3991c3d46ee2069188a32f387c8a9c3991b3144f60d0828907320c0c1c251378b3a446e2e18588a02f05fc0c38ee69b330a24158414783b209e40ed8095028e03340678dcf1c5236a481d83311b3245da0a3c1471b9d3f561cf8f5c828f07640ed81471c521f846cccd990006405a71ac2eb06d11b0614582b0899f0a2c2f482b4828f076413c81db00de015404a8fd5207638a46d48ddd0662465c03986c1048637140da86e92276016488b9189028e10142678e33034602cc717828b082e38d27eac1d904f2076c04a8e291b520cc43f091970486035c6e286e91b66065438c816b1fa9440e82281db213f1f8406b8ec6a08306240c38f2ea07706240bf8f9883b337fc0ec8e7b006e02dc817d13700c540861ce91cea02f1a3403e4fd583923f4e1c3839f22220bac37591d883b302540668fd303b136068b7804b1b013f4e1448ff71bdf0e6415841d99fbe3d448008def1ea23f7c0ec8f7d200237fc05f8d991eb71a0403141d9812a03346ff8fdf1ea207640b58ebd00723d6c8008fd185123e261ce82b09eb7035c6cc86a083b337fc04a8ff71fbe03347a8839f201e030c0ec91cf200107668b78faf03b209ec19882430dce452c8b78faf1e2f00ec0314ec5881a1e12741c1a5070939be26186529c2b366434080611bdf000c00287e09b330cc413d91d50dc6050c00782429b2f16943294143866206240a14d8386de02ca6c0c2b5010a1b262d2908c865b069419646a9821a039417040bb87520f2204ac0bb012a40ba1c6c07d0d1e1b2204ac0bb012a406a196c297213d06de288858a812b02ec7ae8e6f071a02ec04a8e1f036e04d409986a91d8d06de0db832d0d533c940d0843d81c2049a196c22f1b32365c062832c836f365c6cc843d1d8d02ee04a81b701763d6c80b8e830d523e2412e8fc31c2a36048f240b9817244da6c0cd810f8d1aa680b8f5b1d06385435492091d891aa60cb86a90262360a354c39b032e1aa46c1d1691e2d1aa606b8037030e18dc19482eb0d5204726b5c0d7006e02dc1b140bb836e02541c680bb23d2360c6b58e7f1bde04d40998ec1231a3c426f7c037045e03146b6d13700c135ae12b8d6b1ada10f472682532205360e8f78e0e817706dc8f4838d04e601540db80951cde39fc7c180bb0736383c11786fb1e220c0c34246fb80da061c73f803720461bec8d846958d0201921c6cf51071a3f7a0dbc095036e3fac7ad90171c2a360c7c48d810d2a41026c0c13502663b148c68f168d2b02fc0bf806d04f2015434a822d1f86360401c91e48d2b01b434a803b007247947e1469584f2015434a80609b073d6c03690170d9e457478b8ec5030e04c401c827900aa41040618d8180c61a563408785081240ea0dbc095036e3f7c7ac8e0f04e601b411780c10d2a3b048c68f11030e036c8ae8f8323ee04cc02a81d7234200ec34086830cd6447c887811f04320f148104695a04603047ac806d04e6015434a8f8302fe04d48fd86810f0a1bee206840b204e196c812469581823d64036827300aa1a543678f11030e04c488d46cf832e45a234ac409204110a68a287c2836f477402a80951b02026c05a80cb036e08ac1178def1b9e38c46ee842905be36ca214c17f0df609c403782a103661b1c8d78784836f360406591dd012a10a434a8d7b1afa373c7b191bb016a026c04e81db04e20d5409a91fb0d021a1c88786e323ea1b3410b913904860e1c30f825504b20afc19b870d228a1c0c3e182fb09da06040db46959b02032c21491dd012a1b3c8a9918d1b06454c1298fd102fe02d402a827100de1a5416f8fd30cb644f47ea51eb8f5616ea7e8c25305be3f428a9c09b22a604d409991691d39477e3c2869f0d021cfc8f5515392de01fc4c7442988523d126c0d1dd00aa09c40378d81045e373c7188e6f02fe03248a982a323493ad685182049b03477404a835523be36046e78eb523773a8c12992009d6b076c1388135007247ec3408683221e1b8c87c82172272090c30f8255057e0cdc38680fb0e06035417d4d81a3be477404a86cf1b02006c024804b22ae3ad409a81331d3936068dd918d1b02360e099825305be3be26c0c2df04a603146c08d831df20cb61968066a3e71b9c8a58066a37746ec09a8133233a3a728f5c065000e0f228ddc1a7237625ba8efd1dd012a10a46e78f45032e4574751916900723b6409880d523d547761c68f50a36711a409151078f0a))) (q (q (ReplayFast.packedGroup 6 0x7240b58d9f05be3a226cfc0cf04f2076c02a8331031207643f0824301b61ba438c86c104f2367c746cf3b081a3cfa38ac27903b60e7c38a90448d2f01cc0bc4333819e1a5c1ce819703920744260833302f11a5e88180cf073e366434b4d9d88163b4234bc0cf03b61a5c6ce8ecd02620e347974d9d819e3a341c68d9c8d2f0e7c13c81db00aa1a5c8b84ec59e76102c79e4697819e01bc056828b03a213a434b905920ba103427c905b031647c234bc18903b21a5c06b8ecf081a3b4a746c0db02621f8476646a79c6a09e40ed808b012a3a346e78ddd1d8a1a9c6e74e33898a194a353ce1f1c621a9c7149153019a36a412e91e28d4f05fc0ed805503b2102c71986a71b8a3d2e07091909d8b37740bf8db3025e473c0a14ebd8c521972746c095019e38d413c81db00aa3af46e78e311d1a3b140e4816b1b5209748f64ec5873a38a438ac3310e2a3f4a75ec0951c6a387c75e8dce9cd33d2c12e8e689d7b0e7c06781db1b32050a746c17d032e06647148e8d1c653a26744825d1f9538d60458f511bfe014471a8f7d017e04d40998ff71d7a3c1c070918d232240048088ec50816403a762cf7d02fe07640078d8c9c6b37fc71a80c3201d38d67fb8dff012a022c71a8ec51d793e262f390969d8b457473d825d23993a3620581d89c6b033c0288f5101ae04c47fb8f07073e06540e884f9201e40440c5840b1b1a45a48004d8d80de09ec8c341d980de09ec1989154812312fc1fc408b8122022c70780b98186408a045c0910116030c7b18091011602dc0618e8b0122022c06180bf016a076404a8d8d1d1a02e471a8f9c9d1b08b48ae8ec481733634048808b017e45747cc833101713636048808b012a3a346c64ec59ede0d8c7c84e8d818602fc7ce80b51fa13636048808b018636340ec412583b60cc4092824305d643ba6c6c1db20b20c74767408b9b9e024404a8d8d0115397e0cb8e5e9c6b05ac8104d8d816a3f44376408b81160244376cddd0dc7031c71843c385d604a205cc3491315022e1e1809503b2024404580b5017236a405e8e30817305ac05c8e1e878707641adc1db028738a418e8db28173050c0ed8e291b8a0cc41e191630485024604a809101720d6c371901a8dcf172432e46e387320a248b886e286b7024480d809103b202e404a835b045a3ee41b186e39ada39fa1c6c39f032a45fa1b1c0cd0dcd0d6e80f827f1eb206241ad83631d8226341a4898b06ae47dc0eb91a121fa085a1adc387073e3e0c8988d8d007647dc7604147858e0b8205cce0f0123076402a809500de076c13c814701720a24048835b1cd200dc7ae83991c6a3d147b180630d021b8c121832b227a0acc2f48ed91ece0604762435b81220e347ae409185120d6c0bf80911f22033c7c4409186b605fc0c58091051209e40ed83991d1a405c7cf913d0656196c12182b31f421bb42ec91ea9d1b0e64742c2891c6b033c158435b84f2076c02a835b1d1a35b474241b3836638d43654e8da2a6026c7e38d6d1d193f1e1cc828900de1a7439c91930ef244a4121832b227a0e1415982eb0bb242f42dd85e91e7d3a367468e8a9c2b102c3c24361806e01f21adc28906b60d8434386cd22e20e1c1cc81b31f21360602c81a101650e36066915286c3033414491a122e20e646c08fc686b70e74199c28922e102e60a381d904f2076c04a80b91ec20ccc1c68183031a3d1476c80cf1c2a1a04371824306b60d847ae839f05622684145830b0cbd385673486a1806e018a1c6c147017202540ec83331cd200dc7b0827900de015470a8f45071a02747b180630d021a1c3c286cd081a3d9c2f4911305650e363508f5d045a3d2c16f8f451cd200dc0b9838d03660e1c15d85e90bd616244c14e159eba39a401b827900de0154067839f00c61a043c282bb0bd23d8c2068f668d4339a401b827903b647cc03082430d02443c86283571eba1a848988f448d430e7c4c643339ec2033435081831e8a38541168f4b06663d7270ac1831e8a385434091a100c23d2c01c916f02d63a8a70ac27903b6443c37190c506c2090a350c0cd1ec21a847a28e15045a3d2c8cb8f5c9c2b3d7413c81db1c2a1a04343910f0dc61b3486291ab048538568d080611e9600e416f8ea28d433d7406686a1045a0ccc7a546a1819a3d8413c91bd1db206540a1816b1d4600e40308681221e4314087c2eb025502e60a381d9012a02e406680cf2076043c744905904f209747e58055208a1a848f24d6d806e40ba350c03700de035c35087850812415a05cc095017205f40c4818b2076411482d839f09f2074205cc14703b202e4116827900aa02546b68e151f964114744909f1f32479401b80d720820e1c87d509f873e410601b806f057617a482e9059081a43b271ad14b00c538560ec810f028d367e71a86ea828706540a14d9d863a3a726b6c10f1f964114373d16f009602142639159066745bc0258085098e0e7c6cb82ba821f09e40ed833104861b9c374914b222e043a0a1c39f0391043e0a180fd8006018a05cc14703b2025405c810f1c2a06246b681891b3e367481d827903b601bc02a915d1d9a035c01c80610d021a0c88786e30cce43e486291390486142c30f833301fa10d42ff867d05f535b674480371ad9385604a81d9028e02e470a90451c2a4104087829906c63b344c6909f23f1) (ReplayFast.packedGroup 6 0xb9a1c9c58f0da90ce61358943072624542488339235a23e21c9c06d00e2132c26d8935125210e4249433992aa23e4324864d067218543118db312b90ce64aa895904d6250c038806f0cc219741aa85ab0ae61e94394871309fa0ce40d388dd054a0e4a248c26b1286245424889350e2a23e26eec59f0ca5373e30a8dc58c4618bc4ae471584d6250c26d8dcf0e2a128c6ee8dc50cb93776135894309b61c5425183e507ba373c2eb82970cc2371630a86231b8a257238ac26b1286136c30186610cba0a5c38a83e507ba175a38ac26b1286136c301865d0b56373c038806f235a25542b9879d0e2a0fe26e7c58f0ca537161f289551b671c343759141129d12460368071092210e4494491580da01c425684b5097a24d435389149b5312b432948bf8c9e17bc317426b84d62124329433980da01bc1aa833906e222fa6cec2c90689212642484c711f109ae13589591afb169447c4d7b8522228e0f1824a84d7163c13588f90b42169c4aa86eb129d1dde1a88353117e237416483710cbe15e41a246eb80e201bc367426b8bb209ac375879d11f21c562c785a10b4e25544a786390c221f041a88353117e237416483710cc2197c1a28291083e175a135c58f00e201ac037864d11f216842d38955129e140c2ba87a50dee09ac0fd88768dd701c403786150c462574375858f11f216842d38955129e140c2ba870d8c5e1bee3e687a08ddb19641a346eb9252188c4ae861500da1bac49a90870dc61db2375c65309762122374c70d0dc71f34317433d80da01c4037865d0cbe132c26d835506e60dc449a8929114622fc21c82bf067a1c4424946d580e201bc2d1859d129e2554367c5030ae91aae20e85d68d4f10cc248468980aa1cf489990f50e72002c10c453d80e6032c0594539898e430c059807302ed147e25c84a88787150c3cc86fc871b1a3c39b436387964724032435b8a2e1612199c4c102f50c7601e83cb060b472403142b7893a1a8a0dbc0ef059205620a1c0e30326058c0ac40b9840a0b2c17140958b3e06da045c15902ba03c42514089812a022c0448fdf1c1e02e47c181350266406c7608f11231a407c13f8f5902fe01b402a902301c2464481280bf081613ac092c69f0ea2109205cd01b1c1e049405c8143045a47da0a1c1251c1e457473f803702863c448c686eb203e0bac13f82df1f72075c89682168287383c7ac812522ba39fc01b839f019e01548808143203e0a240cb86fb03920a040b690271f12194a0a1c27f05e61a22092c0cf1c1e3b040988f11024a08b47dc8363071904967ac80cf073e06540e884f9204a062c81186d51d8200e40618f5900da0154367901f04fe46c2044c08b1c6a0c74044805f017e030c05b8f9d1d16413c0928f3b0262457476741259ec609e4367812520b1022604486ed0639022670f831d011238d413c81db1b9e0adc0a186eb231a0bac7348e28828738d40ed82b7233a050a15bc31d0dc6377415b831d1c6a025470f8089016a0e7c6e28e31017a36a472f8304856f377418e8e35012a387c0448dc5056e065c182c27903b638a419882f320c10ade6d980d7073e022405a827903b60d6c0e481d10512130427c917706560e14182865d073e194c2f382b6863b38d404580950d4e0ccc18e8f451ec63d7409a8ea302663b648c68f61030603848c88f651afa35ec13c81db00aa01bc20584eb0d3a1e1434d90f523261de43a4877704860cbc29c8f670516147c04d83c28a3f038409682eb218a08b4900431d86661a9c71a808b063a02521b4c1a1024d0d9628f9202863b0d94144831d013606841b481331bde3c921b4c2891bde3e4218ec365063a0da421e828904f2015403790170a7a04cc79d8f251d8a3cf41cc87850e921f742ec82b28a7b0a2413c81db00aa01bc6ce8f910d3a0e648c9824306560acc1c285e91d790da618e8f4b06ca0a2413c805500de405c1b4869d0ef21aac0998f250732196c159853d1e7d1aae13c806f00aa1a743bc82891f220e6432d82b31f4214f62ec85ba86d3468c099865b1d190d9618e827900aa01bc81d8715015a026c1b280e103460da482c8f9920b6102c27587850e920f0e15a85d908550da61e186aa86cb0c7438a903b04f2076c02a853d0662076412186e90e320da40998e8d06ca026c056918a86cb0e1c1b24715887a1c52734c33120c11c560ed853d207601540ec836902663cec2048f3486d3076c13c833104861ba438c83691dcd14f67cc81331e5d0c7602a81db04f239a429e831d22ae44f4075834a863b40ec38a831d03b136767ce840b1f3d0c7618e853d1b3a422c8c84e699d8e04d47c84d9d9b3a3b3a38acecd026a3e6229ec53d1dce04d474e453d826204cc75643338d4e38d40458095066614f47518fd51cd21c547ae4e69819e3b4238ac0cf039205ac16f8e688a7b033c0988f5d1db20e7c0ca81d109d213e47b18f650a7a45a47b0453d881635f46bd827903b6015403781910d3a1a6c8c987790eee090c19785390d823d9a29cc1910b7e14fc29c853d09aa135c21c876708e10cce04a808b1c6a1a9c19987e10e29367e290860c8fc30e7474247158e2a367c3f0817d032a066474490448fc341140ed87e101a6036c0938f249b3f033c6cf8ed1815a0ac2744c27903b6015419881d904861ba438c8ec506d30bcc1b44d9f819e)) (q (ReplayFast.packedGroup 6 0x1e403990710f961e8c2c788f7098e0ffa73ace7500f201cc1fd88369ceb39d4740c4b9106d39d632884e900f201cc1fe84c89ce30d44307863d113e20bc6dd888b09661f6c3ae8783096601cc03a8e75034e05dc0b984bb1ce139d625984f1099639d4443c4c7110d39d6259807900e601d40bc84a71ce303d484f4e658f46398e3e586349c17145c2e6858c9beb16ac1aa865e917718f449f48718b4a3ea2034c3271e9201a4418c87f1062219c45d90711b761f2c43888b09b7701cc03a88fb898a22d6084817890cf01cc03a886690e31c2430d807300ea21c445b863301ea05e426388ae90e312cc0398075097605e407a8e351169209e25a88708edf104c374c5bd0ef21a72034c3271e9240443b786e911f6209c050809700d20b7c6dd81cb1b9b12fc41b4dbb80ee20bc3fc883d02323a4c6dd81351dbd01a603480a30056088403b8fa31b9a398c7d94dcd80ee028c01582210732416a034c0a30056088404b807900e601a403b81f91b9a382c77e8df51fbe39d402982311fb2133c1cc8f891fc63f747b98fe108260a0c8d44e0b80ee08b486c8dbb0732382c179882e9b9b01dc03a8f4d045a3732731c22f1bc523ee3749011064e3d243b7823f0ca2213441b84c320ae40ba374d011064e3d24374839f073639c4740823f1cca23ec7314e81814600ac110807700ea3b547a68f531eae373417990b49ce30e6c1cf876f014600ac11080771ce23a047db882721b237d41188fd8a1b308b41158e069f6f028c015822100ee3e8c7d98fb71bc642d611788569d03194c00c802b0a620812738c39b073e01cc11f83311d0223ec7384e8184ba094c74048fb80f2006403b802b040a460404a88faa0b73edc4174e6580e601d412e82531cc939c673882571f793ea603c807307fd1ba680883271e921dbc37486529bd3186c49fc60f0c611ba641786e9109a168441b46e9857e186c1a8823f127e0d54374493f8146025c1d282b50b4a20da488c84110e301e403a84db094d1ba637483348edf01cc03a876f10cf13040e281768edf028c015822106a218f405280a1004201cc03a8fa9098e14e40bc905b073e0e6c07a81090ca6163c2d388670ede22644388de9127d219e051802b0442219c44589111bd307ec6f4476f89661dba817c079003201dc015902e8edf183c3ed87bd0eba1dba7d4c3510c7a183c0398075110e23d483787cd11ee1ef425684b302f2042447548f780f201dc2ca859b11ed37a603b8e631f6e0cc47d48de9045e3ef27dbcfb71dde0bcc7d1509f88aa10cc44a505d80f201d425b905ca12f188486c4f499e92214282bc029003204327a4d0571e91422e2198454a0c318f46be4f4980e601d40bb8179038a3d1e084847c9cc701cc03b80751cc63d1c12b8f48a0bb1104254505b80e601d416f8178a0b319440bb5057898e24026bcc4cb091d10a631e807700ea0cec6bc8428a09f165411f833b0ae241163ce870e8f6f1edc3e050418f3a15c21c9c3930ae13e7e31e83511f3d23de47d809511ed407e30d82bf203d40ee03c8077223540be04a858b040a182417349618b2a16644b050278a06149a812c63d1f3d408e3e68634a043186c80fc2fb0c5e19f43ea489f80f201dc2ca859b114e025444f50178cf61152808c029014204b2807c6790f81400621987778eee1ef27eacd7d08a53f4e307862f0f963f463c487a30bee149a7e5c28d03d2088a7e3d0ff02393ee60678fa103c20a1c102855505693e861438f989f3f165411f87c3228a0cd20f7c1ef03e218327cec77d09e13e660f082229f2301540eb86669f13033c1cf82b09f07036c7564f6780e210443c24f65819e065c0594f63819e3d860cc80b29ebb0a147acc1e304913d462cb8e5e9e8b140c8404f3f8a523cf683f862e9e770d4c1c84f358c1e3cbe838835322cd3c961a982a521213c462ef8ee78cf21f4276cc7590f410c1618283c89da716342d083ec85ff032c72742f785ee17d417f4ed18f061f6a767c077051e02ca766c5a10b0d3b1e14982209d8b035406d8e389d8319ac3414ead80a6449a751c5191d1b18ac3064e8b833603a40964e89830244ac0904e7f833a0d04147838485770d0436842b3857602741594e6986d60b3c1a24e5f8a02149a71ac43108a938c638e87868c8f192c32386431c53140489f4e1f897a194a707c0e302b137be2ce86529b9f1e2c3d04dc58f8219e42f14db38c1214ca6bec75d0fb5257625784f08dd7164c375495982a61bd24aac44108c5253e16482e692871f043ce8574926b14442c24929838a0e8a47cc4bb11bb054c2524849a16a18ba353c06d00e21a9c219876d0eef1d6422a476f8f9a11542f9862e8dcb1454289803487271e4c3e1433d8882128a19cc4b50ca509ae42486530726192c19c876f0f3a1db43e6826b129e1bac4aa8dcf0eed09ae1c9864b12520ce43b7879d0eda1f34135894300e201bc2cf89550aea0d4c2f888dd1b8a0cf21c9c39312b223e44aa85910dc924a61c9895906721dbc3ce85ab1252255447cc8f904d6250c43bc4bf23591b9619c876f0dca01ac0378269054621da494c07100de16442b9439384d6250c19c876f0f3a0e4c83c88f88d4f12c435349158b9617240de84fc8e2b172c05946d58c5e070e8b68390837b070c0de80b286730ce41358943122a35f432944918212) (q (ReplayFast.packedGroup 6 0x159c6be8f271ff238844b08e71045e0ad48184e8180b23c8c70e81331f1d39c63fe88690232214a733c05b1bf23f941188fa69b9b08bc1168fba9afb388402d8ff90152029c04c81d1057225b4818822f0ff9348e6d982e09a1b016c02c82c7063525b602c8f271c4204cc7c949699c3a08bc816496180b601641b9831492bf1a1c39d83c9000e018a334c2730fd10866334821892a743741c8494b84a224ee1678346926f066c093492f85020862495c425224a1d32492c40707a60eec491c7310e89247e28b858c923702bc04f81d0922f18a432f4911893a0582482c48b029123ee1d9860c91db09e410e48eb82ce383a45ec1b1116b070c31a4711838e13f22f9c41d0afa0ecc1f741038c2e186430d8615175a24b44978d1f0206343426d86610cba0e0447541038c2e186468f861b175a17d430a85f30bde183c45a8c63117a0d541c0838306f630441a788ed0996137c32d81030a2e23ec388858f0c9e1f0c3898769066a123411c83d10b191c4628b85f50be60d6c2c383d104721234388833491f712b48d68ca6820724bc49680b3182211fc6918ca71f3e12c466d8a9900fe431c081816091db24bc49686150cba23ae2e98a99119706f442648c78f821e742b748bd8c3217c430a85f50c36185c45a8c631a3e24bc4968bad0cc2197c27084df0b5617542e680b3117a30441678345049600bc10f88c1824e0c7a45ec34f194e348c827813f218e2a6245acbad1a3e0dcc41e84e10cbe175426f892f125a02cc0e391609133016c111802b016522562e3887f8c4e197242dc5030a49213626084fc907b18a41b9866090631944417c17702ea0124042440187ca1002408c2cd020a0b9a081c1bd02060cca406c5ad0a1215ba383c59b06a607ec150826c8c8f10c484487530c8e1d740fa8e3501ea0ba22c4c7910dc208ca294c5ad1ff902963c587b4811302240528831119512067898fe505e640a2052c08910fe01a400c802b112a157c46084810abe230405280a3012e01e403b88c710b60ad429482a304223fac04a8fd9118a175c2b68fee8a5322f446380a3012e0064015885b056a081415181fb04223e92240c561117a081442d81fb04223e9a1d3c76108dd0226044847b074d0ffe08c8f0e874f0224408886710a102264088089074e2404261807300ea22d442843a7902202241a8894b105e0afc31e891b0c2612cc1d3848107fe25b42cc87c10f3a14a44b4823f1f3e0d542c4895f0c4e197c2d585710a06254c2d3807900e60ff22c4c61f0a124222294c07900ee16842c584ff0a2e422430f895e87ff204404483a700f201cc2d283ff098e2142244c6270e0d120603c8075085e10cc28f893a874f2044044890084bf07ec294408980d22034044825f074e18f4491890506a21224259861300e601d424088870866069c48f84bb02ed12262c7908d11ed1206259861300e601d444387db034e1d740b9842981ea11521d3c0a5014201cc03b807520ba13140bb84e71d0e3d7c80e833104ae411c1ce903284bf203441e4089901a01e403a84cb0112129c25c88ec8113203441e8069112a20bc8088489095a13142638481074e258404488ef057e01e403b823f203608fc1a8848b08510226051807900e601dc0158075122e24dc04486130916097a1d3c48900d2188c265801900561584102865d0bd20e9c0b682e8890312242638651101a2254417807900ee01d42b580950b12162c044854511ee1202244c80d0c46132c417807900ee194c2c7884d11d6226404a865d0b9a120615f863d123e24ac49283510912120430f85010c224222475c5e50cb9226605280a30abe222e2eb865c909b194c44a80a5014601e403b8075011215ac311865d0bca175c2ab888b0b512036426880d099623ac47d889891d701e403a84bb094d226647a84cd11dd20364268069105e404405280a111d6139c44c880d11f7131c44548eb80f200640158075097612a430582e1113f1594102484d814a028442684e7105e01a4808889f10861334420489f8ff2226608c8f28912b028c448c02b04412136034807900ea417474084a90c16222c475888b11ee0d4431e884309662132445c07900e60fea438c2b5074d21363098d7d0eaf1d5c71a482f8c7a01a403c807506a2227c426889910e2225482e888b0c2612cc3ed875d112220bc71a84cb01ea12ac45dc60b05c520be31e889f06a212cc30987db0eba01cc03a8431110e069c22a80f502e620ba438c07300ea20bc47d8870910f3b442784871905e222c44c88870c2612bc44f83510c7a01cc03a817901ea4002426c867105d20467388811105d211e25f88709023204473888471175097e15f83510c7a3d547338ed704be193c389833705e608847a74847a0ba210c4208e1f0c3601a441b884706a2183c31e807900ee01d42d0884d047e18bc7aa901b0f96121c3d148bb902239c46e68843107222ec25889109177211c30d835111753b562d586629d27167481d4dcd902239c46e688429ce336ec4338e709ceb1d743a94e718c5a11f2484c5a30ca5204673889091021211e03c8077108d242682e83510c1e18f403c80771b762104257906f0f961e8c423c5950b36213404a8846902339c4307807900ea39d474984ad096612bc408890920de129c25487c9120a132c217876121813a4e1a8860f0c7a) (ReplayFast.packedGroup 6 0x3f562198fd4a45b07ec840463186a618c28d4c3530fb5468625884b31955237632891a111ba10748d4522b86e2464a914c4310ce5476e0aa837f23b61292913c4b31479489638e87c8a4471e642a052218a02185c840521f8e5245f27eac6131fa948761aa8344a4371d7c35c8136a433188c32e52178096021a47dc3b111f533062cd8cc0a42b10bc22a4a7994e612cc53c52138b263312908c44902ae1292907c605215d48361bd86290cc1464e8c98660a41710cc2188d06a41318e42818593240f429429348c78c72140c2c988c69093212427852058c3218c2901c5971cc948060139200a307460c31746cf8b261b3a900c0ab07e547f61d983f2a3f70dec3148664a3f3189c2878552a3ef1d743c751f3883a0a448f951f58c4e154a8f9c25100660fca386c6170e1a20328f8c1f50a65434683190d123790d8e1b883629db33b6422a51efa13a18328d2c0c9234947b601280a904a145ee284917a8387070c83851eb832602ca744c0531d1147a66e78526a3cb16446ad49438c22250a8f1c6190dc547760f4828d04a10d8e33186610c4e0d8a8ecc6230cc1073e0c981ce928718e42c985031285475e6af85971ab135f61758d7c9257030c4954d8d831236320ecc18903b1257e061895e924b0eac492504f86a2413a8e7c40d0fc519d6061867488e31864238509f80aa427a482c18b1209100625c8400a39b02f403e4f6585123d926b6c0bd1ad91f7606387dc8fb3103c3ec47cf84fa1f3a3e3c1350f8d468e25d91a287a7101c1e9518f8516463a8e3c195024d24de0748936901b164440651bd896638d2353c4b10d4d24d62cf89349223067c488512b8a8e44aa15bc19f056d420e2bf90828d7b0a3435e51ab8af60fdc8ce91ab010923761f883ef00660ec446e824ea357007400f824b01620fba8d4c6510cba198c30183410949086629f8218a347054c25351a18ca2054c252860b0695467604e809f232f092c01983eea32718141a2467b8cf641d28c5c1c5109945fe0f08220a0f741ec134517786e6245a8b7c1fb0b36397a8b6c287044d45a60f082249da73b4c2c351678bc63b9c31a5163818208628b0c60b06354566164834686c7107414885810bad08661b1821891db076c4765157949a0d3c5305155869e298a53bc4b114ed454e2cc8d0088e310c4238491181e2244289fc1e3040944e622084a4a263067c70750b58a3600d21e9c3ab07a541ce0f490729f033e0411790b49d7b3af41c2512d8b4214741f18584a257180430390e3224f0a1c111512580da036c0c39108925f14fc4974f5f815602a42d28f5ea237131c0bd51138986118a881c5a720f1114e258843308a544061758e7e9cf701ac0388e7aa1ff1e0c39350fd831e11a408f50fb8736253c1c250ef838a1fd286ec2a506a60e5a85ac22d1f81427e03781db0cd542263038462835f06bc39c506f8fa218d282dc23f20c9415e2348868a08f076c3f4503b92d60a94474492d925a0a9446850338152026415c493b82a624ea743c6291d0d077e258908a83bb077c0ee8672a05f18bc80ec6730f911cee39d913321561ce4004811ea0371de42de50018a06164c29347e580da1f927f1c0a7013207427f0cf2102663e327efd11f02393aae0988eaa9fbb0f942c24fbba38e0f4a7c1c0ab004e14a27aac3af07a53d260c38f829d8312dc32945298b4a16741f7446d88da3e542948d7c9d2f3b040314d7d8c6e02a404c805b0ace157c40487fd103e0ae476f82a71fc9255e08c82111e010d8e009800506c514a61938528929b00f403183bd0e5e1a0a12fc59b04bd14a623680ab0152029c02d85670abe207c40d880b129a3fec27390b7103a175c294494d88da3e5476f446d9f2a11b23f6c0591d2d11b623c8f4908da1fb2489c3b90cd51fb66be85650c6e159c2af8f551226255c7b9842308423eec4a68fdd0fda2284107820b00b2013c6df8e1b022e044c1dc83b722113f7602c81191b7d3eee02c8e711b7d11b66be8f490aca18dc02780c30ace157c7aa89130862255c7b984b31f7600f423687eb10a621cc43a806521820edc10986810ec6199c38480f71c6911b64ab8431129a08bc11685971fba228430e8f510f0e1e243b087b308da14fc2ef4fdd8152026402c81191fb30ad4789495792ae21ea489c91310c93eee21884b308a61d6c3aa878d0ec243044508853113608b47a84fb7822a04448844fb38d021cd41e4438d871a01f27a4c63700b63d246fc4fad8b2e221a7a4cf490156029c273847f00b618dc6be80591e02030c053809900b639c4099813100ba3ddc75c81cb02c605ac7a78e7700fa036c0c391d702893e8e7a687fc9f2b18941918d0c92af22a41088956863b0ea418e4f8980b637f47c0cfad04623fa24a6c89b04222532489c913042222227b9c897128208444374edf8ffa3b7c4014f5f8b42175a7abc4c323593d56493888d042221a274bc6ad1d2e36c402c8ea9825e36fa74bc0591bae1ab63568133026a3a5a356cea902623b8a091c21d0d5a048a6dacdc7025e36d27a9c4610ca5377e0998f949b6f01646e48ddf025e36da7a6c86f036221727a4c0a70132016c02c8e031e1604cc7fd8f81064e074274fc133026a3a7a6bec6371af93b7e108881a9daf0d5486b4ed18976194a743c05b00b20dec167831e9afb02a404c805b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0e1648c5518d6421e25b810902a64a52660c595198105a61b5856702d11d9621c84cd0eca421a95fc611241105a616485a90ca64afc0b492c18c6e0b8a95fc5a90ca612ec26292b38592188c952d24b21620d2c01981ef213a0b9a935c03324d52306265846e86d70dac0a988c1059242c4854863708f946a631c859523510dae6c7836a9ccb183c73251998cf21c9261ec3551b3923ce1b88d9d253a092a1b5c56306d523c62d587ad899648621b5c8c123420b241b587ad11e243341b8813f0296367494e824b03e2078c1738163074a0ad404f89d90bae189c936860d099610bc6558c3d091d23c63d68cbb0f5a34ac1b58ccd118246841958cbd11e623c46208b0d0c1e0d4c3d187b30e420a9449f917d1b8a177c848861b0306103406385b123311eb616488c10f5a43341b8814b1b3a4a74125803303c60b9c0b183a5056a027c4ec85d70c4e49aa94ec0b1052227623d6c36b199a23043d68c971962311431d860f118246841a98f2f0f7a4a94371861917551eb61b58ccd1182468431c87ad0c1e30fc797924d170d1eb631c836b0c1e333446091a10f5a4b0c61d5023854e459a61ed0230ed91eb61b58ccd0c7223048d087ad187a49345b74c3d859210cc30d90710dc61f2c3b6870908aa03d494e813f210e30f23d6c60f11824684961436b86d61eb495f8cbe8f5b0dac3d68cbea4ff107c27347ad995634ac46091a11922333465e86130866310495983530f8642443b4835522b2476409f8d7886d70dac658836b0f5a4afc65a49d989ce198a3d6c63906d623046478ccd1182468430989d886d723043d6836b219a04fc95f8c9b13c62e4c2198ca924fe13343b2525d8c4e197a87fc5ab1dad1eb63d688c123422c1c64684cd21fd221e15282a315e91eb63d688872599275e1aa82391b39221e309863b199a23048d089c9054a0d4c92e89d68f5b23048d087ad162e184c31d8ccd243e31223d6c6130c76333446091a10f5a2bcc4438b088f5b0b2493284330c2618ec666921f16de30f426690c10ec61c243b581df25821eb2966c8c12342326466689e10c2618ec6238887194d497609f925d22b13b9e77385e2a59703d431949d99616276490f8c3ea5930a941518af8a43f0d4c0d8921f0c9d43fe61d89d5036213c487f917ca58f106c1f852c58546177a961c3531cc94b0607a813f25394afe164832705c20b8c858853102d2194a95ec2a50f6d4aee3b4848e910f0d4c26681b1110d4ae6083820305cd27964f292a3054a339a95bc439099a430295ac2a50bbd49961bd92648f631c743d852b385462c32958c2a505462bea866c37121994abe20d83eea55b078c93d52ab8cce1cb41de52a58c7623048d09263027e052c9528ccd0fb61dc43d684cb24194a8e0d88396a343468495152a9854a0e5a1b5d2630296053c1b5529da53a42c49258533003a194495347ad88661eb2953c17502f2032c042436b9cd241cc314836a9a5718ec31c8d2aa54b0dec90689170b92139a951cc91095e323a746c50f1d19454e2ca9152a54318ec31c8ce4a03b4074870529f8546099294ec6090a2a492a697c4b3096234ba94dc2a1071d319e25984b118cd49ae017844b24d54a662578ce8a51f01d4015924aa4eb049c18a48c1898a23046c7928ea4cf188c1b8926d21ae107c27380a124cd230626282c902120b8c231844124ea230419452978a1216b42b852758c060dc493a926ca51f0b2408482e308c61a5c173832708861114101908f01323f8c9475295a5020d1c0cb8174a5270d141d29291850a033415a528f810a05ea1a4c07500ee0d22945d28b006a4a360a7924aa49b498c0a79263249a052c093528b85aa0b5c01a469780ea1a5a944c51503e52dce30d861916e54a1e0e88176a19b0d241a380770c0a4332942c0b1013e0ad2907d20f24d94a0e1b883a293af18ec3e18769210e275a4d4d08713514a060ba81790196074293fd087195149f631d86391a7947ee31d8639176922fe3ea88be91830b3c1bd862924c60d140a591fb049607bc460920ca3f70dec167834501620a4427391faa4f70a141255267833e499a866c371219a0d2493cc2910cbd49de30c861b17494936167837b0c52493418f52758c16180c1a3819f24e7139c20f865ea4e302c427348c1888a182c301837b24c60d140cf9073118149be1a290830c1949b61b88660a4d70b5428a860c999b1654666512f80a644ba934c5990b2a34ea92cc59524b10dae1b582cf1181499e05681a52199499631282cf068a0d1c839814b029e2302379c6f30e460e3c1cb8355034e0d140bd823900f609a2931c2cf06f60d1a930c2cf06f60d127eac63b1fa9497e2d585dea4bb0d54848525b8c2e186c5e652598b32357a92bc4b3095e3392666c59919991d963b68765218148ae3b2876c86c70d8c91552558b32166c6ab4aa1895e2a827c2c2a11f09123621c848ca4a718ac928c51b0c19493e55784af154949368398344a4970d2c1a3828f049549265dd84af1765491e2d28e6ea48b3fe41178e20a48712bc512524194ca12bc533523f896e11040268462a47b33ac8b78b1c972b2e542578b96950b2a142578a868cef19dc3174f3d8b263cf442d523b8b361e8a91cc4c102b60d2a91bc433246b10c46875233896232b2918c4b1096634aa54ec4b109662a72917c78b0e45) (ReplayFast.packedGroup 6 0x123c3b6875908aa340c9048cfe9a5740ec31192e925ca04fc0b486270c4642342c786c90c761844695834504724b9c6af8c8b23520d4c3b887c1091e1e742658ed5243d4b9e31d861125ce0d4c15287a30f861c843b48397091e069c976c4cb10994ba6219843919b934ae3138623211a163c3648d2aa5cb189c3118169211a163c364863b068e34ae1aa8659109a069c3088d2b25ce322a81dc169211a163c364863b11ba324494792a524f24b8c9468355251623a481d835325a54a2e0b4928f192223749529279251a0df492692e50c1a052c974928b03ce0b9c0b1884d25d7137c8fe91da9a2b34145eb8a171a2a349a974c3b323b54b9e644920919094b960838ecea0f723740b48c91251e4b94952907b24f20dc494652e58c46189c93e8d3d204e34e4904c5ad04a941ee46e861125c631bc83d8d3d19d2343c8d484310eba115407a82e703ea4822971c47b02d149e60a586030896009c1d891db06fa49e41a251db89820fec0b2807f109a137c05948dd82d24a3c260815309b60d1c92591db2346194c1be802511ba431c4e580b2a5c3183c9024169859205a25d8c4b1176142d628c90b4a4a7494c01a52df82a60d1a96ec61b25b7140c2c9922c989741bc29348f389662c6a0b4cc4b02120b9c858814b02a623cc0b45229a49a0ca28ccc5931e892e8e30c861b174505a6926810905c605a419448f391e645ce1b881e3068941ee1a98c6e928748a43c345e38de21c82209c3531286166c28186110f861e4c2b884130f461ecc152919920f6178c0ff80bd239a45cc21246778c3619da969c611212146668cc87a6a59f0a9433b506f8f1a41ba961c6c918892ede5db86c9170d09562cd861104aa1e8c3e192090f661e4c2ef8253243d409e69f86c91969096e64586c91891095612a87b30f121e7c813825b243d4a560fd907fa0fe18d2946d26f0cbd499e11c8264a0ff41fc81352658c5e1f2c82fc7890e12409c96184549d9f0ca41714d2b86a6456a68ac43306d718841b54c4b82d211f2463c32921510dae08c836a910f10e41b5c8c7091d0b5e3c886e120bd05a696782d702d20dac4438cb685af4b3c0b48c4b18ea0d4c50182c90b3649945df82d7098a4a540848d1502a6052c173862102324b640fa835516860a84379878b0e060bec2fe852685af312c0b48cef05ae1b2465d42d7989605a463a92650b3618446a782d71a5648c476742d798ea353c1528bbf14060b240a990b11a2a0b5c08c82b3168607ec77850418f221e2439487b3071e43fc2ef4c4ba5a6499c6254c91805e4a32625c16925a63244625814b25b2131c25683550b26184496d8c409923312c969814b25b20cfc8208c90a5b70d4c31c909105422c3296cd1d913ca139a648c653189604fc969816906d6221c8d085a91922164c31c861118820d4c8d487c10ee21e346558433091e2c34265916f112a32e2040c0812235221e9698c4b02960b244434c4b98964a5626282c902124a52625c62325a6312a96bc78b1ea14b4e0a982c9216218dc85452d1827e05d2966c64b03f6409c052825485af3a2c094802f05ae492a964c5010f7d4b0e07a916aa3d3010c49242558a06177c12a826123d2487a951c2a506a64a8a92ac59524a94b060238924a45703d471a521f8a0615c28ccd027231b1bdc3c8507b86a60a9483d4169a59e05a2673c4b3095e339a869c4b3095e3382843c353054a419c8cc838ea08304249604f3b8c7618e469d4ecf86a60a9479287a306aa1ecc92f90d698970b2495245738f82140c82041698ae605a41648ecf18963b3c1648169098e188c925834b252a00bc01981ef0212112a767c2c902d242342d284c724ca188c23f815313964564925834b21624a541aa837f004a07bc76790a901ea04248c6842f00fe05dc0d39087096611543af87290d723cec6308b7d21a6273a843c2b306d6336467b92c31a022e744f68b23054e07ec08c8ef09db3142430f85ad1ae308442a149e5a1ae107c8ec49cb89c60f74253457382d20b246b88573095e12cc32682c9251e05a484685a50b1e131c932862306d6492c1a59295004a08e40f781091396339c6268b1b19c24b244f281fb0e421bc413249cb898e0b2494a810901ea45641bf835506964b4484689cb210e27a45cc8cd5023206c49668f3a93970d5428192d30472163c2639219094e16ac1fb857102ee1e843d281a70d6a1ca41c889ca9ae3054c625c14b110d231e915846e8ae715cc0a58153059205a4443c6231db115ce2b992d105924a3c31c8169211a16942c784c724ca188c1b5915924960d2c858929506fe00940f790a901ea04248c682b3254a231c62889e9173233e458f8cd50232221c6b8921e918f4b4c28186110b1e131c90c84a70b560f441fb856f118e05dc3d081a70d6a0d4c4e5cc4b16e2434c4e54ed99db24b5c90c92b38836139a2b9c57302a60b240b486232566486476c92d7883a23ec1f952d58066112a959c169059215cc0a9814b09ce106c76cc4c707f6059c9604573a5a20b249478169211a163c263862322b2492c1a5929506fe009411c81ef01ea10bc95992d32432129c2d583d11db215ca969c4c709c6126c059807f07f54b461be90d705223672959c44d25654b3e866815302960dc416483271b3a23cc0f182e0a59b04dc35a8722a10f0b24628908718d1)) (q (ReplayFast.packedGroup 6 0x128a978c3a125df0a2c7b152eb86ee0dd405952e789b613f2972cccf0b223342971c5870d7a154a926d24d056949f603a807324f94b4e03a807909514aee2458f54a5530d5c1c74c3b987630fa7eac4b11fa936f609a812f1b7915462a8860c8667071419952a5888211140b0529b83260582169c2d302c14a4e28a9286a17f080c85f528d82f605dc080928c9d530b1c75145c58b8a49342f64db1847e099261dc4b118751ab63568dd71d5236c2947c44308c517062e08586a51b01d401a528b993612cc65f52878b4614ca93ec09701424a1a93cc1a5068d49962598c3a8147025c05182b0965305445945229816248a2926c2850516161a91ac285049144160569104a453027c15851cd8086473290ec2c905c5480e0ce8160a3b72c741088ceca3530ec41f6436986360da418b518d86a64a6a8b9c29304453d262348f48a1ab05840ba50a789663e7a1fcc3e107f12ede25d844902a22edc95784a8976f12ec5db84a507de054485350cda5d248d467450bfa11e345485f42d18c560b4430650bf82020b8a6f3c7930ae137360d8917c992332446f38dcd1f4d412e18d8f3b81da1832797c1010069345616582cd00690b461688f2e992334546484f2f85a600d26c1cfe908d23bfa6bcc295044534ee17482e7058e0ca268ac231045637e2672c357069e070a671c10905d132467f28dcd1c21316e3128c5a81cb0394073860c98c33c4c1798fe498b70b4c18b4bb78976128a5bac637209507660ed81d896531124252436d86da360a46ec44707dd1d8e21984b10ec51bce5be89cf023231822b7c15309510df6281856e8207040c0b484c105920424173837d038a05ec0259173040918c61b8834486fb0df40814413826208da1bec2c902120b8c0b484772451040e164810308260df2214c4311651104e0b48867038a052c1b88345074a0ab4125918b004a43521bec8dd020605a426086530b5205a40e284c106e20d141d28285056a4a4c125809f00660fcc1fd425b89622e1a081c2c9020507fe2588cb08207040c12d88dd02d2130492686530d92163c0ff837d082632c4258863b0c2210a2209c4c10ca6163c36486110c72104c258842986a63cbc3de86e30c322e12209c6c90bb22edc30d92db16150df6364924d192e1b245c1861b25b62c1a0ffc6c9188a1b249268b6f0c364b6c5794103a4aa096c0b484c111ba43341be8169249a040c0ff864d096234ec5da8c6b0c3641c43e487d50ec21ca495489fd034e213468584cb086242fa0ffc103249a0df430881ff08263cec7978bd2882749340b484c10c220a941a9841323f6480a209c3531e5e41c42fc87cb0f9a10a437941ff820649341be862d02d231ac5be84330c361b8c317876d0f961c2422a80f505ce42c409f8d791a29040e926816906fa104c258863103fe040c96d8b3a95f30ca417041ff8962130427481ff17464b6c56741ff854a12c432685030c72184430d907125b63d143e587d10fa61f543e686f31e7a459c0ff86790d6e1ca407a844f0bbe0e3c3df85ab0b5e16b41aa82ef1256197c09c862713f518c62588b750c364b6c57c44138c7249341be861102d2104c081863102d2040c1be8c6d08664992209c63909d2316c1a98413054a08e490e92d298b719dc5b992648cef10cc2188c5a86fb1844950837d1a02315467282a518aa18b40b4924d173a186c79790710cee1f241aa8761068e336468a8c9113d9314e308920286fb4934629816906fa040c96d8b2486fb1934926816906fa1854313862f25b61f443e487d50cf21d843948af5054a4aa42ef81a70b5a21345cd8cd719c627ac648c4cb087242fa1bed24d029605a4648928f0c5a4a9493c860d251a0d541be91a9054a19dc444918c8cef193433b51a9a4f218340a5862d119e46369758d1498a74a8430891a92412463430a8627127e0d4c62951a998ae3cbc5cf518d82d24a3c64892a524f24a341be83550c1a052c950861104aa16ac32e84df23fa476c79288cea23707ec3d3425b8592096a87bc4db11f143362d486528ec74aec3e1436b896210c4310811906d611bc09f876302ea10a63848428a0f74634136503b82d2409e26086529d9f0c9c1d142ed8e861d2a12dc8dd04b60bb497187bb996a12c464d42ed84b6052c46e8169251e4b8c17681c5219a0dc41d28345050a092c01280332316137c1f991da85db1904324864d0c221eec25892e91a0631642818ecf0c2a18a431386c9174233fc1768d049d9f246494547bb91ba18446378d3d19d2343c28184311d9e18543148627204e2ee469c82ed854a16b42ef87b30f6a1eec3df87970e52150c176838e9d9f237449c814b02d23244947924d254a49e4946860d1a2a0df49754d2ba1ee3d420a5c37f02960d1a68ac84d02c63b3a12dc169251e130468a825b038a43341b883a502960d14142824b004a194c2d485e721961dc626f866284b73454660816909821dc432985a90bb22374311927d0c4e184412d8ccb06a61f043c6916f162d1dc668a92e3199e34ac68a92e325d223740b4928f0c22130462488ff2352194c95287710b5204fc24784cb122934ae68a88dd25c632d248ac4c1122a197268ad07b0c7623740b48c91251e130492686c91a560714866837107460e9409f9279068a0c9c9468285056a4a4c97486270e22446c26580f51a2a) (ReplayFast.packedGroup 6 0x47a84ac0db028941de0f78248a08707a481fc54b044540f60f786d0a073151c3065037875e103c1e54337857e0cda80bc19f02b136f60d1812a929b25346de8dae9fdf278c7f4cca902322e4a7e8cff505e6410a554caa9130206c45354fb783d20a341104fada50206540ba4f91a3a60b1c190804d05c53e2634483cb0fd3003400987e89293167c4a44f87883216fa7b9c05300aa0bf27a2c4b509b6129279fc295044d0db61b68d9d23820e824aec4cd12b93c7620384269e2b106c1f64eff87d6128a775c32121bd22164428eaf8642051a2b9c6110ae53a8613991629d2b41e40e54e238326056270bc5a50565384e02891b09bbf438c1124db7a43a1b42126c40f075e0f220f8c24d049207c42c24d87831e46ca4a6c13502663a524a4c5110b0d251e2e18586928b12dc89c49418182019249ec4cb09e1178611685e0924301646db89211d5e04cc7504921826204d477548f9a1ea087246ac2b919211bb6302860302a61bb447c48c381aa10ec23748b99e52377c71148978b020fba437c63d0c72230a06ec0dd01aa115240bc0ab015215dc2eb47f3857e0be20d9c0bf03651eb625988488d2b0854109895e8c9737e429f8e1c8bc300ec7c8869488cf0af4339429d90de0a742338567129116ce80b862e8a930afc1ab82f888cf119c4a0829d0ac624f428086170b3648b2233c55d05390bbe3158d0c853b16cc49e846705de16ac4a385490abe252414e88971a1a0c847d688d4853b251c233855f129216cc49e859705de16ac30d862f0f961f443c486790bbe205c14e85e105530a640fa822b1f110a764a382ef0b56165c30d862f0fa219e42ee85df0552119c29a87f308120a742fec3a9212a0f2a292c74d08490a7614e82a90c3618bc3e486ff0f961e242cb8f3f0a4a07dc0fe822b0bfa14144af82fc8bc340042e689448b671564233c467129216cc2b2893c8b672504233894905de3e5444b861f1ee616ac28085430f2a14de3c4916e88cf251c4a082ef0b56185c31787d10cf2119c46a82a70b32177a233c2ef1282185c31787d10f3216ac4b08f730a861f2437f88970bfa0bf440b889702322482177c7ad0b66251c05580a70c1e18b42f089410c2e18bc3e587d10f921e6437f9177112e3dcc32585ad128a0bbc17c82bd057e22e41b890af13b2198c24f89350ad10bbe2d99177112e24844a380a90132016c02c82b505463fa477f8d870a6e119c17787be8c9745dc7b98897128202ac05385430ad217f428482f9128a0d5449a859f13b2198c24a86528bc3251c02d8559127a165c30785b30fe6013c8fa862722ee13fc3048517112e197c4a2861b06aa0dc431c862f21023cf445c91ed0f961f443e481f503fa0afc33c86ff05c20be43df902107360e64115820d045a43641d680dd1baa459c2ef909f0302031c8dd45b380b616cc8fc893d128e157c4a48f451f6e225a2d9c94711aa026405482b90fe625042f0864b129215a430b85230c5e1f443ea86790e5216ca2f0c5e10f5b2524325c7ad08d917864a08947013202a415c805b11aa0a9c7f785ad128a251c46a89410c2e18bc3ea87290fa219e436f809901520ae415387f31fa224f4288859f0b6647c411945b3854e0164027820f0bc2384c78a903f1fc616cc81e8f87206e030c0c08133007a43b22f0c0590a7e177c2f08f1d1c2e192c0618397207204cc1d4894c9fa318b429185689e8b251c04c80a90572148c3168f45128a15a402d851723e93d1630d82eb0b2e18b402d8f4503ea0ca46484fb780b601643158fb70aa6182418f83550c6a1f5474391770e5222e446a82a7069e0e3a7dbc5ab1f5a23544b0c32112c13eb62cb8635054e3c422e0c59d0b810df62c9837c8adf12ec2b749cb8972272a54ec593243d2a1654e8a8497ab16048f9485b8b26216a5e3c5a70a6510062d08400965312ec5944bb581c2471a4afc0531f6d1f16141907685ab0b541a2476f8c223eb23b6c0710edd1cee029912287fb014c39d43fb87fa19441fd46e3807a018a182c13312be42ac3e2801100060c1236ac6112475124e3088fd088ef1b5423b835116d111de36a864d08ee1d8c5da847b17aa290c260884d09962eac30c843909262e74371876d091e04fc5e3449388ee1d8c5da8a43109a2eac21c84c1099611ec5ea91e30eda124c09f91fb821205d236ac6d514852f1e0ba80f50cf719ec22a46d58daa2e3c6c78bc68927124c1e88b8f21722f1e0818bc68dab1b5423a8b9c8dab11dc3b18bb50daa2eaa3b1c4b525cd1b565b486d5099612c4218847b17aa18f4307847723f6115407a8a43098205d4329813f0b1e1d8a8fdc47b0cf62f5236ac4770daa13f28d1c6230cba0a5c8ec4ee78f5616fa2eac6270baa197a5e9cee70c5d229e16682e28dab12fc5c7447789f24bd432e8661052e229c45292f90daa2f5427d84f908ee2e7430992fb17a64bcc5be92f50cc2065c32e8297070a0d5404f841d0392468c5da91fb0ca612c42c78f248dab290c97d8bd325ea13e4330865d052e4bcc5be83550b56069c45388a5037a174c5e690e10daa1f4432586790bbe0a9c56b46d5a4b61b5297dd2f5114e229427c865d0cc21b9c14b92f9837a290a97bc1c725d54bd69798b7d0c4e2f343118bd5034e43843ea872922fa2b5a38ac72921b917262e48714a5e7071452143dd87ba))) (q (q (ReplayFast.packedGroup 6 0x8840f081211b423b5498f8e52824305f40568da102423e647e582271c7a4c7c72082eb265a394c037827d1c6e391418083fd1c9e38ec99780c303263b1439d41219b4214d42a58e531c96105c0908e37032a38ec05f934e8243152c7298e4b082e4d6c0908e51034a06649ac535b9b42026c056822103c238f41188e430562368472282311c860e7c1cc935987fa38ea090ce4b08d214d40be82eb02421ac439f9352a69302b481f4e8984a63a2298fce3d04623a267448e429dab4c7c76a8e3aa63f02b40998e371c8a4c7c71f830726914c7e9aa81331c6e392c05f817d00a206847238283033638e4036873922664d5c98f83caa6af14fc7254ed5832a3b5471b5355882e392a3e2c7c51c853b560998e3b032e066476a535388d20f329a8c2eb264302b4990822087fb368405f80ad07fa0bac11385350a96392c7298417269f0c7472443fd9b4202fc723862b1c7a08c47218e891ca60ff47254e898136133a1fec17d0506105c1fe84691ca2067c71c8ec500da1cea1fec3fd1d1201bc9a6c00d1c820f3c29a8fca8c57368405f8e47015a07848bf8f991c9618ac2a58e530506105c34c8e39033e19929a5cfb700de390234cc0db00da05f40568698a68b0bac1104379a1ce0de47ae43b18186384a08dc1e91c8201bc0f08e3d1c6e4d1414984691ca206940ea853526964d341d88e4d0236393a1d8c09f03d207ac28d803324a2126c76983b0a69b38f471b84691ca2075401580250166106c7278e4d1b42046e1d78057007646dc33a8737023619aa9a5d33f1c954d160f48e4103c238f4015802504fa394c99d832d1ca211a4725533b84e24cec7214313834204b2187cfb71c810b568958409050e030c16a934b00764d1216ac0570d02452c39a83cb0a6a3f2c11182271c8200bc0f5830f06261834723827b02fa06440c48e511c72127416a8160a697030c2048057050e4c7449b8e3900da4d1c29a854b0796394c8999349061e391c14181890e714d26110802f02514d1e1438fa1044e4cb471e53459c7a391418390e6a687101c1d583d48dd3002408e40c98a6a393c1468e4100de0a1c72182951ca6014c13780c9081a176c374400f831a014c17981230e72451c8a7800f0439048e004800b02454d0614993111c7d46962ed91a4a67f11a499ec65b1ca13cee0758f3aa677393c9978e4b019e38ec6d08133030201bc0288e4f016a0c142348f171ca21a048a5878504f609f49848e46a67304cc991533788d24c8a849c40b21254cd62b58250a66717641595331830609d43c2427b80de09ec39c532f8812392a996c22d265739141838e3ea65324dc71c504384de09c413982771c8238fc8218e52a64f094c72047418e82394a992c3991c894c8e0968e36a64307840f582e6a63f0ea4724531d818601928cbc291083a16048cb531b860e391298cc3011c89411e0379046a62f0bac98ace411cfe38e2989c22f1b414c466d0930f81920a0411782188e83102498787410e921f8a987c2770bb610242de530d9f963902985c17d02554c2632d8e52a60f169441853038c724c0a982c2e121be4526026810c9cb702fc8a44e559caa09741298e5a9cab395412b8ef0a60718ec31e8c189fc33f8470d46e789be1b9a980c2eb0f9d4bfe0aa9158a5fb00441e452fb869606741a250cf833e125c0ae5019a03225ba812c4b31441406651381b114393ea607781589f1712cc4ea48478c1e4242421c34f057e0d5c8124841847e405241cc351047e0a9433f48378b4e3ea20b9d071219e4192010c02100e600b400c802b095a05cc9468841095e20da0b9c07300ea41747c58173107212cc41bc837108e210a7d4c4c31f5123d631d863d116d23be47a84af11dd3e2e82e802100e600b401480190056043425d928c9e4b08fc2d69018923f01e403b891e9bcf36c411f8de70ddd3c7e2cc8f249c0f45148324de39f1604cc78f4da78dea02226d2cda51bc6368c1298da69bc7095c12e8de48deb01dc03a86f49b4b36946f182631c0d4be630282e0a113130c8448bc6a4a3189c92852f58c6e3b8a80bca530966293228fc031088e147c80b84a2a5e72a3c2598aaea5e312cc54452ef94a212c452652e794a212bc529527980ee01e404a4aa195422aaa937c6390b2224fa3dbc60f0f6d496e854921d009a091a91dc0c306391e6e24f909a85ef0bdc33e879a887f276c5004015887e0052916c7350e59487e06186e2a3f318ac18f4247848e08126b8c61f1ae1279619389e4a3e706640c9920e93cb0dc44f291d923e6435a1a1c343056e49ba8f9d2f1250547c62e68586a3c70d5c31e834f2121412e0fd900087630ec424d83f294070c5c18d81a12096049a4edca0312fa42344ed51318a3e44c42514a0393b61684501855d140a478c2ac89ff132a07ec15190010f221bdc6d889bd02d225f26d8c3511b6147b66fa838e810f0124043506f83f641bc80051e38ab2166c4ff51778b9a45da8ddc2cb05c146ce20f92ee9faf067c93c47f384221fca7e7c05100a6015c6e14fcd9fae3f3c2068fcc9faf102420b8fd6a36312d4260815a92470eac1ea89230779170628b85c0a2cf038c07384a4a2c713142314219882e086289cc0b700c9448e0c180c70d3d43b62eb841f0cc1436630f82110a9119fe83283570cfd427e975866091232244059411f81b6) (ReplayFast.packedGroup 6 0x15b4196c47f07e63932087c10f1c7e00bc07580ed1c8a0c1c112854d2071043e989935506f20aac0748e3900da07ac0908e4b0a7e043c3f342ab83ae02c404e80e91c72008c014818b02fe06247288e3b1c8e0cb47b282931ca636847218e3f1c96091e9878e4e83af392c0eb8e530b7200a40118121048e02cc1eb8e3f03d60aaa208c56b0b7d0aae05a82191b41075e2dc80290046048412380b3016a075c72383d71c7e01540748e3900da03b407581eb01a600c401786570cb61834728818b0afe39342088f6709161a6c34e869f0df2445c87a8747120a0cac99782511c82411c862853505d6175c1c285d9070e432c1558e428b73392c01480230242091c05980b503ae391c1eb8e3f00aa03a471c806d03d6034c01885b91ca614fc98984171c863d946d08e3b1c9e05fc722869b0d3a19d489e91170ef23934195814908fe16fc2b583f28b7300c407480eb01da091c0148023024202cc1eb8e3f263602d40eb8e4700aa38e403681eb0cae183432d8e5103161a7c3a392bb1c9a15fe2be932c848f075c72383d71c7e03a4075830b0afe091c9898e431c8a0d2c89e42479c960f5c71f830b0afe3904202805501d238e403681eb048e394c20f841d1ca239340c5848b075e3eea123c1db080a03a471c81eb125e14fc36d90470e7e062c1238e51075e106c726457f83ae391c2bf8e4506064c2a2bfc405013e075c72383d71c7e01540748e3900da07ac34d869d0e721a7c88b90f50ef244cc3a381d91ca6392c29f8247002624bc9898e430afe15ac2dc85d9264a0ae22bfc02f0495091e20283ca83b31014069802f083e10747258e511c9a122c48283af0d89075e1eb8e3f00aa03a471c806d01d607ac069802f06aa06240eb830b2652445c0ec8405083e107434f8e4b1ca239343a3848b120a0ebc198824707b107660eb932b061603a471c83d71c7e015407580ed26360d54069802f03b240fc6c68e4083b301542b586550c1a15fc0ec532b83ae0c2c0748e3900da07ac0c483d71c7e015401880eb01da4c6c34f87472652445c1aa80d3005e39449958e4d091624141988e41207e4cbe2b583d9075e392a995ce3926564cb61f983ef09721292995c0550ad616040ecc1d91c814ca618580e91c7206241eb8e3f00aa01b40f5869b26374cbc7274f878afa195430641d783ae0c2e0928e4e848f15ac81f8e4083af394c0748e3900da07ac0c483d71c7e01549aa869d0ef243d40eb8e5126ae0d541eb8e3f01d603a40f5802f02423e1c2b5903f1c82043c47641d7a6aa392c7228dbd07ae38fc29f805501d238e403681eb03121a7487a835501da03ac00d802f05d60c2c476821d0fce183472081d72626252c71e8e430a22091c7ae503f868e09421ebd31b07ad1b161ec832b26691546017822287af00bc11041eb87ae09bc017822107ae1544729828303d515461eb826f005e40fa2a7c54f0aa10f5e137802f1c7e09e4720824b1c7e09fc72382811ca64cf471f82791c820a0472985811c9a15ac13f8e4726520d0471c832b0126034c24589050d8a1d1c1eb53299c7e09fc72382791c8200bc3685321a4320ca2849c18521254c7e0c6914b00a6049413d8e410d0200243c2827f1c7e152c7e5530d831a014c092813326021a048a58735223e04740088e4b08121ebc13d853526194c060928ed58dc63922762c18d000e000c01d811d1c7a1ac47d0873f0a6a1ebc7254e89881a0a0c39c4e8580aa390403786810f0a250672387c5831a38dc0c493288e2f048409346e9882e14fc1e546af845e250216ac3a90812015c092831d079604cc39f8e451c6e0b546de89371c7e0c0c71c82811c8e01b4891466f8cde06440c28e471c764c94742466f824a105c02b827d00de1a6c3c2869f21561a0439f86af0cde14fc71f8fa122da38f4175803b00ca4d1c71b846925fa361a337c06f04fa105c3578057024a1a7487a869f0e7e048433793531c6e4d1c71f930102551abe02b81250d3a43d434f873f024214d43d79353002638dc09582eb043a4caa33fc27f00b238dc0c682f31c8a463c8198e3b070e04cc1b387170e3244a4374869a8833196c723419ba1ea23b2090c1211c9504960618da08243393c0908e3f00aa05f420484191c6e06840cd81a3032a391c71c8e511c7609fc03684eb018e049220cce4f0812048471f817d083238ec063867f08d239440d2819f1c8e38e4762827f05e601b439d86998266368233fce4f083238ec20480c70c570c146d044199c9e10240908e3f032606640cb8da11c72394472380c308d21f5a1fec34f0cfd0de60608da08243048498d932083d74c64723412187fa394c71b8da11daa0de471d81971c8e066472881931c7202b4090822304424d2429a82eb1ca642f420c82830d5e1a6438d877901821f12090ce3b032e391c0c98e39024207ac0f48e41069a0cc44c5437986f2394c1fed34903c207a471e8e891c810de66d08133017e05f49aa935107fa0004001803b0e7638f413b827d0c56390c1bc8e4087fb04cc0909351017e05f41fe806100123f1a1feced500a204840be80bf26a2450c88e8e39050606747234121824236841fe8e37015a3b547298e45263e0c1c8bf43fd815a0ff41758da102423b540998e531c764c7c0c981991f323b1472885351c96361c23484150d621cfc1e643fd815a)) (q (ReplayFast.packedGroup 6 0x38dc02980d3041619ac02e8da083af015471b81eb00a61ce48a79133019238fc10e8e4a8373032471f8e4b00aa38dc02981eb0a7e1544091ce4b019238fc29f85ab001a39440098e39006201bc038826b1c82393420d849f07e6160c8fa410f819238fc0068e51002638e472580310162043c03780711c823934148849f07e6394c2c1853f23ea09aa087c10f1c86032471f80551c6e014c0f58739229e048c72982911c824c4c86241239c9607ac29f93130435043e0648e3f1c96015471b805303d60a2c1428e531c8214fc03790f311d90326091810f00aa38dc1498e47031a0322087c00d1ca2048c1468e41052a394c03781eb050e390c1bc80551c6e014c1498e47031a1a7c3a383110f0a1b1c34e871b0162034c0178121021e38ec1c581d7031a139c27481b902320d9a188c0131c72392c23f849f0fb23932087c123051a390403781eb050e390c1bc80551c6e014c1498e47031a1a7c3a382951ca602c40068e51002638e472584f9021e426c726847f0fb108a60c684188247004c71c80f10062006c0118029005e0884111854705a1043e20d879a801b00bc0878e3f02460a4c9a2810f1c7e048c14980551c6e063c7258469002638e407880ef03d6034c0178d870d621cfc185914700de01c40068e411c9a0f3c1a0853523ba08a42c183110c19076629a82228247391c72580d300aa38dc0918d870d621cfc894810f1c7e063c234805303d60c2c8a3827b2699048e0878e3f05d6015471b818f005e08940648220821f015471b812305e6043c72341239c960764729853f00aa38dc0c7846903d6034c1858123228d043e0878e4303b2132c1758e4507324c820ecc10f1c86015471b818f1c9611a40098e3903d6034c090828b0616090c8a381d905d60bcc71d8e47073a033c1c2814f0391090e0098e39006200bc03780711c82090c72641d98616015471b818f1c9611a40f580d30d323ab2087cda106f2015471b818f1c9611a40098e3903d600c4017822f021e14fc72981d900de01c47208e4d0522090e20e858104a2055c1f941d980aa38dc0f5818f1c8a392c23480d31d5a451c09982eb05e638ec723839b0d09043e34487e9079d004e08780131ca6104471f80551c6e061c0368e4b03d6034c011802902420a2c18581d90166033c6d08e3b1c9e04cc2048f490e760f5c72841d98026394c02a8e37030e01b4725805303d6101420e841f0d3e3934728873f03b1043e0098e5300aa38dc0c3806d1c96014c0f58e4306f20f6434f873f021e107420f8e4d1ca207661d784690791043e721837900aa38dc0c381eb00da014c1ec869f0ef6462489d84111c7e076472282f31c8e0bac08780131ca6196c728854d1c82104471f81db1c96015471b8469030e07ac018812109b2135c23f848b1c9a0fcc2b5824306560e141cd8e3b09d6393a2a6ce4b00aa38dc0098e531c8607642088e3f05e6391c32d8e5108d20de40c381eb00da014c1ec869f0ef600c426c847f091639342c083f287b3015471b84111c7e07641798e470026394c725841526790766721810f082238fc72580551c6e008c014812103b2101420480b305fe36843dc8e3a83b3390c0ec8e4706f2004c72980551c6e061c0368e4b03d6034c99f914683b3043c1bc80131ca6104471f80551c6e061c0368e4b00a607ac01781212636462434e87d70afe16e488687430e3611a4720832b1ca20764128856b0b0239341d783d908fe139c27c8367071638ea087c3790026394c2088e3f00aa38dc0c38e4b03d6034c01880b1052e0a447238e410662043c2bf8149081e11fc72685d107e5004e2088e3f00aa38dc0c38e4b03d614fc20b80130d86390c1bc86c51b420bcc2a68e468d87004c2088e3f00aa38dc1448e4705e60c2c36240138616392c20b84111c7e14fc02a8e37030e01b402981eb0d3a1a7c87a873f0d8a1b0c7219313125e36840098005079e046488e46c380aa38dc2088e3f0d8a39141798e471c96105c0c381eb00da014c34f873f0d3a1de48c4910d0d8614fc069803102420e641c2832b0b7a16fc0a485d90ad611fc6d082b9013e393c1f991b71c991b16725841700aa38dc0c381eb00da014c34f873f0d3a43d42088e3f0a7e0872361ce4b082e104471f853f00aa38dc0c3806d00a607ac175830b0aa31a7434f90f50e7e087610e80130795104601784110aa20de48938e428aa34c6c2a8828d052639042bf8e468aa31544208c02f08220a4c35fd3190441104618580551c6e14d4723854b1ca6014c7258417030e07ac036869d0ef215fc72085b9065610448ee45b980aa38dc036818701a607ac029910a8aff015471b806d030e034c0f58053230d1536144828f1c8639041bc822f208d0f5e1798418865b0194002821683af451c1758224821f1b0c38d86bf229e076c17982170542444202ace4b03ae043c72982951c7e01541488e410516390c98990c505d6048409542ab83a238ea02ac1d7021e394c14a8e3f00aa03a471c82971c8e0a44720833103b60a2c7218379055602c403681eb01a600c4369914f2276443439c82430292103c2b5832c821f0aac0eb80e91c7201b40f5810f1c860a1c1eb8e4b1c7e015420b830b23110f5e0748e3903ae043c72182891c8e0a147208331050e38fc0ed82ab016207ac06980312276443412181490ad6) (q (ReplayFast.packedGroup 6 0x7ac0068681221e082c8bf8e3e84170bcc10b41eb800e02746d0822f044238fa006c007016a368400681210246018417f83068283002402a8e371c8e368411881411c7e0bcc42a4141a696002672381411c7e39240f5800900020bac02a8e37031a001c05a8da10416390c0678e3b02663f1c031420b83d601bc720800905d6015471b80071b42082c17f8e3b071645e2105c2290e6a082c7e542298e923f2c2a587e31ca507ae02a8e37031a001c05a809d1b4201443c287390d0244cc72781eb1c86392409182311c7a3e64105ce4b0a6a086a0f5c0071b42033c185414185d6015471b8e47031a001c05a8da100a2050407ec1cf0f0a1cec34080fc839f001c02a8e37016a3684004811d2156392434386e282830bac02a8e371c8e063400380b51b4204cc71d82ff019e390c1178e49007a048c70986810016443c10b4007800e392a091c03d263903be0c08e3a81930bac0068121022a4c8a003ce4f000e032471f82731b4208bc1bc8121261e082c2048e5301de390403b82910166016471b81230fd6049602887850e72384c8ef8681229e00140338119042d048e0c681251c8d03be0648e3f1b42001c117930f1ca6082c0918e47052e03bc0928e371b0201d471c818b267904960c7933c81df032471f81db00de10246d0800704e608bc1bc8051001a04843c2873923be1a048a78067042e04640774123819238fc0ed806f081236840038273045e0de4028800d02421f1439c914f079e085a064ce4b1c92001c72280c9052a0a34720829304a638f472783a9024645a4184865e82473684028800d024214d43d781272266073c71b40c99c9e001c72580c90a6a152c3a040c9800e07ac11140079c86048c72582471b42048472781250812001c72691b722661d340648e4100ee47048df8e3f028209442ec84268283016471b8da1028219d413f832c828306040c682288193392c1238da11c9e001c72691b70e7a43d415580c91c7e09e447683110cea0bac9858e3681930aac11c8e4b048e368472780071c9a46dc39b87430246048402d912b050e224406491bf0b1a39a4729807504fa15b43ec8e390cea050446242ab800e39347258e4f024604841558e3f050e22642ae82b88557091c6d082790cea36644a040079c96393c2048da1024a048c028800d024201e48df8e3f0556001c1288e4105721b041448e531c8e250413d914f0f9e0f3e17582f32645094609090332381001e091812100f246fc71f8e4b081204941238da100a2001c729828b0166009402c8e37062239042c0825106e219fc72343118812368409280511c8a0e64723894105e609ec8a788ec800f10246d08125048e01440068121050239141cf83991c76391c0c182d51c823a1413d9133229e0f2c3e7800705d64ce403142d5850a0ad2155c123024201e48df8e3f1c9e392c1238da10bd2394c1408311045a38f472282ab21960e64012801700b2391c1028e3705e6155419088a0855717a47298e4f0bd6194c6d083cf1c8219bc72882470242392427a82d505550f3e14282b08247048c725432da64a391a188cda1024a0862185c1b91c75048e12380b1099e0ad47298da11c9e04942ec9229080a01440068121062238fc1858e3d1c8a0e7c1cc8e3b1c8e048c0c18fb72672390478b914b04f50c466d08405050239141cf83991c76391c0c186751c9a106c72887dd20361d3a185cfa121ce15547c842298452391a183d3391c75091e1238e3f099e4d5c72942478a6a0484143889924523e84757916c8487438c1114229873a38ea10ec2770e71086e20491d08417392c71f827300ae0494202800d02424c44729841d083e39347288071075e082c34e87850e7243d4340913307924cdc175821a8417063c02a8e3683d707840f493271c79073e0928293051a0a547238e411ca606340378e8883733914091c2eb060e0c0471b930d1c8d043e288853281df049c71b40c9852a152c44c4055801a1c5a009c2870d7d003e0c28f66801b00c472580131c7203bc078800d080a105c20a840f1ca63944726849f1f0e0fca006ce4f1c96003c729800d1ca203246d080551c6e07ac029810f02460c2c121822923bd03260078e53019238fc0068e51004600a40dc8e3b236636841178e4283730c2c0878e4b00aa18ac71b400f8616043c72580551c6e393c007862b1c75003e091800d1ca2008c0dc8e43021e015471b80c91c7e0c2c0f58e4b0a7e003c72380291ec60e7491441b99c96032471f82471b41048e08780c91c7e392c02a8e3703d60c2c0918e530a7e003c72382891c864d047274123821e032471f80551c6e07ac06982970522391c720818d05e6472a087c30b1c96015471b80c91c7e003472880131c72008c014810f0302063471d8e4709f2196c6d08e530246393c9878e431ec60e7448d412389f20274058909b06ea05440e7410f819238fc725810f1c8e048c144828f052e390c7208e5300de076c29f93130cd1048e0dc82430246394a0dcc0551c6e032471f8e45021e391c725800d1ca2014c0f5869f0f5606e410593131c86196c1cc8e53266616f2105c0c91c7e004c71c81eb005e411c0ebc2bb1c8106e629f9308821f392c02a8e37019238fc02981eb01a60bcc08781b91ca6090c39c91890e76452c8a781d7078a082c10dc32d1b41082e0648e3f00aa) (ReplayFast.packedGroup 6 0x82e13f820a8a3f0f8428f48998b2a36c2448c6f513c91f7601787dc8207148c08147d7815a1f5a42ac40f1ea91a8620480ba8123169404840b7816e1a8240bc03722711fce7c188168fd316744a34711897e1c4219ec4b706790aae0b182aa8fcf184c90242558c7209523f1c60f117d014e02991248fbb006c5db47d98c7248223ebc37525391f3e25a923887f312e41fc45c58b3a17120a0c49f0281047e0c3811e8f8b0a442c088a28f73180c8b047ad8526089a3cdc983036229b23bdc3570e751dde305860324da1274857450d8a02143495547478232075a352c61f0fe503ee2188619096618bc3d687cb0f921f4c38487610f0638d4859846f118613bc0228181025e03ec06386a523711d068b7922f22f91cee15f90968e37184c3bb47179e2218ba37cc4332116123c07a92d08dc7185c2d946db888248fc75a46d98b324a7a363c7890e12149c3248e348d8b378c70c46c39f2e3cac0998e248d7f173435e858c8d3b18a41b4469987ca44c4224810d009210021c6c38d1caa3962344c0cf03a11a16108867f82320bf233dc31923224762121c31906360a4c1214675895a365a337cf771e0204cc6fc46698646051a221c45f0ca5043e2cf8443088a423c087462b8b4e39ba0eac37303a917fe1eb86608bd319e492f45bd86e20f5c93645b98b3e043a2bfc63d057e1efa2b9c409084d154686583a48a9b10c433d44d9830206d226bc5e70ca5133e280861d0bfd106622083e52262118a208c0cf1d29018628880670b4e043c20081e300960182202c54b1e7d0f6631384df0ba619721ebc3a3074246cc32f43cf86a60d44524415f82b2057c0cf84a2871b01ec72a8eef04c63c321bcc0bd006e0e348db401d803a00bc086432d85263a0a188c107020242d2187c6270cc10c2e81a866086134c742048fb2860f01340258178860b08fc06442ff8ae2411419a42d3858e3aa492942bb81c6056a155c0e30326056a146c6511b660b9a143c5a11fb909f60198249049e0a44896427587ca44da128c25104ea37541168f7484eb08c41158dd284a33dac6e8822f1ed1091e017801b040908a683d8526844346c4329421d8b4a41e20f5c5930ae507a62e1865e83b3145c00f801d0aa608847db80b11da5075e31a81370d6e1f4a0eac2c71d5e0c8477583a107460c5c0268fb8839f0d3c52841b980f2106c7b041919e4e3b240988e208283067c9594121859e0b4a08dc6030c160c6207ecd790b0d03be05682228193164494b40938b563b32047c01b02024a9a046c10b247e253a033c3e5233d0186041809d216e092a02ac5a102d1004e697929919e500362cc85ad0a12379a005c40b03221e12004c0c50439001e0638e148007003417580671c7e015471b8003000e00248738e3d26760c3a004c00b00110036005800701a2019c71f800300aa38dc00380611c8e0034720933b1c7a0784009400d80c2391c0338e3f001a015471b8da1001638ec0998007016a07a415d8e39228600ec71e91191b6d01860038e4f00ce38fc00680551c6e36840058e3b0266000c049808f016a0a0c7628e5300c21a0498f8fde80cf3914033800304fe391c1398e4307320aca033c0030502394c13985e91c850036001800d1c7e09cc140827f1c86394c7238e45073217a4159400d801638ec00180931b42003472382751c86393c0dc8140801b000c049800c8017000c00380cf2086390a004c0d1000d000e98d8009001638fc001800da632015471b8007016a02746d08221044e43a471e82311c86033c7278e3b1c96046c1824003801638fc00480551c6e001c04e8da10242000c0998e451c760c0488c90fa8007015471b800301de000c03386810e6a015471b81871c7200240058e3f011a073c7218e4b019238f4129800d1c81032600382ff013a078472481d90435000e004800b1c7e023402a8e37000e02d46d08051223a000c01d873b1c7a0bac114408d80de01b47208e39001b07a415d400b801a015471b80071b4202340998e3b05fe002c34081231c91002e0048da100aa38dc0468e45026638ec1cd800d000e02d4028910f00161e140648187042e431471c81d503ad002e037806d0016390471c9101042d023600480551c6e3684046838703d61a1c07e86cd1c76060472d41eb801a019a07ec39b1c8902360f58e43001a002402a8e37000e368404680fd031e06047288e3b05fe392c987930880cf001c05a80671b4103f600680fd000d023602a8e37000e02d46d0806f00da02347208e3922021b620f5c00d0012015471b8007016a36840678e3b03021b6472282eb0732073c037806d2629073e02a8e37000e033c71d818101fb02d46d080510f0a1a04033400d8012015471b8007016a3684028822f1c86391406783991c7604cc0c0800d0f0a1a0476a400d80aa38dc00380cf1c7606046d0813300de01b498b81ce8013015471b8007016a36840288e47031a003472180cf1c7604cc0048e3f05e603f2004c00d1c86002472381419b42001c02a8e37019e38ec0998e4f031a02d40288fb71c8209ec8a59300801b00246d0800d046208bc0f58e3d03c238fa006c007016a368402880551c6e391c0c681410f0a1a04004800d1c9108a60f08007013a0882006cda1007a00320a0c0091c8e015471b8007013a01bc000800b1c82050471e81e31c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff47a692f4890b121443e471f890a11ec43e448590d20bdc3168e4506aa14d42ae887b090a21cc2cb83290ffa0aa483a87d50e5218647288e8710b221bc1a7893f117a0e4414e81a708ea1d8c43284b110d912162ac8874802b121400a43a78c2e16442d6871687130d542d5925c85ef0e241d3880f08ea029c04c81d107120e9c40782f710420aa440990750f9620cc38588030e3e13140848175243a04fc4038337869e0cda38fc3890fe90e9e1c482f710420e241d3871f0fea0a7440990750f961dac38484c109fa130426584db102a1c9e25886f88e3f0e2415480a70132069c0e4871f102641d43ea87290d720e4407a834f243a201a38fc05b00b20d5418a880306ae201c90e816322b11ae683a87cb0faa1c24394871f1c690e9e274844d05ee11f21c4c2f711aa1c9c1c483a70d7220cc44446b98d72132c01180170fda0434426847c8d73016483887c90ec2186c45c847d1206136c08c8907087211ba1d3c3890e4e1fb407a805911aa0bdc02d86b911721d7c18a83a68ebf1c9c02c86b911720e2446a87ed01ea0bdc32c8d0d074f11f444684db0c5e18cc48e87c9112610c408c83a68eb30b2496f46b98046235400b87270fda043417b92ed08f90e2646a82f708fa1c9c17b88d512320e24258876312710e2617b88d50e4e1fb40118017021a1304329838912d6087447f43898b1e0bdc46a89190e4e1fb407a89311c6a1d7c35c87590046220c16e86130552016c1c488b30d3a22aa459c35505520bdc46a89190c26016408c8d751e3d0e263f680f500b2016c33783150d8a22ac1798d75026e0e243de48838e4e0bdc15480a9014e01640a390a911560e1446483570d891c9e17b888312620bdc46a88831232029c04c81c911ae05ac07a8727023220cc4554727814e02640e884e9034e0aa402d80591e4636fc78081371cba1acc35b80371e4e1c2439384091c6a19341cb822f1255220e05380990392235c0b180f503a213040d382a90152220c30d86530c5e22cc3e987d5059242a41a3834b0d6e1ca41aa88a3026e0e542ce8119125922ce30d862f0fa61adc09b811919ca22ca441c0a7013207440d382a91066223431787d50e52220c10e90dd1151235e053809903a2487486f82e309f2181418548d5814e026446a847503a1235615487ed08ea042402c829d03623b8c46a88331055235608c883a9177042445d916291a301647f042f79f2a0bda42ec05b00b22172440c2a702323c4a17bc0a7002e00942b2862305ee132c1858205215121767e88f2c906718a468642a991a2236c44088e90c2e20cc472885d0152026415c82a900b61664151902d1fca14fc38b48818132217446888db0552029c02d80591f2a2204108847b1afa074433748d191a220cc47282a90abe156447488d70b2e0bbc440861b2102140c72888e091a7016c64848d190660aa4054809900b607d446a885c906720cc2ae88da9067233441982a90152029c854814705c20e14302865e919b005c0128563040920ce41988810552016402d83150cae3432419c2a90132005c012885d0422158c36082051ccd0aa615488e50aba236c419856711d120ce46890750f961e2415488e510ba158c8b788d69013164c82f42a990ba0aa472388cd10660a747f188091c92392c4904833919a391c47488d10c320ca431488330cba13042d586530b1e233e1518716919b391c46888cd09b6234c4748619014e008c27a84f908ea0ca446786331d0e20cc07a90d4919b391c05580a709ce233425c847d0882392c2314e4785520bde23d846c85530aa4474885d05ee159446b42f79c8e236c28084cb055223a446892190b5647641aa83231102202408c8d7104220bda723c2a90abe23a2154c4cb1c8e236c72888e1055216ac43f4e5180b6393e28b85cd23e90aa672388db0ab2235c42e850311a2165c02d80590c32420438b823104560aa42348db89c9b0bac1944e4b821220ca724c4e908f9391e29a8e47106623347af908c8a1b142c2864e478c5a132c32e86290651391602d805906520b1c8fc45bd86e20d242de488d8c32186c4464e43a5d617fa720ce4107da107405882490b0d39062c2858b052241da71fc0f1254d1ec63d885de9c7b0dec0f44dcf9b9e0df271dc07523d538e625a84bd089538de37b88989c33010c70ac3a9043648b41de4121893e04826f3c06d225d126e24d841b23510486090834502c1003e275800e8adb15b49a14de38c22184c67d4dd1a0d6118a6d8c3a9082f015c20b913494ef183453ac449088e00d2539cbd719160d5c61c47e794e62a0c53a8a770fcd36865ac82a51609361e31787cb0f3e1c5c12985709b0302bc1f647cf8f9e13f26bcc6bd21e20c5a44bc41d112d34be0369150801f101c063800f23690cfe0ce833f1f511bee87086fb01912ede3018601094a19442c34a67881a4692524c1a1032a0e8c882483d8cbe46cc33043d7832e0e741448385058e18a418d424d90aa470c1264373907a0dcc19083d693cb0d4c2cd82a103f608a24a3c59b198925062cd85951ab124be31484db0cc1246e1ab905521b10d6e2e6835a8f73065c185411b82360a4c3dc433786ae0cda482ca610966299a3cdc1b114a517ce3cd8aaa862717cc25140eb81d60c4a462c5cd1da5057e0af84a89187166495a46bf8a2e1afa45fc3c102d1) (ReplayFast.packedGroup 6 0x5c102809901520ac40608251014e07240e884fb1bde148419482c708ea34ec0b184f90156194c29484a7213a183430a82a906a60a848c189510e82256a060c0990152001415880c105520164011801703620a7423a8217021a0a844a6421780ca0aa406081b1053a044c00b8025040a026405482b1098237bc10e824b010a082e02c838d02663692089c56300cb0aa408982f70c6e01944ad4113800a0bdc31b85690152026415c80c10552016408982a7042e07d416f85310a5a253412983950e421c9437886790f4e230c11c85ab0b0e082a129c2f70c6e016419482c700b6213210bc0a901320ae417b86370ad2044c19482c70156016c02c85b90bae2134105c0a9004a092c1548005054e0bdc31b83291d0e082c4b28f251191082e154800503bb077431a411385520bdc31b896b00cb019431a40d98a62194a060c0d90b1e03040898819000a0aa42b3855f103e206c1538353208245ba06cc0c11026036414e846d099a194c40a84b91015030606082f683bb1f54394918c8277170c2f6411385ee001415480a90132016c02c8813022604ec410855706463b7c15882a11b0504ee40982a905ee001402d80590c5a41d419487d5058e3a1c3148729100e0c7c1a78355071e0a9c2b1881e8227036440982a905ee001402d805908da20841949075058e18a43ea831f0e520d548c640d985ee11ec060c8210552204c30c862f00cb1f54394800506520b1c02d8059109a4632002c0050ff900ee2d688c2800b019423a8865000a00ec09781a7090a216403280c10f961c240ef876310d900ee032847510ca00144348113022e046442c861902761214154806501821f5439487d30d6e1f2c38487c90076183c027843101b204c407c8875042e10b40ee820b0da60b143f5866b078a094c19580a9057a0cbc1738f591c1910b66b18d6709f211a46b442c584fe47841054217890a001443a82a910b200ec06087c90f961c243e986b70faa1ca4434811901b203e421881130c32183c0278391072a190c1a7827303ba085c36982c50f7e142c3f5866a84a7142c3df40d98c32036409e413b90d22164242800500ca11d443a861701ea0aa406087d30d6e04f43ea87290f961c243e4803b0232219406cc60f0d7238d4218827f0c9a19040ee8457042e0e5c01e910f0d021aba060c62f20ea185c493406585520a740d880a70132074400288590c5a20947a380651d56376a032c859104a18b47a38869000a029c23e84c5250202640e880ab08d22484273849d08c500ee00288590c5a209415480a70132016c01d829d03a206c46e981311e8e3a9201dc05b000a00ec09982f708ea04bc6d682df1bc2380415481ad00ca13a442c80c100b6121441284c10ca637fc3f98e051f0637f427484250e9a1d3c89987310ef2036410d8dfa81b3016c6fe88590c2e18bc3e590330f3e37ec6fb83a9008e0ef413b85db04a61b3c2dd40c180b637f4212874d0e9644cc3a1903710aa185c319886480770014032882509d20bdc02d80d9027610b409880c11efe3a9416f8f69007624aa060c4e900b613e48098ebf02d6030473e442d80b6374c27c8e028277415c00240ff83be134c3ba913301760f2421a845681b313a402d900b1bfa3dec0988ebb02d639e4060c0371255019602d80650812102c6fe900d026613e47bd406580b638048058133082a3dfc27c9012800b016c02c80051e0a01942048f0880cb016c02c80051b720bdc15480c1035a06c409a8e9105be3bb401d80650d161d442128f088183216406086170c5e1f4c35b805b00b200146dc8f05014e026476e813703a200e427488831e1103062428874800b121443a885900b2185c31787d30d6e03040028dc31ac204e429f8dcb1b8e37042048045075203d415481b1053a11d40d481ad10b218bc3e4860f0132016402787eb10d2219436080f7086225340ee82732211001615480c103620a7423a81a9035a069c17b885900b204d400280ff01b200ec09d8e9b05be3bda09dc3c710d10366032868b0ea20a7442c82a90c2e18bc3e8867900b2036479b840d118610b207fc6170c5e1f243b0863312060f1c268847281b30f1c3b1891c800b0a7423a88590552185c31787d50e521f2c38480d90002001401e80ff04fe09cc1c7864d08b2219207fc8590c5a0bdc0278739229e393410b40d9853a11d442c86170c5e1f243b080650d021dcc06c8e130fde1fc4353843109aa11ba06cc8590552185c31787d50e5209fc1398353071d030642c86170c5e1f4c35b80a70132016409b813b0072030477281d109f213a479b8f39081624aa060c0a701320bdc42c86170c5e1f4c35b813b026e00e429f853b01fe21bc0e884f90f921f2c307882500b2013c4468f411e663d0c6bb84150752463c78c82730d5e030434087351a5e02ec76d846502ca07743df8e6101b201ac333488d814e026442c86170c5e1f4c35b813b026e00e429d80ff10de07442748883881224aa437c8590c5a0164774840908fa13a449540ff807203d442c862f0f92183c41280a701320164226847503a235bc7749163263a10bc341867321f2036407f485990fa11ec23c8fa3014e02640e882f700b211f41918e7125e921361aa8629063d1fb641d84cd107d1d7e3f984a28e3f182c231448585ee029c04c80590e3e074424283231ce2)) (q (ReplayFast.packedGroup 6 0x7c62d285c307ca09d414381f10c020a3c0f4420b8b86136c0db820b23ce180c31487e91cfe3d1226ac5010c3a34aa045c08b094d134e281857e89a3102c2124485800a189c1ec909e88e7169486d446d83c61fa222bc6050c120b2c0f486d10fd110b62848e74873b007c85043738a2e4b8a1b2c5a123e10d6e03f816101c60cca197c2bd05c10bde2d0835a858b0b1480041d58c520752177d16f03f60a84162ce370f210a7614781f1053a40f20b6d13702da1fa2158c0050c520dca14bc0050c4e21fc1ec8661052e232a154c02f25a90a7630191a9093646ba129c6270b9a197a128cf5123ee115210bc00514ea3bfc01a420b896a136c3038601094615f40db41dd8af2198a0e9c00506c906de26d865c835f07a48f386050c020d1c0a085848337174432f417b8c7e17dc15387b11ae105b628e8f1482ab00144484143a4da180c1b886632326483c0ab8155096a128c11083630b4a465a07fc93d23cd02a639487e2814f00f405f8e968133173443f4059a53605ea012c5a503a5008e00281071e5d005e79d8126800b008c23d802308da132c07f8025000a029c02c80171f2a0ba417090a908f2182c3548099028605b40b58653094a4b6490c839d0d76234c738838c8133008c00280ff0ace02a404c8870804b008c00b8025113d03fe0118327000902ae1d483ba80b717bc2fc85b2809f10c438d40238156008c02788732206218a027c023009e02ac0028017004a148c07f855d10f6165c431887710f2140c1028eaf00b618bc84087c908ea361c3b0886510d239c42d5843108de132c43f40ff8a46008c2b4821d10c502ae14e804f004611f43fe886920ea1f4c3c188250212458c2628441042e2574436405b8c36214a027c87d0047008c027819b0986202a027c04f035e03fc14e81dd0046016c23e84c5096e20fa02dd0750f921d840028387099a10e486080fb10561314444404f835e077401180ff053a001405580a700b6016441088ab0232013c49c84e7099a37247948f0b045e11f42308f1b073e24820d7c0230336131441d404f896e11f2011c023033622ec3fa819b004622ec0db820b1056026407f80a70336008c45d81cb11a23a041d4829d12da102402c805b0cde11340278211041a086c39b91330e5e0eec000805d1b7e375c08a81ae8417001475782ef119a15a20dbc909004602a404c82b501b2234a011c19b0416008c08986530b4e20d2013c71f05cd008e0cd8027041603fc05380990046072c089c1090922182c8b140238ad2001419080a9004a3944128824b0226008c2209113021206da011c0a70132008c00b920102c20fec8fd808284a3194c72885a8804f082c0cd80ff0156009c01285630aba194c6f785a50bca14a429080a9004a092c00b8099010a001419082510c0a12440db4251800a02ac05380230cbe1974089839b09ce1104306815f05b605ea105c0d90415085e05380ab0882139c301829d000a069c49087ed02ea49b4952420b802e0094102419b88fa03fe07f8563004e008c0cd84bf097a38e400b84c1021a12d43288005004a081475782e7129e18143048e41036f213c422882b25ba212a0cdc0ff0ca6087448485eb002e009410280a91bde092c04c8085036e11d40cd80591b4a0e34098880a8337005c01282050152092c04c8085000a016c011819b021a0714128820b1042200c40c92dd1039066e02d819b042e36b41158dae842f08b41188eb6836f001400b8025042e3aba07fc00501fe0c8441980ff81fe22ac41581b7000a0714454889b0152026402d8059002e009415a8205054607ec1288ef11bca04cc40141b7898222a4329859f114a0a8c1d385591141066e02d8eb11b5608bc75940ff833603fc41090710f9611d40db84cb0562001405580a90046005c012839b038a13ec330830f0cc6043432986050bae0b9c2cf8204836f1dac3848475101e00140db8253102a12d432984fd0736198418786630c061d7a129c00509621fd426081c50df106de3b5870909f213d426d881509621be43fa419b8336132c23a84f909ea06dc30d90710f961f24384876b0ec2136c1298903123a12c437c883a84a7046423784390862241a0dbc4cb12622464427836b09b624e20cdc475000a02ac0538099004e008c00b8025231604341548653106a16848c0808305ce0fec30581b7265903fe054809900b6016412982c501fe066c49842c5800a02a404c84f910e103fe83884750152026402d805901fe066e08c8f011b7e08bc7ec40ff8fa61adc3e5870909d2016448182c503360cbc07f8f2305e60bda197c1151e52061409b419b800a016407a86ad038a20ea07fc4e9000a0164011801701fe3b2c0cd88b885ef0014740885d073a25a2162c05b00b23c047fa8df91ff6045409880ff882a03fa129c253000a43bc158c00509fa462c154c4bf1069094e41090710f9611d440784f909ea1c2400280a70046136c941881502c2077c07a81750fe9085e484820483bb2584002419b838a0432089c2c90c6101962648652800b0bdc31b800500ca39141aa853506520bac15480a90132016c00b8025022615642ae8951057225ac1538205231a421c0fd87211f7e3f047d286f10436446c0cd873c8227001415482f70c6e0194722835503b9030625b895480cb0094013811300ca0bdc002863700b6) (ReplayFast.packedGroup 6 0x29361a88a4c914f47fc453812897bb0d4452c4a4fa2aa293a496c35306a22f6a3a3c975069e25ca233c50308cd073e1a78a531462293c4b992b70f36073c496874696c32d8431787c90f960f3c32686430c1e466428181f502260d4c1a88bdb17ba119e218846710112ece1a9835117cd2ec61a98a5e96e70d4c5364b618c32186c5b9834f16c12e76732805b25412e5630582db2225219642e83ef015e383c432430b8c160c2c7a24a3ba606399242cc62710b128de04b80a103a20082452c927146e2292227c60f0a063cf42278672946f05a449349fd978212cc5cf48a5914a12cc4f6cc57173e34044498c0890b31b4c42c49b9895e2a7a47fca37096228ea460c4390afd22de3ea87290fa219e415291ed118522c65cc84b317750d0e91883428cef0b2c256834d08c5134e165834d2225121e3138a9d0c1e186c31787cb0f921bfc3b0848709620a5c2698d0b13fa1dec6354297981a26ec45b8431052d134e385905b0cee134c63444878c3618bc3e487610dfe1f2c3cf870b116223fc2438c5513da1dec66c4487857e416c11f833b090e3132458cbfd17fe26e44588439052f04644608296971b419c27690dc96b72d6c918823f10992d6e1a1823f169f2ffc2578c0095ff2e542598bb095d7434c6754343a4ae33ba187c6271b3a456418783430cbd2b1666c811913d92a7626d87630f731ee43304a778c7a18e452c4a7586a22b1252bc351143525b658d92b716311946328860d01ca38fa4b5ca8d1c6a2a6240cc355103211ba4b4c61b0c5e1f2c384864d19aa1154319842f21ee341a4b2c35114a9258690a860c92b7317471a8c5092ab077c683495386a2296a4a8c2010f6120be04d882e909f213c583494b896232ca459c1090226458c10188b2928b00c4094493d89b60a5a49dc03107dd24e65228abf14de416c52d42b7856e1832498d0dd15e924b607a80c08fcf190432687e6924f2a342598aac9243186430d8bac8d730d3c48145e78a122ac20ddc6030d71067e04d837703764c1c0cf83a50bce198a48ec4e30cc521b61a9886c923318f431c8aec922b48cc649489191222e62439c35310e5244663884b318a1240e481893e920f232c49f49038c36185c5c648ff973233dc82d8c5089bb137448292a9202d232e30b88ca907b20f465b48e986a629a2472c35114ad0cfe1a98a6a833b0cfc0ce8e0f05c523861a88be091b7236c5c448dd977e12cc5ce48db89662e0a46bc2e105d2041c2dd48d586a60d445ad44dda44e28da0dfc1bf09b9234e16490a911460d12468c2e105c6091c8a447b185961ec2466c59b0b2a33da44fc89f204a2c72465c6190c362ea2464cb4f15aa2bac4498afe862712d430083129167080429d430b89b60c2a455cd57179230b44498c7e86170cfc330414d8ffa053426d830a9153169c86d48a582d2353c63b8bc111263092450c63d0c7230d244fc4b3144d226e25a815e912708fc0b9489189622eca446c4db036e12d438f86ab09450c4e30384db062606da444c949012a173c1f648458c520dec9308fcb108921f6072810c83e70c040f942958c52207c32f8295063d172e1c085cb122d21be2ca8a128a2b21bc65c45138a26145243dc0ad01360ad243ccb4109662c8243acb4509662c9226ec4dd09f903f67e580fc8a2b14541a642cf8c52498483982ce8feb18a41c187f490e70d445f1486f89663252436c35117c921a6019801f040920ee31e883a90cb251420d885c905f06ec25d814d105d218e163917490bb110425b84a982be038c25448598a761832429c4b11615213e2598b0c838307040ba444388861832224c4410c19111e223844907de388c2534303858e0c0c8ca8126869b042c1a6484d896212cc60a48258c7a20921a6c10500690b3e167837b241a0c7c2708937024e0d34017894a909712c454f4845859e0d1c49b831e907f0dec49d483d8966324a169c71f05a520ee31c8c2a906b038418d4833a5e22a9a415c0e3021920961a886d4853b0edc48941e98b86167414e81e885af0b5c8b741a5912a069424441af8b8616740d748218a024072243c4870d9d0a7614e816c903f43b432f481d8f0e1e4c54e481b8b9a3b5a40cc4cb061d2056820904a834b069493883848ccb189c2e686649027027c05781c8901f3974779825d1e1d1fce48887f290170c9c3b947f38fe61982403c4e11007175c33147fda40605843fac4e10cc1016602c81788fe70cf490146e58b9e1b923f8c3810ba91cee1ab81b112a61cea17bc3e505ed1fbe11f83fc8fdb24dc7d647eb802e0c7a3f1c0af0bad1ec600e82e68ee30abc3b847a782b60aec123894e8ee315f42e487708ef30dc4939926c8287136c0a14005800a37423bac0051c751dce0028e428ebf001453b471f800a29d22dec0050b791be6002883c821f001408745ff800a17fa0dcc00503711b9600288ca8da7001485a4311800a0c42169c00505a51546002855085a3001416846c1800a1b9235cc005213d1abe00292ea8d53001497b436d800a0db22e4c0050b911a9e00291b28c7f001494645eb800a42fa2f2c005122916ee0028d148b0f00147b1453d800a14f20dec005037914e600285388afb00148654579800a423a059c005016500d600280348a7700148354499893244da285c32924390a1e1e0810284eb136c7a288dd094d))) (q (q (ReplayFast.packedGroup 6 0x237c08c85eb0546251478941fd802a10ec2db84e90c5a0ca443085eb00622bd430d862f0f921d84316832902522bdc08c843108e211bc20a8f211e4e36fc01e892a83ef0acc316832911ce17ac0198031160618b41948c630252046478985591b7e08941178f00839f031436b4015804a18b419481cf03ee00540fe861b0c5e1f2437f87d10cf21e645348ab50b2228a41538ed90bbe2ac454485ab0c4e06dc54a8a9f2596487200ac1f70c3618bc3e587890c5a0ca480081f5002a25d485483ac802b07f430d862f0f961e2480081f503ee073c01287d50e5218b41948549215200541ce926f0cee0a9c1cb838f034e0d5c3b192ee8cef42a4197c8931435005630d862f0f961e2480081f52152164c31c906d1bd20cbc00a45498c3618bc3e58789200207dc5ec439da1520f3a14bc02514dd07f623a81ce83ef10ec0fe81f7039e186c31787d50e521f243b087d10f3215241ce887324de19dc1538ed9072e0e3c0d383570ec6300c61484b1052d19de4498ae8873b07dc2a4843b03fa186c31787d50e5218b419488c7243a19dc083926f0dd60a9c1ce838e8dd70b2458f84b109ba2cda33bc62d0652487407a88c702e61bd40fb85490b2210ec0fe81cf0c3618bc3e886790f321f2c384864d0cee0a9c76c85df0b561bac71a89688dd733d418891f48cef2c7c71a8b2c8a9310ec0fe80250c3618bc3e587090c5a33e44558329118e0b2490e80f503be34d426ec1532161113e2d885af220d10ee3168bc6875b07ec04841fd83fa07da00ac61b0c5e1f2c3c4885b0c1e18e428187bf075a4004023879f0dd61f2437f844f002a30220fec61b0c5e1f2c3c4900103ea18b41948b60802b1dec00a41f7839e009430d862f0fa21e643e586390c1e07dc63f8afd11b2164476c8c7b08ea31440fe87a3096224f463441fd8c3618bc3e587090c9a21cc3168329243a03d44ad41f78c3618bc3e58789200207d4316832919c6231c17082bd03f618bc3e587c90c722bd456e844f1049073e30d862f0f961e2431683290b6e073c4ba81f7200225fa0fbc1f521521d1c2a48972839f18b419480250b6e30f40e6843b039e2f9c2b485351bae19dc7c941cf8c5a0ca461e861b0c5e1f5439487d30d6e1f4433c87cb0f3e1e2431c85932002216c37581f703ea07f485481cf149e0a9c81185df0b6216bc3cd84dd1bd11e6e1a791571a761e6c52983b701ea108c4af8136949f41b44938de8839f18b4194861b0c5e1f2c3c4900103ea42a461e87d50e521f243b08a4f054e073c2a4879b072d293e836854914b510ee2db843b14d119de7c78f8d00ba385221dc62d065216dc30d862f0f961e2431c8593200207d4854843b120a0f3c49f443b8c5a0ca401285b7187a186c31787cb0f1240040fe81f70f3e1bac42d8503087618b41948789200207d485485930c72183c3d18a5f24824174220851f0cee2be221dc44d03ea42a430d862f0f921bfc3e586390c1e0b8415e8f730f7e0eb41dd872d149e10ec3334c3d839a40642b485351bae3e4c7c68f8f0246472410d4bc7865222ea587c5a31c3e23a24a8c3cf11d3254416490a9243a23a492540258ac6009252ac4ad121123a6101882a8b6f18b4208c329117611f20e1c2bf0d090246449898a804b18b419480250122070c2088a6911262952208c61b0c5e1f5439490a9243a0874026913f1b3a0d54621918d161d070e012809111d2186c31787d50e522f9c0e18a6919ca0e5c1508ae883872f9c474862d065242a490e8a69009a070c1ced13f187905ce8748fb71b39024631680250c720ca40488173073a08744498bf2873b22ec31688c7059240ec10e90b10b1e054c48a8f3482e7186c31787d50e521f2c38581690b6e224c5748dcd183d02460b980258c3618e431683290b262f1c656907123321f2c0fa879f21520f3c6f48cd91a0e342c2d2802501220f441be85ab0bda44140668d990822020c1ce86629a1707ec50f4d078a92405a66cc4750c72164c6568bc70c5a0ca430d919903ea42a41e78de9146e15249738cd90a3e134c57c4549a0e21f5439487c90dfe186c1ab8ce50a920e3c115901899b307ec56f4cad978e186c31787cb0f122f64800439d8ec60e725ecc1fb14392f1e30d862d06522f1c8cc81f516c322ec57c88c7057a41c43e487cb0e16186c8cc85930c722d846f4844f20b607ec5704bc78c3618bc3e5878920021b240fd8af294272e7c0648b9a8483186c31787d50e5205a41208a13186a353c0d88ce484830d4c12088a586ae0a941c7424193864a8c61141738d92310a06fc35117b1005683887c90dfe1f2c385861b0c1e0afc19b8173048215fc7b980df002916de82d89be8a8322948818ca6849b09342a043c78a1216dc1e385408a272f1c41b851321112f965f28a32952b25fc54a8a690ef629524eec9dd19424adc6564aad94de06c455644d38c16134a638c827127906fe25a81be8e770d3c39d430b8c0a0c2a459cdbb1165147e25c851e8fbb00c43ee430d8c1e378a075c30d01d50e4e31c83928d3312e434c42298b3608a262ec4b3127d3036163930494cf09dc533436d8dea0db25ffc1e31b6d07ae31c81ea899f1844267441989721062062c0c52661001e0c2800684330a0410c410fa4f2043a2f5c5eb11ad2ff61aa925c97cf29a44bf81b1154d2f9651e81b112e1) (ReplayFast.packedGroup 6 0xb84171804d2131164614585d6890312045604549941a2f3408c8d1c89030c9c23c8481114e157c3118155011217fc1ba82271486260c54b8a2b12ae2ae22a0c6df0e0913b608c8f0089bb163c7378ccc89873cac79385db1e25121e108866e89030c9c77582c70c4a303400e80e701c2218c18d860d0a8e45ca126c70d0b5a0932238c94b1931100e201908888df11143f94451995e12bc65c44038986169c94784030096020c04f83f3217110ee3fa8629096a10ec26d81b7011610741f7827500620562227ca250962288221dc37b125d0fe631481b6878f212c54442d19d461b4c168425b84b62e0a1d9c61908cd0eb61a98a32873b2a2c2598aaa872b325c2598cba871310cc307862f0f96140c31c87bf057a2022197c35311c1090632487e684431814166814c83fb2bac86984b11a5107de8c98d7b0cc5075e3ee871f0ade1bb43af83b3006906b682e88ee812312c4532403b86964bec15d402582d2300200ac015004a2b5c5be89b10c6a1f54394917d036211dc5df4025802a18b4194861b0c5e1f543948025139e266c150918d06aa0d5c4e190a902e6234c6ce9159050a3a2c24040258c3618bc3ea8729002a18b4194802516e600ec048835506ae29640d688e9002a186c31787d50e5200945b9803b01220d543168329035a075c854921d11a6456408280ad0a6208820ebc1d7004a00ec00a861b0c5e1f5439485f322f9075e0128015145506b63168329215248746ce81a9809a44fa048c38f054228aa01dc025002a29b2012c61b0c5e1f543948015004a02440d4803b035a46341ab910317ed06b630d862f0faa1ca48be918d03620d5c611403b86a6186c31787d50e522bb40eb8357007622f45a141a98c5a0ca445d8091004a186c31787d50e5200540b482c9215205cc90e90b1007603d47458153056606a48c682a118c106a6591863316710246012861b0c5e1f5439487cb002a18b419488bb06a602440d49255048206b40eb918d06ae30ac3c481fb22de124c2438c3083af2d544528aec835b040c16490a9243a42c407a81530c6634ca0d4c62d0652005430d862f0f961f5439480250d920d4c3788cc103522d24150918d06aa0d5c1978c2a8353040c5898bf706ae4632048ccf71646040c8c68357180d009630d80150c5a0ca458088e3004a22ec62a92c30566321c15185991b2639942588c6b188a02442f580d98b4e0fe2048c62d065200545808c870546186c31787cb0f1231f412f838908a21bcc0eb403b8b46409a012cbb3059242a490e90b101ea04240a98c550c6631aa00ac015004a25c400a80251342262431a87d50e5246348be81830b2a18e41a98e650fa219e44028801007626cc81188c3018e13b4227403b802a00944c489a10c5a0ca406c4025802a07dc012835303521654048803a8353009431a87d50e521f443cc87cb0de200540fb83530c5a0ca40fe8a190b2a0a848be918d17ca06b40d48829105a2c3c518823f11320d642aa826903f2290451c88cb078e44820feca1920de28fa012c02503ef0054316832903ee18d43ea872903fa036415982a122fa0e267088133026a0eb4789432fa15236740fa926681b3165431c80d90c7222ec1a9906f1cca22c410e8b8a83fb18e41a985951cca00ec25689090b2a215c45d8ad31596140c62584b103ea2b2456788d70b4a0fe20fbc015158e07dc5bf906f05462de41d3855916f507de56385950c7241bc5bc80d98b4640ec46a8a551cc900ee31a87d50e521f4433c8ad9054a230c01d838f0b562ff456a40918c6a1f5439487d10cf2291415383a70bbe0e3c1c48a40804b28cc00ac025012200544ba89850b22186c31787d50e521f4433c82a512de0e9c2ef918d0712260200ac091002a009430d862f0faa1ca43e886790f3218b419481f70b2207f4159832f08de186c06c8951095a49ba197c2b30b22186c31787d50e521f4433c87990c5a0ca41ce84bd01b20a9c76c85df072a16ac2d8843b17fa463206cc32f01b242a21cec62d06520acc2c8861b0c5e1f5439487d10cf21e64237861b0c5e1f54394901921b907f60fb809103fa005214bc4f910fd07f630d862f0fa21e6450e8ed90ab229aa0fbc091002a009430d862f0f961c2c316832903ee23a449c41f788ea07dc04880250c3618bc3ea8729155a45f451641f7852e0246012861b0c5e1f4433c87990c5a0ca40fb81fd0b220e741598091054e3b6481185df0b5e0d76708902d247640aa048c61b0c5e1f5439487d10cf21ffc04887fb02d20d4c86e82a51186419c274838f018e16c42d7835d220d0e760fe81f7002a186c31787d10f32263476c8559139907f60fb8015004a186c31787cb0e1618e431689d110de416c79a89c5095a036446341f7802a009430d862f0faa1ca43e886790f3218b419481f703fa1644159839d08df0a9c76c85df0b620e542ac843b84d63844816902b00be36c21cac35d03520e521cec0150b6e07dc0fe855909820a94329862d074e232429888c683fb009421d81f70c3618bc3e5870b03fa0e7415980150c7218b4194859505423cd42a0811920563c4c22883ada3fe3b0a1cec2b30c5a0ca44f68cdb243a0a8408c91ff1e2507f631c862d164a41a482d8f3515de12c446382c909ba2cea0fbc015004a186c31787d10f3218b419482b303ee07f476c855918be)) (q (ReplayFast.packedGroup 6 0x2a92557c8ef061a32046178d5519f62f2c5898d59246e187c15f917a954723bc3e0878d157a397c55b4a91861a23bc55b85f3214a397c55e4a3fa5ae1ef23c9caab0b32184c3e18793009e348460983051a491ee61e78f1f0f862a4437f8ad68833232423a8a3f154618443dc8419152b26d45578a708f730f3c477924f152a29c2389d1a30bad14763dc876289531eec6248713246e11543aa91450a39088626082e304424a9a1f7c4a907de4abc0578e0f09492ce668d8cfb237a351a594c2bf09a9210e6408d59185e210c5e5498993123562589cbcb1ab2416c617458b8b1616142e88f5890bb219447d885c956b28d41ab8a4a954b2a9470387c29277007451247159302456c38a8a728f73136c0b18ab50f711c4e4778ba119d2337467f8cfb181624ec97482bf0e26133a49dcba11a06416c60547658c26326a0a6c4db1652182c302814c89473a7c6da4447997e2e4c65487651969082e105876309b612d4409844704ea128c49d8e22961f18043f44aaf948e2a6c52e873b155d2bae65f8bfb17261cec6544ae995822af43ec8ab68fc704ac33180ad0fc52b5e5238a9b0ef6297255ac6031e892ab67f48136955718f431c8c3693a74214878865e936b271c50b89b513a620e450a4a3f947e3202552c34f14b905360a68f44954730e450b8c8b17ae349c39d8d5283370924368819a952b3c7c54a8714952f1b44841865e952b28cc54847158e2a193a51fca3f1a8d2a4e331828f8da20a3c1c280331b012a464e3835713692a362cc8cd0929b25347538dd502623b82545c6551e2a1612544ca7b233229fa45bce6514f629fc45b84509343039c25a89a081bf037c732469d8c521a748648a0294df14848f74a6d8b3a170c0f485ed0c0248d43f449559c6a25522c6c58d0699222e273888a94d7074c01a860d0066427201ac1d3006a23ec2c2858b0ba209224e6c6350c1e2732532cc95096232ba446c8271119024604886348a8714042a148b78c2e4662048c3cf139a024445b8a43951a12c455147e78c6a0f3c316860f11a61f9c4e6c7cd0f7a18ec31e88e3116e2f7a355c92f0fea136c1fc84b507021aac04549618b9a189c04c832d0cbd09665428a51079e27344b0862f127e1f2c3ea8a430e16166c394825914d527361e78e650b36273212cc35720ca09641c749cd8b3230b2410c8cb10422732527c63b0c7a2fba51ec441096e042425445ef94f60f3c469860f0bde18bc51e87cb2482293c3d145ef8c2e11442f74a3d9502292c5328a349043232c31787d50e521f2437f87d10cf2166c1e78a3d24822084732863b17bd28f651e8e650c7618f447189bb2546305251ed2e7147a12bc5c68aa2947b2a4c51e877b12f9273631787c90dfe2732535c59917912086465860f0c7a314c5bf8c6d1906318c15f84391041294631d863d14a11ae631e86b883d3170c0f4865c948314045204a6586ae4b3a530c4b3183d296661284b3181129565f084b317b5258630b861b178a17be2f786170c36314c5e7421789b612d44b0821683bb07741a24a5399ce34b42588cf0949f18ec61f4a438b32166c63f4a418c1e10cc8174a3f94162f2c617873b1a3528ce0d88aae9463484c6674a25a4960aec50ec0ad04964bea504d22108a127b61a992bc93a33074605836b1825273e15283fc939b2a5451f495192a2285a4d0d167255e12a24c6c4b11521262611f8c2e8a3b14745fd498380b2021404d816093030d441a98be892ff34140278d2692f734142588d3e8a93152411f8c048a3b31245c9905b199d0f8e681823f181509f628e827d07c5037e1a980de92eb160412749718b36324a2f9c5f3151d02460488a6092d330bc5e58d59057e25a242dc5a1233e216c2c249699f3e30ba4b0c4b52421257e308861313d1255e1a98a7092a32f5c08c8d2691d30b242dd827d11d1252e3089206928b0d4c4ba493da46e1c6a1edc77307b60fea255c5ff0ee6067427184aa92734c0c92a88a51542466455a43e9806616f42ff87730da20fa22c6c3eb10b90fa62e783e90b19190e4658a810c5e237c3e586430c7618f42498c1691df18ec31e8c1c91d318241f185ba91cf18ec31e8c1691c718ec31e8c1a91b3236445248df8c5e24fc3e5878911bd23864bc84b112f50f8e1f1919e91bf25947a888e48b1b14742c648d9906646641ce48d5a332397c50648d38b32166c661436f86de4562464c5990b36356a367c1fd16b61b3c1a148bd8b32166c50448ab86a22972452c86f127d224e4d1821113bd21ce080810705b61b043064871a3221982146c28d004d21be5ee919912c91e6e4cf879b15b5218e08c838c8df711846f7436d847e1bea058c24b049e027405680b106d909767768efd04ba395a430c0cf2499216e1488248855b0ab41cc824b0689215e85d8ec7074912ae1f384aa90972f7451d482d8062007c086482981ea0b6c4b0480f949a1ef2404c09d015a072a402c5a71a4520060e580ad05691ffe6f68df31b4637846f88deb0a7e3862190cdcf2001000e01c8037000501a619086f500d11fee50b8d2717ae046440747f38162027c85688708f7f2d9497382548f370464599474799ba04645d04705a33636f433046f39596046458c46eb85461b5e0fd82c48cef046451a45f389622a92216d1bd0862184c31082bf085917ae2408a6c8b6f) (q (ReplayFast.packedGroup 6 0xca411388070df611cc5258a8908fa330404382df23fe28f443283d10066093c58b898903f6333c281825d047e15d43d0878b200109766198b6d138e097460949899aaa346c5e58a0b1312084408c8efc951f29e46608a571232240a544c6fb08e6292c4658a1f14ef29ec539c62f0f961e2452ec1fb22de400455c4a5b90763992525c59d14133b0423e46fb8df6491c23e48cda6062a144b2895519aa233497046fb88fa282437d83f1998a2c5c0fd83f090df33044374a09919611843298def0b1e0fc4437893983f629ea437d30314ae2c34921893e87334a141cc859110f62762149c96502ba3992113d16d044e0a4c3fc464391a628243214843971a289c2578b0a901b0a2442141bf9f7e3eac1178dea80d306dc04a80f5065201a4403821d037e11d400e824114da29bc30a880d162e331464d886f0eb61e341f7486f9c6a32a2406c2410c5e1f2c3c48709101a21bc0fd916f2002331a437c955192520361208b091c6a2c1a403c1b70ad11e5e0fd886e87df45bc66541b7836e11f404a82df065206dc31585630b7213741f78481162e12d666884a79996114615185ad0bbe1ecc3da879f0f2e0c1476c8b6c87df232c1f7895311ca2f7452b85ad119d0fbe1b68a3d07a218d43e5879f150229fc4068a7c84bb0464108825c86db4c0c7328a81149629fc1b68450836f025416f9103065211d42dc8563105a201c70781b704eb070c54141b789b612d41f78275094e180c20e81b690870c3400a8aab15ae23ec97988431286250449c45c98b9230e45eb8d05057e184c53945c98b9232145f48bbf1911172692c92f3054e1722523c2a7151a29e42e44a45854e364a4dcc599162903ce0798b5892872e046428c6517d20afc30f8501128645ba0f6c2251f6e07b43f445c58b8614444a485c5137123ee00a891916ae2c14979859511f526e67ac9293049126162d18ec0929b00545c08c8519163b646444939802a493c51787ef85421722144c5a50b8617b4914910509ce479c1448ebc8b0b161400a8c49162e180615087ee8b0b16742e181e90c021fa42c2828f23ce106c78a84e7006602b412447ef94ba291c3f78ac091f72d5c5938adb15e208fc3098aa491bf23bc6378c81160a2e046428c6517d2322c21c861103f62ca244dca4f127d1c465618a71150a28bc15385990b932a3c52e8a470c26478a079cb5716a62bc46d0800c814329e41e7862f0f961dac5288b7d127d025617180a1012a0ca406080f308fa06fe26d84b509fa06fc0e3839b0b92198a2bdcf591eba0dd43fc41bb8b460ce423e40f38142025419482e7018203cc123847d09b60ce42bd88070b5205644e5871103763d122bdc89b09b615ec2bb81b70cc62edc1bb8158913712d426d889b0116180c1bb866081e7028404a82e7018203cc23e43a7999a29e44658a77127e2a044728bdd074e295a3fcc809074903ce29883388143025c05090110112072419486ad0ff1025617380f3012a237c47d847c88db07d423683f091f7087454148df8ac611f40fa821d08da232c544409581e6025423e486f94ba0a8c16240958ad203cc17381f5220602540e18cd10a8321bc2a0898690df332c30e861f175d201e05680af06ee201a0e1c241199a212a04ac2e30652440c17382010b3e194c27b85ab0ba23d64444809511f6195c30a81f50386278c5618541945e2a6c52e8abd148e0a8c15f8211023208cc2a082fc8387232c3f1862f0fa21f2433c86ff10de070c4c2486f8bbe0a6427d83a48387232c54c8a5b145a29140e18aba89ef167c4a48f591eba1b4404e866309ee0e92401c59913c11f8e2cc8a8081e70b9c0fa8475161e03cc923856307e3330450483f113c6331465f8a2f15821f8c3c390008fc71bfc3f18bb91a72307468782bf0c3e1a123f1c76117264adc65443f199824c0c465886f120d03ce587847505ce07d426e80f30c560fc49278ae915850fc698188cb0c5e24e43e588df0f122a84800815d93722a9a079cb0f05c60ca426e847505ce07d40798a090c86282498188ab09023314281894a81e70b8c1948b0f07e2137423a82e716c212b40ae884b1586278c07982a3145d0fc68cd8dbd0fc503ce10082030a7603cc1f8415d82ba433c05680af06ee200a1f8c201040614ec2bc86c1076a0fc494290ad12992efe151800c90972a049818b8d120e212c47283a785460e9a587c2e705c60ca423a8b731eae2efc58781e8977f2efc2b44bd992963312504ca83141229ea5e6c39b21361982321c8d30c852efe17382e306523d5c23a8b73021e2d842888095129212b430683d10b5618545d08a8297671c5c5404ba18c5e1f2c3b58b7d15021c5c1518b8d94ae241c31d863d15c92df62cc8cbd1966418c6534b738fae3d625b0c20104060012236c1e914da1804236493192622c923dcc01507c6496430987b896b7356c5058c81054a25321bfc37f25fd2a763138a9d0f7329c455585f30f722b0a4bdcc3708ee28543bd8d2490730f8c4bd84b11772307441c8c6e95d7312457589e296ab1104060905d24a20d325a4c59913d926ee31d863d1375164e8eb859323c9273e1649159057602bc7eb8802907320e469e43e398162e8462c8d0507c6273a539cc3914e6354c8538d5e962723bc009893c94df20b400e8a6e95af25041868aab25e6302c5d08c5907c6) (ReplayFast.packedGroup 6 0x543058a71012a12e428f92d309a613da04ac015156e18444a083cf249e2a8c0fd8a2e8107018410e80050ad101a60308005009e0b2c304860508ae09f442d807907ca0f7c269819b1da60c342d58069150a096447788c911be27b4561406990ee0186002805b002a33146248b170aea0a840fd82c517f5016e027800508ae15a2002c04f059a181400280890ac6016c16c82030af217fc1ba837700c2440c45488e91116027c04183da80c30254027856300b60b740308069074e333406081f080d301a404ac56319a2016c0fa854080d3013c23a830b00c2158c0e1406180b6013c16c82dd000a181404485ff17fe03ac16685790ac618242cf858b07d2252432983d107d616ac25680611506232c5d04061838e1ab44bb405b80b611f402780050596022430485330b4e163c2dc824f0ac6182c30282bd051a47fc16d8087069a17fc1da835507a2018458b8481094e1fea030ca81146a29fc3868ca3204204644ef405b809e16e42b1830b08ea182429985a704e90016027800500c207d416e8203220601a400a80950ac6016a04ac0c1080501a693c88e880c3169c6d94005800a158c030405b8b9203ca002c06900b6013c166860908ae49e42cf858b0af20f441f580050e22232c0504005809e115c304859f00d20b34165858b24f215e41f5805b04060b7416c83cf000a073409484ad0d5a261c4dd88031cc901a602785b90c124a1c030c015162e12542ba405b809e0b34185805b05ba018400a89010af201a42b187b880d312f4947406180b6013c0fa830b0c12115c2cf858b1c3e194c256828f095a01845c688cb04b90186465825d1371016e2dc8226809f025407a8069036e018417081f5009a013c0ce92471b2e11cc2568b730ac60c341238869040a112c0f390a30fd21854981805b1156250455b8ac10a06481a02dc05b0c5e1f2c384859b119906760278069012a0b8402681f5036e03d40ce8a79037644fc10281e70fd233040f688ab15560c343ed87c10eba1e3459c8e5f199507b64658cc114f2016a0ddc909037613220cec06900c20b8404a804d009e158c43481b70af608140f387e910ca11b2027c069033a013c468405b80b62362027c04f033a0254034806105c206dc07a88a916e607b41268a851156137420cd259260624f44bf8cff08a2340a126c8cb0c1e4c0c542862f0f961f443e687090f32106449f880f12a623945ee81df1c6a093220cd26903be454a0f6c8a905c20134288848d03da0392027c569033a06dc53c806100d20254170804d01ea106445584b5085a13745558a8d0a2634940278d028a272aac546897f08a21e4c67f44dd96b21e4c59344b5951a22ac26486530b3e2c5c24a8b131a05125654684b4883306740db8a79012a01a403082e1009a03d4465841908fe10b4666862f0fa21e6424a8953149a23945ee854d049b14241264495927e016e31e863900b6301a216c2e104020224288859f0ebe194c2c581ed092a25d43688662883306740db84c90ca6163c2cf81f0833b06741cbc62b0ad106760ce8a8286db1fcc35783a110020e8a0cec06100d206dc3f9809505c201340fa808906da21a410281e70c86110425b8a3d1d8211244328577033a0e841d186631012161a0cec659033a12921b6c061036e01a4170857b012a0414026808904021b0429d860d03da13740f885311d8107c61b6864d109507b62cf89490cae0e8443083a280c306dc034809501ea10641cb8061085a07b428985c503e217b22e2c39700c2025407a8069036e106421681ed15d5144e1868c81160a2fa462c863d128507b61e7801503e229e40f688cb0c5e1f2c384895b0b36124c0fa851283db005453c81ed0b86232c1e785c512061ae46cd8d8b1b2a14fc02d8c048b8b25c431787cb0e1238d42cd8ca0885b15a4030c397083206dc034809501ea01842e285ed002a2aac63c8b81190a31945f48c59085a32222f6c01509ef180447d406181ea13dc2f6806124b223ec3008c851916114464445ed81ea13dc97983cf151a17b463c8c6517d231643099061237917b607a84f7145e291c56144f7802a018446583cf14f213dc2f6893f0c7a016c5ed45ed856617b449f82a11b2517b6317893f0f9618f42fc870908aa2b8227bc8cb13721664623862f0faa1ca455a918c872f10640db809509ee0e5c9238aea8b0b073480c879b1dc50e5e04a81b7083213dc4c2801503e2170c2ce85ed05320e5c52f4513927e18f46bf8add03f62f8a1cbc8cb079e18bc3e587d50f121ca41cb901917ce45bc55444f78ad2417408284f7002a2a0c28f85790a2513de82e858d040216e220cc1b7083213dc2f7880d0b0917be2b184188aeb005456044f7883206dc9238584891b169c93c827d14d615e497c4419883206dc23e4419836e123427b8821083113de2f78a82891b18ac04a84611bba089a0dbc1b700d211d446841b780d20254170804d08ea20ac08681b701ce3d120dbc095036e01a4170820108ea440c416848d0ac609d2246c5110b3e13dc2c5889711110a3e58b8a8d0fde312212ec3cf04ba25242d587e3127e233c471425d8c5e1f2c3b586f107a208e45ea828f0db2198c2658cb3091a329a0dbd103036e089e00a8a82836f167c19c859f0a2201a404a82e1009a162c70f882d10fa22245458bd5152501a604a81b700d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c8d0893e83ff158c5fc80a3a60646842ec8ccd01462b7c5fa8b5d03762fda0f6c0b9000a0064459856303da07fc11091a10c7a0692110c5991722332415f861b0442084487087cb0f921bfc17e8f730e12186c8d0860f196623f406e843303be114c2bf80450a1908862cc8c9883ff07b42b181ff17ea158c1c38beb0442306c60880eb1849088687087d10cf216e45b989490b564b120ffc59917f107b656f863d0ac626e48d081a481730014813859f0b4611d405c8a6504b611c40f681bb03fe325a0f6c853160d02e600290270b3e4c0c2c780b9034b0d4473240f386a224fa05cd0270b1e167c2d180b917ea2d745fb81bb17f102e69818adf01470d4448340818c263c7a00cc081003206941128005002a020436480b914620ca445d930318922fec58b834f061a1eec3d187011726436466540198102157405c8225002a07b4079802b00ee006403990111266208c45680a3040a218a0f6c225000a0054194808111761b2405c8c49155e2c5c0198869049e0fbc0fd87871f6a2fec37f823f12f503ce1128005002a0ca404088bb0d9202e446b824701e603d425440f38982088402580588173158c040c005178e11f40028225002a03cc126828f178e189c194902713a6385c04081ed1915020600a883907c6164c9818981061a0ca449e871501ea069c69d808101710a3e0028bc7220611f2126c225002a093457541ed97d207b4582424d844a093400285a9204d09360028bc708fa00141128015178e4b9498183e3049a03d44c0825d8f7624f2079c569000a089400a9303065222ec41c83e324b226d44c0861304ba440c3d188050f2a07d4079894d0e2a06c46a98d4d1aa23b645e1425d8652001445d847d000a0ca445d8225002a2c5c12680f5002a260441c8418849b0ca40028d3b04060882112c005178e08946f784c108f908961128005178e11f400290270b3e15a2122c3750ba907ae4508de8838f2c6c62e8b348143140c4604005800a15740e380a108f9071e00281eb048a02240e3824d04ba28bc2408ac30f2e2ada12ec00503d602240e3824d22062a0a0e3c4db0ec6071c242424d800a09140508627049a0a3c32f835504ba113c47f83c725de238415f902125ba2b1408c898c84bb091412e896514ae2f7496d86190c3628e212ec24504b90a3e122824d24aa02842d5828f04ba259452b8bdd259a254a147c44f11fe290c30d88ce84bb495451d424d8ab20012122c1eb01420014017847c83e3173428b825c805f189c2e6865f0132145c04483d90d52136c017803310ae47d20f5c0050aba028400281eb03e2093447d860114e100be28b8627118a066c1229077005e112a0f8c62703e2005213ac3cf14a239920f5c0a103d60012103caab1e3e29c20f5c225002a49641f1861315390286002855d03d6028455588ab000a496423a8207070e02242ac8275156e493c51785eb051b140c13ec1fb1295081e23a80a103d62a520f6cc89054621020f5c0050aba001423a80a1002a02242ac862703da09d40f585ab0cbe0d54103827d0c3228e213ec27d05260a32103c61b002a07ac2d5827d24aa022431787cb0f921e2437f828d057e0be4103855309fe182428d85190a4e0d348b5428d84fa49549739303051907ae13e828f055e0a4c30c927712422e8c5d592cd095e08fc0f542938c5e0a4c3e542af96d61efc5b4428f8c3609f431787cb051e186c149c82525b62a82147d2e70c364c0c92a828d83f6229213ed25510760a4a13acec1018228f42d4810b07c216ec5aa41ed800a02843138a5703da16ac32f83551436286430d82bf0c5e1f2c3858335047e28aa0f6ca19000a11d405080150112156492a8a57123228a430d8de90c5e287c3e5879f143607b428f84d316a907b65508503047e15c2050c00508ea189c28b85cd123e07b4126865d0cbe0ddc05084e704bb106c35f91f4814302842244259a0e22b4a126c005044b189c0f8c5cd0a2e25842a941ed8b3e0dca0f3c5030a122d1a0e1c2bf042214241e1857f0b5a1c044a882fc837741c49128ed8836f10cc214419d844a45a48dd415f8c1e18bc5848b110f9610c496440eb899a03ea04ac9f1009e33fc66e8b270e8e133c108867d05f9020e3b392b680d325bc95b8a2280c3305c60792b7137d016e31787c90dfe0be41088ab0809f013c5d7861d17a1013e30f86211a4100160278061011201a4002802708fa181492384d3172a0db428f809d01360252013cf5708f90016034847d009e0b2c02d80eb049e001404180610112182c3028ddf059a1b6c25b8ec10252009c2d482db010e219425582af19221e6c1c6405b810601a402d800507e1020e034804f0c1618146ef800500c2020c075815f14f233044658a8f14e6259452d415f81120b34302860b0db612dc760802702be16a416d886507ce1dcc1578c91143d03ae034806101120014027847d01430b2c30286db096e163401340958fe6222a041c083000a232c0348a7710dd020e034804f08ae001446988431272190a034c00500d208742b440699506013c185800500d2232c23a830d057a287c31787cb0f921e2452e930319262a7c21986730bce2aca034c8cb009e11d4185800508ae234c12080690106226c47281fb2441020e469896511ce24fa034c24111a6295c44d4061809e001403080690106) (ReplayFast.packedGroup 6 0x78c075ca1d0f4d02e631787d10faa1b7c394838f04660eb4108833e81470b241a592fb0f4d02563b2915a80cb019400282c9065242a490e803b009a158c89f4065800a0ca485482c9243a00ec0f1804d227e2894288806510fa043c3064065800a0ca485482c9243a00ec0f18a25009a44fc2cf809500ca001419490a90592487401d81e3009a44fc512859f1ea5025600282c90652487401d90a9009a44fc30a81e3144a167c15991ff01ea067470f8653105a20ac25683470cae24d41f68813012a2c5c0518a1717ae121c6ae40a39fde130a04ac2b3012a18d43f187cb0e1202e4051896a81730eb44a28487067d028e49f8a4514bd025651081b70b65023e8518d9e81070c1c95340618976054404740198ba2173c0594013916611f2002c01908fa00140098109018100be2cf8ed08033004c00284db231600140098329029a1474171401380c20064002802f0d92131c6c791ad0112028c05c80ff061a004c313853524b223bc07580f3012a03ec281808315b60afc1a8823f1f3e37d41c940fb8026496450a8b571a7a259c4b18d511abe10cc1a881fb05461b547ea871b1296371483e87b307720edc07b8507084208ec2ef866b0f5103ce0098c39138e2bc46138c0b183a30dc0fd904b054609543c787910b561d743c186e110fe077c11b84cb026a13c2075d259185e2d344b48d5b06a20a8c1aa87c10bd2197a05cc245038a462c1ec84e101d5028e00280a3005d025692c8b271a06020e1a8828c809f1884041402f805e001400c847d0212131445981eb00b2013c04d81610381013e0898084805f01845c980050032462c27084df099601844338475219a13040e288ef014203cc15f802f1212154405c83550aba013c04a83ef0f0e1e3c3b486ff0eba1c9c112402f800a018400c81c5098211d48c584cb01e6028481388ef005e16a43b28559219a013c64d80fb02be05d4284857f0f2a3b6466841759a420dac508415f942a0dac69240fb809e34e40e18d3c805f00140308019038a130423a918b099603cc15f80a1219a409c477859f005e0c3405c809513c607ec8668cd101f60dac65440fb9a1e135469c40f393a2271a05cca0b1a6e33ec1b58d1a81432c9c4cf8b3d06d62cca030c019000a028426391ad2606363c364925500c202e407980fb01fe2bfc31a8e650f961e241a8904b16d103fe00280191b1e1b2407f856881f72b645688acf14ea12bc62940f3898e071423a8477231618d483f84cb0f961c243b581fb15961c9c56740b980c2006400280a1098e46b49818d8f0d92495407d80b901fe057c0ba819f0c360d0c079417582be186c92a8175033f495494a41758686301c61189c3183230d431786330546233c0fd87d10b561b7c43f8237099604d4424415f8c364954307862f0f96057c0ba85030afe1e7c9818351104a071c24186ce82eb0d0c412415f95c22bb4572884d071104be364856881f7006400280a1011207148c584df09c203ec05cc0050142028e3648d8f0ad1018600280a1098e46b49818d8f0d9249540308b6506a2028c9248e64814711d44488e6480c3006400280a1098e46b46c786c90112028c05c80ff03fa18d43e4876124aa01841a88a3a81ff189c8468d8f098e042445d81eb08c601641fb846f02ea0e6c5e685d30cbd02e630d930324aa03fc31a87cb0f921e7c37f8761049e01840d284af017234d2051c4c7038a11d48c586350996137c27087cb0e121dac3cf80a301f70914075c53906b602ca051c0a30e4e34d460b80b99a620c1469940a399ea33dc58f81bb19f10286075855d0172001400c80a301d6067c8d0860f02be4c0c31a87cb0f9204bc0508b8f17060ecc5c240a18c6a1f243b087cb260646841c3861b014207b407d8ca50712327207dc60f08ce03ec2668cb083db275464692b7191d028630d93032342183c5f880a1193e119c65d40a199a6337c0508cee825f18d43e4876117162774097419f9c6616a40afc6270b9a026432f81f1229904be30d89db1a22307c694862f023210e43e4901f0ec2206207fc259167e265c3e48761049903ae00c80a303da057c0cf80b9070e03ac465862f0fa61e0c3e487610dfe1f2c8d08387052603fc4128bef136e4adc5f640ff8e12183c03082bf055e2554905828f0afe27d468b850904221a9468c82fd06aa04bc07f42af93d2338495b8cd48527093c5f8863d057e0a4a127c061057e093a075cb8917062e140758b8685270a4c65c8a4119550a4e4f38cd323b619fa147c0fb099a34c434289f8849f34446a0868513fd01860308c1e82bf02e40cf80a3149e2b7c56482bf1592232c31787c90ec22c344c7824d02be25b2126cb37256e2cb20cfc0a30032001408484c51c6615a40cf81eb00b20584110d2a70227012c08941eb848e204205cc0a3003200148138475017200bc2ae85a88173001400c80a308ea02e40f588671196130481381c503da067c6f7918b0996137c2a883550c5e1f2c3e487090ed61bfc0ff82210e4e2e1c112c2bf0d4a0bec4fd81191a110886385878906a2088423b904b1731088615f86a505f6152419a41ff960e1c9c58541ed814615a20f5c8cb09822fe46f78bf70c5e1f2c3c48adf20962fca05cc0a30bb215a2051c55903da02e400288b32342028c2b18ccd03fe08845e7835103d5088630b8351199a)) (q (ReplayFast.packedGroup 6 0x4e40c0808d084a2214338408d842204646514087884a1d343a587310d1e0ef48e683a91cf101a6034808d010e3eac77a82f31f91023611a813905e6389a043c157045a3de2034c79f0e1211dc12d845914250196032805d8c6a1f2c02dc7090ed607fa013c00500460dc400182c90296457c37a8771204e167c129856880070014011800306e20b243188027248e087423981af0fae24ec451894e804f0b2402d805d129e009c23e405d80b60b2431881e308fa440c43b814301d5016e1b8830f072d000e0028023059242bc318805b03c6000c02682df227e20ac94180b10b3e3b04155400380ba001416480230c62016c1b892ad01e606bc16a809b03c642bc09f847d00d2167c760800301fd01a6102808d0f4d000e002802306e20b24318805b00ba4ab407981af0c6a1f243b087d10dbe0c3c465847d05aa026c942856b0532485c0fa90af1d16148c2cf8ec109ce27641b185ab010e01a411982371126000c09a84a302663a7420389231d3103ce011800502860b24318805b00ba4ab41b8811301e613d48f34113804600140a182c90c62016c02e92ad053242bc16a928501361e9c0ad86a30a2200c430683ed0c2a24d42d58a830fc62eca02ec00500460dc41d280050046016c02e90ad23e60b2485786310dea11f408984e7092e02345b0913e82270014011805b00ba11f41b882c90c62078c404824b035e069c857813f24da198c1b186150b560cf404380ff888e278a043c6350f921f4c3b0878300d2021c0898cbd12ba329a043c113196501a65858a2700d2286202ec371059213ec27c865303ba07da02dc00500460dc416486312152253c013805b035e01743d882ad0ff2092a02ec0050046016c1b8894f0dea021c1bf84b700ba15f426b891c80bb00144a7802300b6158c043877708fe11341b882c9004e06bc2ec80f5061e42bc74586311f6e0e940d390ad10121dd412580b5233a07bc19e86150caa017458b8cc503f6333c800878f0d6e2ab44f140b983f62ada02ecfcf198218bc3e587d30f121adc50f805d12723bc47de8fc11f8a3f0c7d28283031a14fc3b6405d817206fc02e88d514f5017609e805d045e3ebc4928fb0810f0dc416490af05760aac7eb83a50cc6118426b405b800a0b24011894f004e11f400282c90046253c0138371061e18c402d80870b523b043eb89ce810f016c002894f089a0b240118027010e42bc07a90a906e20c3c74586311f6e08e429180ff05324a141cf82850732164440f82b508fe185405a919d025a12044f18b17029a1acc7f781370272054c0fc822d02ae3c244928f06829b1e7c0a68abc825b333431a87cb0fa21f4c3cf86df0d6e287c09687ff04660544449815380ba04cc77c8efb124a3bd20a8cf6d1ee239ac8f48f6e825b3f3c096815102a605cc02383a9077e1ccc3458063112608d20b9c173112637ea0b9cf17045a452c73d8fff200a401c0c18e8882a7054c0af8047124a2f4c4f0415f9c5608b4801415182a205cc02383a9077e1cb439887350e561a440af82350dd201f442a8e8e82e7055c6fd8e2d0a7e29f20a8c15102a6011c4928bd31501057e099822d10aa3c1a0abc133045a3c0a0a9d009045a38ba0a8cf31026638aa096c12d027a01741168f791efa24947bf40ff800a0b2401190af129e148c02d844d004e03d41b8830f0c623edc11c83a5034e42b440482ab0eea175c23f919d01fe2a0a0a6c0c919a103fe31a87cb0fa61e7c35b8a1f025a04dc09e805d1f0203fc7e681bf07520efc39687350cee0f2207fc0b901fd04b65408a7f0192277a07fc13d045a01747f38feb124a3fb205cc22b046237fc6fd92c11c01016e002802306e20c3c2dc8568804f0dc4857814305760aac056809b1fae0e9433182b50b8611d449d4023800a0b2437a8023004e2be40a984bb0dda0d2c0f283070ebe1c7c87b856f0b0622fc0eb4027804e001416480b900b6009c0028023118e1b6c31380fba48e15a202dc0050592009c02d80b881b3255c95f849319121c848c6405b800a008c1bf802701f6091c096886900b60054164808d0db60ca489f83450cb23b0419e85a90a5248a440987cf0b0a278c6248a331f09016e01190b700b502e619488d080b7016c2ce80d880b70014011802701f607d416483391d8203646f781af06aa157409d829900b6251c58b80b909320d2a05cc355047200ec538405b82760a6453c88cb176203fc31780b90fa21b7c119814d1fa6240c5bc85fb00b505362cd8b6f042231ea07fcbb10c5e1f54394813b05320e3c57940d9804e001407d81731c9e15a2013c023000a0b2437a80fb004e42c40ab857901b2089c013c00501f6080c10080230dea085c2cf8a088047008c20880268047001401384c1029a0b2457c86f510d203fc08481070046427489f81e521460d140b1865909f9053601380ff021211f400282c9004e2be4298902681432c9c5ac8081160901960508ada80770d4c13285e32319009e0138005059203fc01d806501d6078c4634065800a0ca492d4027800a03fc03282c90076231c0f18a252206009a089c599119d043e287853281ff142c00240a3903a4002032c065000a0b24051803b0ab206a407dc8c70009028e0328005129e00142ac80a303c644fc07d80eb859203ac92540fb8c4e17340ec40f3859224246f780a32162) (q (ReplayFast.packedGroup 6 0x1b043af4017a4f200d2002c0030c520b1c002884506f6498c0199260800b00140018629058e005c00c804d05be0084086887d0b6e039c18d85470485008616f804d0b9618a4163810506d23e640f085550409006600c847d002e15740018eaf002e00640028629058e0874105802103d229ba010c563002d006600b92470006005c1638019091244540018017003212241c18555058e0014314802d10ba4c0c08581051d5e008c369809703920f3c66089010042399200cc0030c52001400b82c7005a11d442e8eaf010e000c1638629005a217408581051d5e242422f860d0d820f3c00c402d82160414749859d03a6110a00bc005000618a400b802d008e0134086887d01ce143c75a4047802e11f4040802d0006011c2a583f8808f00140018047058e18a400b802d0116023492a80811d5e20b484e854f24ba0d54032408d8b4e043a045c82d0a2e1a648f74081802e11f40168003058e00143fa843d0c520c7c1aa804720f2169c2c784bf002e393c757806509b613f400187f5008e12fc31480171d5e0b1c002802d1c9e41e42c785a7087a0c7c1aa806509b6022c1e883f90b560f3c0d3808115822adc1be87a50e520e445384081879e18d445a87cb0f3e29a4531837d0c3203cc55f4065861a02442f98064808f005c23e8003058e18a401680470d7a019c0028017105a10ec84e854f222a4972033c51701321832023c0031d5e00b40028017058e393c23e83cf105a10ec84e8e8d011900b600b8005000618a4163802d009a0b7c08685b701ce090a016c003005a001400b804708fa18a416386ab20f2169c5374047805a005c2d0907908f900b600280031d5e005c0168067199a0f3c41680f508fa26840234067800618a4002802d01ca14442b4402d8ad2001400b882d005a33340018eaf079e03d423e843b008d01961038ac2808f4c0c1208b9d127a326a016d2790af216e200bc003000a042c0828629058e117430680170a2e4944746885900e601e41fd80b8802f005c2b44029805600b429040178006075423a82c70c52001422e860d02160414360905d106e019a002c003000a498400b4027805200b422540238b8e47d200cc8f700c9005e00280470c0e0064011847d0882157404083650ab2009c0fa80031dd618a416380fb06aa0e0c00b925505660734068924f145e03645ad40fb888a245c2a580688103011c00280190132020405c40998132126c7054081808e008c23e845b0882009c0018eeb16c2019e47b81ad04ea2402011c01900061fd401381f5008e181c0028eeb004621a41238e39010211d4225806707f224bc26d87630b56171c1aa808b034e0f4407d8ac106422ada07dd255079e22d45318a690c3241fc64380f3919e2c02040c0270046091c4348019008e000c23a844b0876136c04c40238ab20066023801908fa116c220802700063bac040802301f6021a068d25504ea057483f8aa0810f0f3c043402380063bac0238027003211f4220845b004602061e78b6111ea20dc47b81ad1cca214200cc027008e181c002800308ea006443482470ad2112c3f4821d08750066013847500063bac1e786290fea14c42b182b322060ce43299217048213d427d80d10cc219741aa8019260633347328ac3193602046244019a4f20062075c607058e280c08d822281732a0c50f8a7f20de29ea046c43b0119021e04380b1998a332c6678b1718920bbc5fd4087a606330445b8939143d01969818a371cca2402023c0870006019423e87f5008e0b1c314860d0162145c92883d905ce091c102815900963d148fe83fa8163000c31482c705ce21dc434808e810f019423e804700060b1c314860d1dd60c4c0438517079e15740464087800618a401390a300ca11f4163860d0626011c77580030c520f3c434852114da021a046c62919824c0c120830d0fce2adc5608a2f214a412a043c8d30fce2a4405c8b1680d318a4438831e80cb000c23184ad22260304314802703ea011c163860d09fe3bac0328517260633041e7827517b10196001862910d20b1c011808e808f000c16386290c1a3bac2968d3a800b000c31482c7000a21141bd9263006724dc18f90730a2e0adc33240058d7a000c31482c7000a181c01381e31eb21b4405687ea804f000c7758d3a8047000c314856908ea0a240f440058c5218340f78a9680070014164802300060dc496f8631004e1b241e088bf2316457c26f929124f600cc1f983fa804f0014164802300060dc496f814b004e1de4301847d0212458a013c0050592008c001837125be052c31886f508ea457c3b89291066603d40138cb3008e1c240ef8c98808f398c668402780060014011918b06e2457c1648631004e49ec0a586f50ee2409c2d4847525be49ac31386550c2a0714260828502064a4419980f5056a02d485784cb1d1604fc7db823900ca011c86687bb193611543ad87550f3a1da42478d3d019234e2023cfcf23164b1c494833305be457c14c84cb204e163c0e284e90c6a1c5c5e987cb0fa21f4c20686f10dbe1adc034808d008e1ffc6b68266808f011c4498086811b02344498faa811b05cc0af8e6d1ef237647cd853f06f101a63b587091f9e0ccc07a915f0532071426084e900d202c4119808d170e1c9c5c1408d842229940468caf110e328a058c40d008e021c1168281027a) (ReplayFast.packedGroup 6 0x169c52c81510296040c0a9855f029a412c3c3871d1db205520afc03302590576083928b117e02ba0adcd43096633da0accb4309662c8a0abcd49096633f20aacc05096630820a9cae709662b820a8c10702d2301c2598c22829f34042598d4e829b2d7c2598b6280ab12b404986532342041c2d085a50b4e01541a18a5303fa1bac087414b94c2300a057cc0b0966309a043c0af09ca0262034c08706460b1c168806905a5050e5b884b316ed04ee56584b315a104e6083835506ae1d64096412fa4ca3102096cbf109662faa08dcf8b13cd039607281d0822733e42598d44821f21345a7410794f212b408391411065041e44f8a79000607ec0838927054619243268da90b420e741629001202e410401989048217127c1fd41078cea29e200ec62506460072082c5991e3e275c83e4103864618942af84790039040605f910681ff127c78a40fd8b324b1207dc05700e2103c39c40f38b2e28fa078c4db231503be07582ed07a503b604e809b070903ae20387de81cf447c39a8469082a4bf487e40e5832e06648ec403b854200ea06fc40521ae0cb490c40d98d1202b405c40d195a2046459540b9819e0ae2058c7ad1e7e435a053cac702322bda033c60300cd02867fa84151ff501ce31282c721be01cc100814681331c4c90c40958b32403c962401980320e8a034c21f00d1024e0498b1d09622cd2049c4af11e5024631d863d12322b9485b8ade811f31dc2598c56811b2bd42598afa803b0b1c00b801d05ca022e123808786d243947cc8319015a049a00bc2c7028e437c0838016810308e427f8092803b0074039c07322e620d41b4407386320c5c077843c8033006462d927480d31894033c6070c16280a032c2bd00bb1844714405998ce016202dcc55096631d202ccc4d095e313a025c4e307b9011e2cd827c806b18a471e4029834200a2011c22f004500ce0aa800280630144053402d8c221352015c0c7212500a6181919a804f061c6f3402388123a82010c17d09cd00660ca8314802718b40014005933626644ce83051315000e00180050026008400c837b04a605a200cc0210006001401184c70032075493e4019800600141638629003200a40134019804200147a380030562001401184c7004218a41638d3b0fda0064123805900b6012c1c191d3063d008e0108003000a18a4163802308fa00a624888b30db5008e00182c7000a008c013c02108f9008e08484c5092222cc12380308043004c00187f100420dec92e85cd059d008600c801307b2000c3f887f5000a00840118247004e31c40b0402789820c1c8638205005602ca011c003000a409c00982c705c20b9c08081070046209c36980328047000c00287f5058e0b9c08084910c52409c009801900420f643f887fd218e02cc039802720b218342a282968043409c2608629004200d44348247005a16a444a84db08961ff41838eb48043409c26082c705c212441738107004216a424488950602008c28d83110a3201cc27c863e80431fc431485170b9a008430683f90552092200cc5590027000c00282c700260dec9319261029e3f2c03440178202011a009c017002604bc00240178026363c00240138052000c0028629058e01742e58f990026040416f8368802700a4009824700060014014801700ba019c032801300060014014801700ba019c314801880cf172c7cc8629058e13044848869048e023c03382df0d39019e2608697010600c424e85e480cb131423e405d802615a202dc1612501006602d8030802700140098029040200140018629058e4ae426090270fea14bc306865100320b7c21e80ea803300c434b8018802f000c4228029000a000c31480170d9237bc2ce85c30976197409d8f5d02d9005e00280030052005c2b4405b8db611f2018c08300b2012c4c14017806a18a416392b90402167c288927903aa005c3af80fd0c1a00c408080ed063e03c40cd83832502131c44440358c520b1c81388770b3e091c01a810705be011e8e98368806b1304314869701061ff426d83f90ba21b92016c2470982042436d80590ffa0882014c003108a00a40018005058e124423e4029800a000c16384910c52130401680351bde011c4138029004e1832023c02d000a000c16382e70c52124401a86c9098237bc2e586e7204e163c3fa81011d5e17940de84cb09b605840bb807b00b6017402380b080bb2994280891480b702c402e80471876279448a4047a606037a01ac02d0ad100ce31483f9125e1d7c35d81f2805b000c3148005204e167c4e98eaf0b46363c2c787f5058e0b9c083810105c21244093829506aa0e041809289111a058498180350d8200b404f8831034e00cc4c087bb012a3122019c6350f961c2402380330c9a20a449640478faa1ca43e5870901ea24c40ef8b0a806b009c295860c805b000c3148005204e168c2cf82c70fea0b9c0808127052a0e042eb865d0996041c4e982e106024a24446930306aa363c26080f509223abc43981bd085e00b401a864d130224b4371886c806b0014813859f00060b1c17381070c52168c3fa8101024e0a541c089d305c20c04944888d26060d546c7858f01ea1244757803304ba326a019c6350faa1ca44e68c3b22ca11c2016c00500060b1c2488eaf00b61f2c31a87bb0141008628b836500cd005e2cf80168033)))) (q (q (ReplayFast.packedGroup 6 0x48e6868d0d261cac3a884270bb20ad443d826f050a0a2c3c2800b1fb63ff40c681891ff615b47808f4f1fee03a40908e8a805f3fc403a807700f20d247a78fdb07f60cc4457402b9cee3f9401787311fca39dc015802f8e8a1d3413191cf04ae3e9c7fe8fdb03c61f14148824b1fee15ac9a1402b9fca37e4028804300d644cc8a58817192208c40158eb9009a00bc7fa8eb900123ddc1d48409079602ac35083bd0c3a1134280810d176a1b1c0b18f010f2a3d3c0c38a670a8500be75c805101a603840718f011e9e061c5338ff5075210241e580ab0d420ef430e850d0a861b1c3ca402b80123ddc07a81311e02005e0ca90df025500568e38f00801f10342058ffd0d4e3fea004cdf90012069c00781351d7219bc7fa80a1002e005401585b7089a3fcc0d08ff11e9e292401e806d00a23f94062872d015500ae0d080ad01423fec0c280e1017e0144084802b025211f4312831680573fc47a7806d034e13a4260892902ee45c47f2838b039d00560d38014802f069c49b866e8013069c09a8eb90cde0b1c8ff40078026267a000c0091cee3fd4000809f013a025c6fc80071eee161c00b8ff303ea025c04f809d1eee161c7f28ff9081200dc05a83a9005e1a4434991330e621d44350821b077a473c213861d0a8638c47a840179fca098c7d340079cee37e401b80070d22005a004c0010196003c7f980cb1eee03347f28df91ff23fd42048057016a027c04e803d063a018c29a86810d16452c3958751001217642ed8ffd0cb6175c7f8856b030609ec9a18fdb0b023fda004cff901963ddc0668fe50812015c05a8f1d08563fdc27481411e9e01b40bf80c500123fc432d8ffc801f3ddc02a8df8800300047fa8ffb001e3fdc04d809d013e3fe42758f770a7a39dc0678fe50816098c12b8fa71fb61f144518ffd0ad609dc2ed91cf1ce61d3a007cff909d63ddc0678fe50136027404f853d1cee37e420583af1ff202d404e826304ae3e9c7ed88a30ad60f543a2872b22961d2440b82a3084d00067fc8ffb0816000473b800f1eee033c6fc8fe5006e016414d892a801f37e47fc840b016a1494003c1a70136452c02940019fea015c7fd8ff9019a032c7f28f7700023fdc03880071ffa09dc2ed802a800f3fdc1d780cb1eee03347f28df900ae3fe47fd85ab1fe6102c01e80eb12561d343a5800f04621cc43a18271077a028c9a1400180021a2c3a8800680033fe420580b500021092003cff90816001a000c0cb1eee37e402b8ff9081602d43a48001019a3f941388fdb04ee3ff46fc8ff90f8a3fcc648812280030004697805b0cdd001e05a8424800301443a687492296001c000806280b724dc7a740599bf200dc0288fe500d63fe420580b5013a109449582570e9232447ed8d2f00163d647a783411fe1015633781351e963ae2029c0b7002b19bc09a8014805f00dc00bc0b500f9005621e8eb8801b003400a8055005e041c02c8053011d003602d8017047e005400683fd054221d401785a500b6003400b823f07fa0a840838ed10125005e00a8017005e041c1a18053029d016e00a8107002e05a4017810f14b2014e2d28ed0802b041c00b8169001a0bac02a8015005e1924326805314aa054405782a502a6363c40a814a80a7015400b802f020e014c02d8d8f011a1bac4884053801a005c15f802f020e192432682a506ae0ff41c7823f047a08ec39087230e4a1e24378870b0dba1c0c33c8d8f066e05640ad81fb0e0e097c11b90870a4e230c02180c3081a17c4282805305f5005e01783c1020d00360178107002e2bfc45f814d011203944fe82a5027601ec45881fb0dae003446e82f700d101ee0838d8f005d0036044801701ca27f41528107005e2bfc45f814d0c9a1404006822911ba01ec20040e5820e1b240174089802e01540a14069802e2e6c2598bbc80c3189416383231af2405202dc05500b5005e01781071b1e18a408380030646005a017c00300aa04bc42782a12342041c326806103ea07ec41e866911b604e41c787210e1600bc044406180aa04bc42782a12342041c324806102d20e543ee812d047e226437791450112236c312803b06aa0c8c163867a80c30154097884f0542468408384ad0c921934030927d00d2236c09c838f00761c8411c86f10e1609b403d8959025a246c19b8515027e17040bc81770566046c07680e482373ef416f902880d3189419182c7028e437c026806881130154097810702d20e5482d812c80ab004c001815501121594193855f0a2a041c02a8061105e049c42786410c8a20f4081850122de236c0ce8787057e187c108867302ae046c2188c9e8237055c08d84ed19a5055e2598f8b09da3232044c4ad0ca6169c193810302aa12b408386530b4e1b241e0855f0112053c0ad88dd02ae0564089c2a303f60b5a064c58922dd0226083855f033a12b432985a70d920f04044811310ea08fc195862313a63f6c36b822f1c11022611f855f0656022425680550ca6169c32086490c8a19340af813b10f2079c15f85ad0192187c17f904f0f3a1bf41aa813f085e3b3c1d084a50d4e435a0afc4ad0ca6169c453855f0656022437588b1057e08fc25681070ca6169c1e0832b0c9a188c2ff89d306aa057419a84b30e1e33d43ce80c882bb27fc1ff8d1082ab041c256815d0ca6057c45f83c10d92) (ReplayFast.packedGroup 6 0x22014c0130ace309a012c32f0aae307c001847917c230941538597001a410401281fb0a4d00962cb86110bee140c848881b184500866128b630226308200fc2110001006e374853f11f21cf200ac64b1c49003e0068015189e005c67885990036003c0198c010c7a0d4400f8cf3127e185c8bb8cec803f003c00a8c4f064a189475782c70abe15940454009833a0022007c015189e003c1a88020801f005c6788599002a313c006800f003e1ef431e80218066300200fc60f0c2233cc2b28cea801f00546278b970f9a41c4679855f064e476c0ce800e8037005c6788599001a33bc31c801b003e33cc0108de9172d008600a8c4f121e0ac200fc015189e243c1588b970c4600546278cef002e33c4487832700662c742ff8c0113a61bac2b28029047e057200dc3510035005e2b38002802b000c00b8cf1163a0a8400a8b970ac2156c6758ced23b607ec2c4923c802f005c58e85fb002a2e5c1a9801f21ae0d5466991650e461c0c84b89e6803f18e467785ab0b9a05ec6764017854a16642ec801506a60e1c0068b1d0566005c84890ff0129005e5cb861119d6155c8ed80b11b09005600f8c01002a18ec66f883f150d005600f8c0100060054678800d0646005a00ac01f1802005401a8cee803f00541a9890b121a003431e801f19e21664152802119e6183c49f80a9108e2d246e2861721ba0d642068ee72245008600f8cf1054a166431e8353070e003419182b31b223c7c3d183550f66497c48b401f8c7a000c58e8353001a15842ad8ceb19da140402340158006005400f8b1d0ac2156c67582ef19d9005600f890b001a33c4010801519e50086152823f0b2a18e41a9860f0f6e1f0c327907d127e02a42d785b1228a1bdc2fa90dd04d20cec02087e4803f15ac00dc025150d005e1528353070e42a415981f51b22041200accf1054a08fc195856b070e0acc030400f864e0002005ced10b4a1684078800b117e182c301800303aa157c6d38327010e17fc171800f2186272c357400f91d612841fd400b8b421694263804b001601fc86180030abe042c04c400b8006131c02592d30c46202a000c00f1eee000400580168003002c75c8df91e0203540008ff71fea103c0078f7700123fcc0248ffb09f23fe40078f77033200047fb840f0012487c06186810d160c74395875126860f4c78e85ad08fe49fc7fe400f9fe600047fb800f1ff213ac0048014801f3fec0078ff300023fdc00484e91ff2005601b8df8801f3fcc0008ff71fea0ebc20780091ff2031c6fc921f063a1a04345914b0a6a1cd4395875107a60f542b9847f0bb216b47fe8655083e008400d40018002003c73b400180020fdc0154001802a3ddc0048ff9018e000420d803e80033fd46fc8051002a3ddc0058eb9000213a40a087c71e9d00060048ff91fe6487c34386cd0812015c02880151eee031c03c8001008602cc13780531e9e03fc00f808480a701b40bf810080a300547bb8ff9018e002401fcffb030a13ac0da8ff300121b2c8a5921f1bf100567fc8ff500123fcc6fc921f0d161d4434087352296030c028800104360054780803f032a04ac7a7806d00a6062c0c48ffb1fe20e040dc4053881201e4000873904de02cc20e8ffd0b6a15ca00ac409002a00247f98df9243e1a0488f914b0186014400090fd1ff613e40a081b91e9e09bc03681870e7100560058eb901a6035400a4049a1fa11a4358873f017500fe07491c6801f002c75c800f1ff202f40058eb9007e00246fc918506c1003e06a80d7001d010e00481a303323c0426c8f76806f487c8d380ea801737e47fa8ff90812002c7f9402f88f6000a005c00b09d2002490f91a70fbd00660738f5a80173fe40218df91fe63ddc0638009243e1a2c3a8802f00163fec27584d0801700640048ff3243e1a0439a800b0d423fd2005c1811fe6002490f86830e5e1a048ea911f007a014400580f51b12362c4bc87f712fa35b473b8049021a20ac0698f4f023a0514310805321a100be0048ff3243e1a2c3a886870d9a1a048ea911f1eee031c00580f5000235b473b816702e23d3c036817f036a13ac7fd8f4b1e0200bc08f9095006e27bc78e90d080873fe47f98df90012000402880c3243e1a0488f91d5008619b40e681cb1ff605f40ca8193032e102c7808f4f06de3fc408f80db217a34bc1af89bd099a0522021c00902d6010a029c72b07564d0c1e983bd0776199c281843303be0b0473a40439ada39da01bc0c7001200046fc8051007a487c0d986810d0e0e1c36681b508421e14137829f05723f92017d3070ca5006e1d780fb206e0f5413785b50ad63ff432d90ec80333d2c780400b9ff211347f98df9001200f490f86830e5e02ac7fa40099ff2006400580091eee00bc00d8df8805f00240178f76803745748758eb9003604c40938f00805f0654780800b1bf204c48ae8eb88033002c0048f77000205ac0b78eb91bf204c47808195005e0744014812b00ce0064231847c805f3fcc00580091eee05947a7816b1d7237e427c8ffb09d200e47fa8883005e3fdc24580ee805f00247bb800b02de194c6fc80c302d63ae40b28f4f01ae3fd4204805707ee46ac0418fdb192236343f08ff080570fd4329400b9fe639dc0048f770056002c3f0802e801f016c780400b80123ddc3f08ff1001e37e402880bd00d6)) (q (ReplayFast.packedGroup 6 0x1c01180fd0f661ed438486dd082646f2011c26b03f6166c00185ab0502435c39c869f06aa453c3d588ed0b7e00ec3758b7b00662d9a003c0010082192c0034021800602c4000801700422e7c5cc8b9b0546001c2d5864b0a7e435c099902d0fc23e3a010c119003e335a00cc003006a02c40008009009211e4006800f000a00fc024800308f200d4058800100120034007800500420bc417a821113ee10c400b8a0f0842281c001847905460064027835c8043000c00b8479001a00d400489ad136626bc4d189a708461084107802722de1f643c389b10ed242dc4d4401d8a0200ba00cc017117a257c0018623003200a42de82c913920a1c468401983f618f41a8805d141e277c15186eb012a011c83e808114190056384877d0eb619e43c680170006002c07e88f109e1002e5e4916f179d001600186230e0a001400b800b0842108c00184790162000400e877d0efe1e0435a8679004206ac00c85ab05020052010c7090842108c012802120923c8c01e86f3026238d422a84350045008638487890432008479081371aea011409183a90d021a0c39a872f0f5e0ef42cb8f51006e09842ef40218de604c406e8e3508b2008443583a90bc100966b28e1d1c3636fc09e83a9008a03d490e8023023211a45698a750edd008e5978acd10d61a5200ec0030162000400b800b0842108c7e784790056006400e84f101ea132c90e86ad23b20f5c04882e305d20af40fa80231c3a386c6df8025075211a4022818f01aa09cc5978acd10d6084c8844023826200e47908f231e264c741d480230d060c243978465005a0ef2015c0010b560a0490c84cb09e206ac00ac0150266086479140158002387400a8f88803b002c21084231f9e0064278801d1c3a386c6df83a908d20f243798b2f159a2cb4435873704260444489401d803a063c379802b165e2b34596886b042a04941d883b9209100ae235811908d238d456a8ad30eb61404911401d9e423c8c09b8123007a0ea4359868306121c2439791bd077500660058421034e06ac0d884eb1fc21b0c45c865b1d9e1b1457a8afd10be029c13f83b9076236fa007c003002e012423c800d006a188c38280b10012003c26591d9243216ac00e800b000a064407a802b003213ca015c77d0f021c2433c802b0bba46f42cb8b2c803b491481887e11f2600665ba8e211e4e413405f803d02660062007c003002e012423c800d006a188c38280b10012003c922800b000a064427780f50efa1e043c487090cf200840fa90a9003a00ac8de8825165900ae5658b21163e2c6408c859700561772010c0211c6a2c847a88b1e80573c2429f8f3680432cbc7a88b2c803b2b848de8ae2801f000c01a86230e0a40c400780030b56435c3f080b11f2600045ba8e211e4e413414080bf03020ea429f826b082d003e00180350c46003c6d385ff20a2196c829400f802e0acc8184009800601240818049002e000c00e8327006611e4010800d001e18f4309800913fe10fc4d58a05005627ca017c5970c8d0026001801d08f2003c3098033004218f40068327005e012400b800900162b445a08b3f165600ae02182bf0a02187c21881f50ea60ba43ae922a801300740178049000600245dd802b1a81002600e8033004218f4001832708f2003c00686230e0a005c0178009177a2e940fd8bc1008710c47a8802d0f1e0af43ae8756808308b4098825080130c9c00482111a2604646df8f271e423c8c02f84090bf90076001802f0162007457d8b7718e6084431b8000803b000c2b280030c6e000c2af8003008600841a7863d00820e1c00b8623003a1c1423c80df001a003c3098051009632440fa804c80a3005c027c387056501360008211178203cc5dd404b9402352c5de88811a25010e001802f0086487485480490c46012c303804d1d69012e001801705924874854804908f2003c0068623009a07d407a860d10fa10bc45f84550eb61e3465e8cb71ea232e2024c5650005010e31b8002808301040178b408083000c29a804115a20c8c039801c808301040108043117e2c32021c3872032073400282eb0006188c38280d125e901060028357069e0e1c00b800b00824ac41c740418e461c0c3bd8b2a8027004c3a08211036226ca01fc9eb0422269201bc611238900a6001802908f60082014c9730052270c1e089b6805300bc01489c0805f157c0014029805e00a44df402f936e13a4001802f08f20032017c7d90d922712014cd8f136d004e15081fb0191001e8b780a501f90016002899712de001c005898f0052004c4cf83c10abe266c3ec8998805300bc4ca896f001a12bc08480c11325001e4b786c9131d00164c79103131e25bc6b5896f005216642ec80371322184c00680070ad618e40b4898b06a21f043ce8557000900a60148006806f18ac4c740298ac2002e516802f00162c0c5a2899d00522b64598873b15de22fc58a400b80262d640148ad9133a002c23c8b248053004c0148b5880172cc4218855f16a2184c0198aef08f6159431e82bf168a2d2c280804f162a2cec0058a2c8043000c0108565183d00860108be10abe30841938ae70a46040c5b1819d003d00865738387006a00dc60f80130042309a01bc0130aca309a01ac00300531594081401d88f20072012c6371c2100860148025004100ae1088009864e) (q (ReplayFast.packedGroup 4 0x44787806f04f2006497a84eb1e52002c0098f2b0a7e36c40d589ea8027005c001865b1d9e0aca005c0030162000431180170e0a36fc1178f13045a3bcc0088f0f04f2076c03780c31e4610241d48d751ae63f3c005801b1e56004c00a831d1366269c01480310c3a0b0c00e89ac803300d400b80030c461f8406c8da70df100566df80c3034e06ac0d884eb0d363ca438c865b06ce1b12009c28b0006005c31185bd1b3a02e432d92f509d63ca2008cf5d24b64ab2005c0c3081200f41d4820d0422082413587af063a1cdc899866b0e7203dc21b81ab24361152003c009006a0124001801708f2003400780050c461c147e780b10002006401080070232007c1068111022a08241358d171a3e108c21091890e7244cc1e6829d2091001e001801708f2001401080b10002188c3828fcf000e223c5d68ba9174e108c210800b031e14dc0d58f9c8017083c8a38739002210dc899804107923872003c00308f200140108117000602c40008623002e1c147e78007179222745e284230842083c3c2872d001646f43ad80150cf204cc32580fc801704c407c8e1d1c360f141de40078862000c31180170e0a3f3c2cd81fb000e2f3c00580130c3a1e3c5bf875d006646f45b580f50c7a0194171400783f610c408b80030162000421184210546) (ReplayFast.packedGroup 1 0x1847b000618dc001855f000e002401a8049000611e4006800f000a188c38280b100023c847918dbf018608bc1168f131de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34020 : (runProg 6 (evenMask 217) (s34020,get4 s34020 0) p34020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  intro h14 h22 h28 h38 h52 h64 h76 h84 h90 h94 h100 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3989 u76 76),Z7599,(R u1 Z4 1)⟩,⟨(R u90 Z899 90),(R Z4884 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1975 u98 98),Z5544,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2955 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z291,Z4318,Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R Z5009 u14 14) u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2297,Z5641,Z2297,Z2297⟩,⟨Z3351,Z6983,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z472 90),(R Z4548 u38 38),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1372,(R Z5123 u84 84),Z1372,Z1372⟩,⟨(R u57 Z2509 57),Z5783,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7217 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4746 u14 14) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),Z5441,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2761,Z6377,Z2761,Z2761⟩,⟨Z3761,Z7420,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4042 u76 76),(R Z7667 u99 99),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z4911 u14 14) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2038,Z5567,Z2038,Z2038⟩,⟨(R u57 Z3034 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u22 Z1193 22),(R Z5032 u14 14),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2339,(R (R Z5719 u38 38) u107 107),Z2339,Z2339⟩,⟨Z3412,Z7050,Z3412,Z3412⟩⟩,⟨⟨Z518,(R Z4594 u107 107),Z518,Z518⟩,⟨(R u90 Z1421 90),(R Z5152 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2556,(R Z5809 u107 107),Z2556,Z2556⟩,⟨Z3615,(R (R Z7249 u28 28) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z4800 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5471,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2806 126),(R Z6713 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3805,Z7478,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u14 14),(R Z7718 u104 104),(R u1 Z41 1)⟩,⟨Z1041,(R Z4961 u14 14),Z1041,Z1041⟩,⟨(R u121 Z2115 121),(R Z5601 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3182 62),Z6889,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4404,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z5052 u14 14),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2390 126),(R Z5739 u38 38),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z7112,Z3446,Z3446⟩⟩,⟨⟨Z615,Z4654,Z615,Z615⟩,⟨Z1487,(R Z5173 u84 84),Z1487,Z1487⟩,⟨(R Z2634 u52 52),Z5838,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3661,(R Z7284 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z798,(R Z4821 u76 76),Z798,Z798⟩,⟨Z1776,Z5491,Z1776,Z1776⟩,⟨Z2852,(R (R Z6756 u68 68) u98 98),Z2852,Z2852⟩,⟨Z3839,(R Z7515 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z162,(R Z4140 u84 84),Z162,Z162⟩,⟨(R u22 Z1087 22),(R Z4981 u14 14),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u108 Z2175 108),(R Z5621 u107 107),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6912 u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4454,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5105 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u127 Z2437 127),Z5762,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3515,Z7191,Z3515,Z3515⟩⟩,⟨⟨Z651,Z4712,Z651,Z651⟩,⟨Z1565,(R Z5422 u107 107),Z1565,Z1565⟩,⟨(R u116 Z2703 116),(R Z5963 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3716,Z7364,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4856 u38 38) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5514,Z1902,Z1902⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6793 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3876,(R Z7573 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3998 u76 76),(R Z7612 u99 99),(R u1 Z12 1)⟩,⟨Z919,(R Z4891 u76 76),Z919,Z919⟩,⟨(R u7 Z1984 7),Z5548,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5015 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2306,Z5648,Z2306,Z2306⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨(R u90 Z485 90),Z4560,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1376,(R (R (R Z5139 u38 38) u84 84) u107 107),Z1376,Z1376⟩,⟨(R u57 Z2518 57),(R Z5791 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7222 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4753 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1609,(R Z5457 u38 38),Z1609,Z1609⟩,⟨(R Z2769 u125 125),(R Z6409 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3776,Z7438,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4061 u14 14),(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨Z969,(R (R Z4915 u14 14) u84 84),Z969,Z969⟩,⟨(R Z2054 u38 38),Z5572,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6850 u68 68),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1201,(R Z5037 u14 14),Z1201,Z1201⟩,⟨(R Z2346 u125 125),(R (R Z5723 u38 38) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R Z7072 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4603 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5157 u84 84) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2586 u52 52),Z5817,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z764,(R Z4805 u76 76),Z764,Z764⟩,⟨(R u1 Z1663 1),(R Z5476 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2821 u86 86),(R Z6725 u68 68),(R Z2821 u86 86),(R Z2821 u86 86)⟩,⟨Z3820,Z7492,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4103 u14 14),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R Z4966 u14 14),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2128 121),(R Z5606 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),(R Z6893 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4414,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5091 u38 38) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2396,(R Z5744 u38 38),Z2396,Z2396⟩,⟨Z3470,(R (R Z7132 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5179 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 Z2644 116),Z5843,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3689,Z7309,Z3689,Z3689⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4827 u38 38) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1787 u36 36),Z5496,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2859 127),(R Z6761 u68 68),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z3858,(R Z7531 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4154 u84 84) u107 107),Z194,Z194⟩,⟨(R u22 Z1100 22),(R Z4985 u14 14),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2207,Z5626,Z2207,Z2207⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5109 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2454,Z5766,Z2454,Z2454⟩,⟨Z3522,(R Z7197 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z685,Z4716,Z685,Z685⟩,⟨(R Z1579 u63 63),Z5427,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6019 u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3733,Z7398,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z849 65),(R Z4862 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,Z5519,Z1909,Z1909⟩,⟨(R u116 Z2911 116),(R Z6797 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z3881,(R Z7581 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4012 u76 76),Z7620,(R u1 Z16 1)⟩,⟨Z926,(R Z4896 u76 76),Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z5556 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6829 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4336 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R Z5021 u14 14) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2320,(R Z5710 u38 38),Z2320,Z2320⟩,⟨Z3375,Z7040,Z3375,Z3375⟩⟩,⟨⟨Z496,Z4568,Z496,Z496⟩,⟨Z1385,(R (R Z5143 u38 38) u84 84),Z1385,Z1385⟩,⟨(R u121 Z2538 121),(R Z5796 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3595,Z7232,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4758 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5461 u38 38),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2774 62),(R Z6493 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3783,(R Z7447 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4068 u14 14),(R (R Z7692 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z982,(R Z4952 u14 14),Z982,Z982⟩,⟨(R u57 Z2086 57),Z5577,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6869 u68 68) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5042 u14 14),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u62 Z2354 62),(R Z5728 u38 38),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,Z7082,Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z4614 u107 107),Z548,Z548⟩,⟨Z1461,(R (R Z5162 u84 84) u107 107),Z1461,Z1461⟩,⟨(R u116 Z2599 116),Z5823,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3635,(R (R Z7265 u98 98) u99 99),Z3635,Z3635⟩⟩,⟨⟨Z777,(R Z4809 u76 76),Z777,Z777⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2829,(R (R Z6738 u28 28) u68 68),Z2829,Z2829⟩,⟨Z3826,(R Z7496 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4116 u14 14),(R (R Z7760 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R Z4971 u14 14),Z1075,Z1075⟩,⟨Z2154,Z5611,Z2154,Z2154⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4434 u107 107),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1276 121),(R Z5095 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2412,(R Z5750 u38 38),Z2412,Z2412⟩,⟨Z3498,Z7160,Z3498,Z3498⟩⟩,⟨⟨Z632,Z4686,Z632,Z632⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5184 u84 84),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2657,Z5848,Z2657,Z2657⟩,⟨Z3696,Z7326,Z3696,Z3696⟩⟩,⟨⟨(R Z809 u76 76),(R Z4835 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R u127 Z2866 127),(R Z6779 u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z3862,(R Z7552 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4164 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4989 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),Z5632,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z6950,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4525 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5113 u84 84),Z1355,Z1355⟩,⟨(R (R Z2477 u44 44) u64 64),Z5771,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3528,Z7204,Z3528,Z3528⟩⟩,⟨⟨Z696,(R (R Z4736 u14 14) u76 76),Z696,Z696⟩,⟨(R u127 Z1583 127),Z5433,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2741,Z6189,Z2741,Z2741⟩,⟨Z3739,(R Z7406 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),(R Z4866 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,(R Z5535 u38 38),Z1921,Z1921⟩,⟨(R u57 Z2939 57),(R (R Z6801 u68 68) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3939 u107 107),(R Z7588 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u76 76),Z7642,(R u65 Z20 65)⟩,⟨Z940,(R (R Z4906 u14 14) u84 84),Z940,Z940⟩,⟨(R u7 Z1997 7),Z5562,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5026 u14 14) u107 107),Z1182,Z1182⟩,⟨Z2330,(R Z5714 u38 38),Z2330,Z2330⟩,⟨Z3385,(R Z7045 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z503,Z4582,Z503,Z503⟩,⟨Z1390,(R (R Z5148 u84 84) u107 107),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z5803 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7243 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4763 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,Z5467,Z1637,Z1637⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z6547 u28 28),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,⟨Z3789,Z7455,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4084 u14 14),(R Z7711 u98 98),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z4957 u14 14) u107 107),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5584,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6885,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4394,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),(R Z5047 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2382 126),(R Z5733 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R Z7097 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4642,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1471,(R Z5168 u84 84),Z1471,Z1471⟩,⟨Z2626,Z5830,Z2626,Z2626⟩,⟨Z3645,(R Z7275 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z783,(R Z4816 u76 76),Z783,Z783⟩,⟨Z1732,Z5486,Z1732,Z1732⟩,⟨Z2848,(R Z6751 u68 68),Z2848,Z2848⟩,⟨Z3830,Z7506,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4134 u84 84),(R Z7782 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 Z1080 22),(R Z4975 u14 14),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2162 u44 44),Z5615,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3256 127),Z6905,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4448,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1316 90),(R Z5099 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2427 u63 63),(R Z5757 u107 107),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩,⟨⟨Z646,Z4699,Z646,Z646⟩,⟨Z1555,(R Z5190 u84 84),Z1555,Z1555⟩,⟨(R u116 (R u100 Z2695 100) 116),Z5858,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3710,Z7337,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4851 u38 38) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5510 u38 38),Z1897,Z1897⟩,⟨Z2878,(R (R Z6785 u68 68) u98 98),Z2878,Z2878⟩,⟨Z3868,Z7567,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4174 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5005 u14 14) u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5636,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3335,(R Z6964 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z455,(R Z4535 u38 38),Z455,Z455⟩,⟨(R Z1363 u28 28),(R Z5119 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2487 108),Z5776,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3545,Z7209,Z3545,Z3545⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4741 u14 14) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1591,Z5437,Z1591,Z1591⟩,⟨Z2749,Z6245,Z2749,Z2749⟩,⟨Z3756,(R Z7415 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u22 Z876 22),(R Z4877 u76 76),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5539 u38 38),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u57 Z2943 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z3976 u14 14) u76 76),(R (R Z7592 u28 28) u104 104),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3990 u76 76),(R (R Z7605 u98 98) u99 99),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R Z4885 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5545,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u121 Z2956 121),(R Z6815 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4326 u38 38),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1149 7),(R (R Z5010 u14 14) u38 38),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2300,Z5644,Z2300,Z2300⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨Z473,(R Z4554 u107 107),Z473,Z473⟩,⟨Z1373,(R Z5124 u84 84),Z1373,Z1373⟩,⟨(R u57 Z2512 57),Z5784,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7219 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4747 u14 14) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),(R Z5454 u38 38),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2764,Z6379,Z2764,Z2764⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4044 u76 76),(R Z7673 u104 104),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4912 u14 14) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2050,Z5568,Z2050,Z2050⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6845 u28 28) u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4351,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u22 Z1195 22),(R Z5033 u14 14),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2342 u125 125),(R (R Z5720 u38 38) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨Z519,(R Z4596 u107 107),Z519,Z519⟩,⟨(R u90 Z1424 90),(R Z5153 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2560,(R Z5811 u107 107),Z2560,Z2560⟩,⟨Z3616,(R (R Z7250 u28 28) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4802 u38 38) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5473 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2809 126),(R Z6717 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3806,Z7489,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u14 14),(R (R Z7734 u28 28) u99 99),(R u1 Z42 1)⟩,⟨Z1049,(R Z4962 u14 14),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R Z5602 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3183 62),Z6890,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4406,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),(R Z5054 u14 14),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2391 126),(R Z5740 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z7118 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z620 u14 14),Z4655,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1490,(R Z5174 u84 84),Z1490,Z1490⟩,⟨(R Z2635 u52 52),Z5839,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z7286 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z799,(R Z4822 u76 76),Z799,Z799⟩,⟨Z1777,Z5492,Z1777,Z1777⟩,⟨(R u127 Z2853 127),(R (R Z6757 u68 68) u99 99),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z3840,Z7516,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4146 u38 38) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1088 22),(R (R Z4982 u14 14) u107 107),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5622 u107 107),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6918,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4456,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5106 u84 84) u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u127 Z2441 127),Z5763,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3517,(R Z7192 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z679,Z4713,Z679,Z679⟩,⟨Z1574,Z5424,Z1574,Z1574⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z5971 u68 68),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3718,(R Z7383 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4857 u38 38) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z5515,Z1903,Z1903⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6794 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨Z3877,Z7577,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4006 u38 38) u76 76),(R (R Z7613 u99 99) u104 104),(R u1 Z13 1)⟩,⟨Z921,(R Z4892 u76 76),Z921,Z921⟩,⟨(R u7 Z1986 7),Z5549,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z6820 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4332,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z5017 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z5650,Z2310,Z2310⟩,⟨Z3359,(R Z7022 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z486 90),Z4561,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1377,(R (R Z5140 u38 38) u84 84),Z1377,Z1377⟩,⟨(R u57 Z2521 57),(R Z5792 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z7224,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4754 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5458 u38 38),Z1614,Z1614⟩,⟨(R Z2770 u125 125),(R Z6411 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3778,(R Z7444 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4062 u14 14),(R (R Z7689 u28 28) u98 98),(R u65 Z29 65)⟩,⟨Z971,(R (R Z4917 u14 14) u84 84),Z971,Z971⟩,⟨(R Z2055 u36 36),Z5573,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3059 121),(R (R (R Z6856 u68 68) u98 98) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,(R Z5038 u14 14),Z1207,Z1207⟩,⟨(R Z2347 u125 125),(R Z5725 u38 38),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7075 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4604 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1447,(R (R Z5158 u84 84) u107 107),Z1447,Z1447⟩,⟨(R u116 Z2587 116),Z5819,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3620,(R Z7256 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z765,(R Z4806 u76 76),Z765,Z765⟩,⟨(R u1 Z1666 1),(R Z5477 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R Z6734 u68 68),Z2825,Z2825⟩,⟨Z3823,(R Z7493 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4106 u14 14),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R (R Z4968 u14 14) u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u107 107),(R Z5608 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3192 62),(R Z6894 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4416,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5092 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2401,(R Z5745 u38 38),Z2401,Z2401⟩,⟨Z3471,(R Z7134 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z628,Z4668,Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5180 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 Z2646 116),Z5844,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3690,Z7314,Z3690,Z3690⟩⟩,⟨⟨(R Z806 u76 76),(R Z4828 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1788 u36 36),Z5497,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2860 127),(R Z6763 u68 68),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z3859,Z7533,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4155 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1101 22),(R Z4986 u14 14),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2208,Z5628,Z2208,Z2208⟩,⟨Z3319,Z6932,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4516 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5110 u84 84),Z1341,Z1341⟩,⟨Z2463,Z5768,Z2463,Z2463⟩,⟨Z3524,Z7199,Z3524,Z3524⟩⟩,⟨⟨Z689,Z4722,Z689,Z689⟩,⟨Z1580,Z5428,Z1580,Z1580⟩,⟨Z2719,Z6077,Z2719,Z2719⟩,⟨Z3735,Z7400,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z851 65),(R Z4863 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R Z5532 u38 38),Z1914,Z1914⟩,⟨(R u116 Z2917 116),(R (R Z6798 u68 68) u98 98),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z3903 u84 84),Z7582,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4014 u76 76) u107 107),(R Z7624 u104 104),(R u1 Z17 1)⟩,⟨Z932,(R Z4898 u76 76),Z932,Z932⟩,⟨(R u7 Z1993 7),(R Z5557 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6832 u68 68) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4338,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5022 u14 14) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2321,(R Z5711 u38 38),Z2321,Z2321⟩,⟨Z3380,Z7041,Z3380,Z3380⟩⟩,⟨⟨Z497,Z4570,Z497,Z497⟩,⟨Z1387,(R (R Z5144 u38 38) u84 84),Z1387,Z1387⟩,⟨(R u121 Z2541 121),(R Z5797 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7238 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4760 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1630 u64 64),(R Z5462 u38 38),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2777 62),(R Z6495 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3784,(R (R Z7448 u28 28) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4070 u14 14),(R Z7694 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4953 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z5579,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6871 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4386 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5043 u14 14),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u62 Z2360 62),(R Z5729 u38 38),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,Z7084,Z3433,Z3433⟩⟩,⟨⟨Z551,(R Z4616 u107 107),Z551,Z551⟩,⟨Z1464,(R (R Z5163 u84 84) u107 107),Z1464,Z1464⟩,⟨(R (R Z2611 u98 98) u122 122),Z5824,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3641,(R (R Z7267 u98 98) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z779 u14 14),(R Z4810 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2831,(R Z6742 u68 68),Z2831,Z2831⟩,⟨Z3827,Z7501,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4130 u84 84),(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1077 22),(R Z4972 u14 14),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2157 u44 44),Z5612,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6900,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z387,Z4438,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5096 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2423,(R Z5754 u107 107),Z2423,Z2423⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩,⟨⟨Z635,Z4688,Z635,Z635⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5185 u84 84),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R Z2665 u99 99),Z5850,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3706,Z7332,Z3706,Z3706⟩⟩,⟨⟨(R Z810 u76 76),(R Z4836 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),Z5503,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2868 127),(R Z6780 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3863,Z7554,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5002 u14 14) u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2214 u44 44),Z5633,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3327,Z6953,Z3327,Z3327⟩⟩,⟨⟨Z436,(R Z4527 u38 38),Z436,Z436⟩,⟨Z1358,(R (R Z5116 u38 38) u84 84),Z1358,Z1358⟩,⟨(R (R Z2480 u44 44) u64 64),Z5772,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3530,(R Z7205 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4737 u14 14) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1586 127),(R Z5434 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2743,(R Z6193 u28 28),Z2743,Z2743⟩,⟨Z3750,Z7411,Z3750,Z3750⟩⟩,⟨⟨Z859,(R (R Z4869 u76 76) u107 107),Z859,Z859⟩,⟨Z1923,(R Z5536 u38 38),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z6805 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3947,(R (R Z7589 u28 28) u98 98),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u76 76),(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨Z942,(R (R Z4907 u14 14) u84 84),Z942,Z942⟩,⟨(R u71 Z2018 71),Z5563,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4346,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u22 Z1183 22),(R (R Z5027 u14 14) u107 107),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2332,(R Z5715 u38 38),Z2332,Z2332⟩,⟨Z3386,(R Z7046 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z506,Z4584,Z506,Z506⟩,⟨Z1391,(R Z5149 u84 84),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z5805 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7245,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4764 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z5468,Z1638,Z1638⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z6567 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,⟨Z3792,(R Z7462 u98 98),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4086 u14 14) u107 107),(R Z7712 u99 99),(R u1 Z38 1)⟩,⟨(R u22 Z1025 22),(R Z4958 u14 14),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u57 Z2099 57),(R Z5598 u38 38),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6886,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4396,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5048 u14 14),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u126 Z2384 126),(R Z5734 u38 38),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7100 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4644,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1472,(R Z5169 u84 84),Z1472,Z1472⟩,⟨Z2629,Z5832,Z2629,Z2629⟩,⟨Z3647,(R Z7278 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z787,(R Z4818 u76 76),Z787,Z787⟩,⟨(R (R Z1734 u36 36) u38 38),Z5488,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2849 u63 63),(R Z6752 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3832,(R Z7512 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4136 u84 84),Z7784,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1081 22),(R Z4976 u14 14),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u108 Z2163 108),(R Z5617 u107 107),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4450,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1317 90),(R Z5100 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 Z2430 127),(R Z5758 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3506,(R Z7183 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z647,Z4702,Z647,Z647⟩,⟨Z1556,Z5418,Z1556,Z1556⟩,⟨(R u116 Z2697 116),Z5860,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3712,Z7347,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4852 u38 38) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5511,Z1898,Z1898⟩,⟨Z2888,(R (R Z6786 u68 68) u99 99),Z2888,Z2888⟩,⟨Z3873,(R Z7568 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z247,(R Z4178 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5006 u14 14) u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5638,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3337,Z6965,Z3337,Z3337⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4540 u38 38),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1364 u28 28),(R Z5120 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2493 108),Z5777,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3550,(R Z7210 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4743 u14 14) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1592 127),Z5438,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2755,Z6269,Z2755,Z2755⟩,⟨Z3757,(R Z7416 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u22 Z877 22),(R Z4878 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5540 u38 38),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u57 Z2944 57),(R (R Z6810 u68 68) u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z3977 u76 76) u84 84),(R Z7594 u28 28),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3991 u76 76),(R (R Z7607 u98 98) u104 104),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4886 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1977,Z5546,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6817 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4327 u38 38),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1158 71),(R Z5013 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2302,Z5645,Z2302,Z2302⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z476 90),(R Z4556 u107 107),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1374,(R Z5125 u84 84),Z1374,Z1374⟩,⟨(R u57 Z2515 57),Z5786,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3577,(R Z7220 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4748 u14 14) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R (R Z5455 u38 38) u107 107),Z1600,Z1600⟩,⟨(R Z2766 u125 125),Z6405,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3763,(R Z7434 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4050 u14 14) u84 84),Z7675,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z4913 u14 14) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5569,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u121 Z3048 121),(R (R Z6847 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4354,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u22 Z1197 22),(R Z5034 u14 14),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2344 u125 125),(R (R Z5721 u38 38) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3415,Z7069,Z3415,Z3415⟩⟩,⟨⟨(R Z540 u76 76),(R Z4600 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,(R Z5154 u84 84),Z1427,Z1427⟩,⟨(R Z2581 u52 52),(R Z5812 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3617,(R Z7251 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z4803 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5474 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2812 126),(R Z6719 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3809,Z7490,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4098 u14 14),(R Z7735 u28 28),(R u1 Z44 1)⟩,⟨Z1062,(R Z4963 u14 14),Z1062,Z1062⟩,⟨(R u121 Z2119 121),(R Z5604 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3189 62),(R Z6891 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1256 u26 26),(R Z5088 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u126 Z2393 126),(R Z5741 u38 38),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,Z7122,Z3449,Z3449⟩⟩,⟨⟨(R Z621 u14 14),Z4658,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5175 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u116 Z2640 116),Z5840,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3665,Z7301,Z3665,Z3665⟩⟩,⟨⟨Z800,(R Z4823 u76 76),Z800,Z800⟩,⟨Z1779,Z5494,Z1779,Z1779⟩,⟨Z2855,(R Z6758 u68 68),Z2855,Z2855⟩,⟨Z3841,Z7521,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4150 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1098 22),(R Z4983 u14 14),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2200,(R Z5623 u107 107),Z2200,Z2200⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6921,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4458,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5107 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u127 Z2443 127),Z5764,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3519,(R Z7195 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z680,Z4714,Z680,Z680⟩,⟨(R Z1577 u63 63),Z5425,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R (R Z5991 u28 28) u68 68),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3719,Z7385,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R Z4860 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5516,Z1905,Z1905⟩,⟨(R u116 Z2905 116),(R Z6795 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z3878,(R Z7578 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4008 u38 38) u76 76),(R Z7615 u99 99),(R u1 Z14 1)⟩,⟨Z922,(R Z4894 u76 76),Z922,Z922⟩,⟨(R u7 Z1987 7),(R Z5551 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6822 u68 68) u99 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4334 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z5018 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R (R Z5708 u38 38) u107 107),Z2316,Z2316⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩,⟨⟨(R Z488 u76 76),Z4563,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1379,(R (R Z5141 u38 38) u84 84),Z1379,Z1379⟩,⟨(R u57 Z2522 57),(R Z5793 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3593,Z7227,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4755 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1620,(R Z5459 u38 38),Z1620,Z1620⟩,⟨(R Z2771 u125 125),Z6425,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3780,(R (R Z7445 u28 28) u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4063 u14 14),(R (R Z7690 u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z973,(R (R Z4918 u14 14) u84 84),Z973,Z973⟩,⟨(R (R Z2056 u36 36) u38 38),Z5574,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3071,(R (R Z6862 u68 68) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4364,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,(R Z5039 u14 14),Z1217,Z1217⟩,⟨Z2348,(R Z5726 u38 38),Z2348,Z2348⟩,⟨Z3427,Z7076,Z3427,Z3427⟩⟩,⟨⟨(R Z545 u107 107),(R Z4610 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1455,(R (R Z5159 u84 84) u107 107),Z1455,Z1455⟩,⟨(R u116 Z2590 116),Z5820,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3632,(R Z7258 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z775,(R Z4807 u76 76),Z775,Z775⟩,⟨(R u1 Z1668 1),(R Z5478 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2826,(R Z6735 u68 68),Z2826,Z2826⟩,⟨Z3824,(R Z7494 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4108 u14 14),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z69 65)⟩,⟨(R Z1073 u86 86),(R Z4969 u14 14),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z2136,Z5609,Z2136,Z2136⟩,⟨(R u62 Z3193 62),Z6895,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4426 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5093 u84 84) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2402,(R Z5747 u38 38),Z2402,Z2402⟩,⟨Z3472,Z7139,Z3472,Z3472⟩⟩,⟨⟨Z629,Z4674,Z629,Z629⟩,⟨(R Z1499 u125 125),(R Z5181 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u116 Z2648 116),Z5845,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3691,Z7320,Z3691,Z3691⟩⟩,⟨⟨(R Z807 u76 76),(R Z4833 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1790 u36 36),Z5499,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u127 Z2862 127),(R Z6767 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3860,(R (R Z7547 u99 99) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1102 22),(R Z4987 u14 14),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2210 u44 44),Z5629,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,(R Z6938 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4520 u38 38) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5111 u84 84),Z1352,Z1352⟩,⟨Z2469,Z5769,Z2469,Z2469⟩,⟨Z3525,Z7202,Z3525,Z3525⟩⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨Z1581,Z5429,Z1581,Z1581⟩,⟨Z2735,Z6079,Z2735,Z2735⟩,⟨Z3737,(R Z7403 u98 98),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z853 65),(R Z4864 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R (R Z5533 u38 38) u107 107),Z1919,Z1919⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6799 u68 68) u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z3915,(R Z7583 u104 104),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4018 u76 76),(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨Z935,(R Z4899 u76 76),Z935,Z935⟩,⟨(R u7 Z1995 7),Z5559,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z6833 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),Z4340,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5023 u14 14) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2323,(R Z5712 u38 38),Z2323,Z2323⟩,⟨Z3382,Z7042,Z3382,Z3382⟩⟩,⟨⟨Z499,Z4571,Z499,Z499⟩,⟨Z1388,(R (R Z5145 u38 38) u84 84),Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R Z5798 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7241 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4761 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5465,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 (R u22 Z2781 22) 62),(R (R Z6543 u28 28) u99 99),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,⟨Z3786,(R Z7450 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4078 u14 14) u38 38),Z7699,(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4955 u14 14) u38 38),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2091 57),Z5581,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6873 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z334,(R Z4388 u107 107),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5044 u14 14),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u126 Z2377 126),(R Z5730 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3434,Z7089,Z3434,Z3434⟩⟩,⟨⟨Z557,Z4631,Z557,Z557⟩,⟨Z1469,(R Z5165 u84 84),Z1469,Z1469⟩,⟨Z2613,Z5825,Z2613,Z2613⟩,⟨Z3642,(R Z7272 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R Z780 u14 14),(R Z4811 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1706 u98 98) u99 99),Z5484,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2832,(R (R Z6743 u68 68) u104 104),Z2832,Z2832⟩,⟨Z3828,(R Z7502 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4131 u84 84),(R Z7770 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1078 22),(R Z4973 u14 14),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2159 u44 44),Z5613,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3254 127),Z6903,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4442,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5097 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2425 u63 63),(R Z5755 u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,Z7176,Z3501,Z3501⟩⟩,⟨⟨Z641,Z4695,Z641,Z641⟩,⟨Z1553,(R Z5187 u84 84),Z1553,Z1553⟩,⟨(R u116 Z2693 116),Z5855,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3707,(R Z7333 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z811,(R (R Z4849 u38 38) u76 76),Z811,Z811⟩,⟨(R Z1894 u38 38),Z5504,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2869 127),(R Z6782 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z3864,Z7556,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5003 u14 14) u38 38) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5634,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3328,Z6959,Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z4528 u38 38),Z440,Z440⟩,⟨Z1361,(R Z5117 u84 84),Z1361,Z1361⟩,⟨(R u108 Z2481 108),Z5774,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3531,(R Z7207 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4738 u14 14) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1588 127),Z5435,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2744,(R Z6195 u28 28),Z2744,Z2744⟩,⟨Z3753,Z7412,Z3753,Z3753⟩⟩,⟨⟨Z864,(R (R Z4870 u76 76) u107 107),Z864,Z864⟩,⟨Z1959,(R Z5537 u38 38),Z1959,Z1959⟩,⟨(R u57 Z2941 57),(R Z6806 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3974 u14 14) u76 76),(R (R Z7590 u28 28) u99 99),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4034 u76 76),(R Z7649 u28 28),(R u65 Z22 65)⟩,⟨Z943,(R (R Z4908 u14 14) u84 84),Z943,Z943⟩,⟨(R u71 Z2019 71),Z5564,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1189,(R Z5029 u14 14),Z1189,Z1189⟩,⟨Z2334,(R (R Z5717 u38 38) u107 107),Z2334,Z2334⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨Z514,(R Z4590 u107 107),Z514,Z514⟩,⟨Z1392,(R Z5150 u84 84),Z1392,Z1392⟩,⟨(R u121 Z2550 121),(R Z5807 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7247,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4765 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z5469,Z1640,Z1640⟩,⟨(R u126 Z2800 126),Z6577,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3801,(R Z7474 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4088 u14 14) u107 107),(R (R Z7713 u99 99) u104 104),(R u1 Z39 1)⟩,⟨(R u22 Z1028 22),(R Z4959 u14 14),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u57 Z2100 57),(R (R Z5599 u38 38) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6887,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4400,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5049 u14 14),Z1235,Z1235⟩,⟨(R u126 Z2386 126),(R Z5735 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4650,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1473,(R Z5170 u84 84),Z1473,Z1473⟩,⟨Z2631,Z5833,Z2631,Z2631⟩,⟨Z3649,Z7280,Z3649,Z3649⟩⟩,⟨⟨Z788,(R Z4819 u76 76),Z788,Z788⟩,⟨(R (R Z1735 u36 36) u38 38),Z5489,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2850 u63 63),(R Z6753 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3833,Z7513,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z155,(R Z4138 u84 84),Z7786,Z155⟩,⟨(R u22 Z1082 22),(R Z4977 u14 14),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2166 108),(R Z5619 u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6907 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4451,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1322 90),(R Z5102 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2431,(R Z5759 u107 107),Z2431,Z2431⟩,⟨Z3510,Z7189,Z3510,Z3510⟩⟩,⟨⟨Z649,Z4703,Z649,Z649⟩,⟨Z1559,(R Z5420 u38 38),Z1559,Z1559⟩,⟨(R u116 (R u100 Z2698 100) 116),Z5866,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3713,(R Z7356 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4853 u38 38) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R Z5512 u107 107),Z1899,Z1899⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6787 u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z3874,Z7569,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4182 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1145 7),(R (R Z5007 u14 14) u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5639,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3339,Z6968,Z3339,Z3339⟩⟩,⟨⟨(R Z462 u14 14),(R Z4543 u38 38),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1365 u28 28),(R Z5121 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5779,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3555,Z7215,Z3555,Z3555⟩⟩,⟨⟨Z705,(R (R Z4744 u14 14) u76 76),Z705,Z705⟩,⟨(R u127 Z1594 127),Z5439,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2757,Z6271,Z2757,Z2757⟩,⟨Z3759,Z7417,Z3759,Z3759⟩⟩,⟨⟨Z880,(R Z4879 u76 76),Z880,Z880⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5542 u107 107),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u57 Z2946 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7596 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3994 u76 76),(R Z7611 u98 98),(R u1 Z7 1)⟩,⟨Z917,(R Z4889 u76 76),Z917,Z917⟩,⟨(R u7 Z1981 7),Z5547,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z6818 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4328 u38 38),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1161 71),(R Z5014 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2304,Z5647,Z2304,Z2304⟩,⟨Z3355,(R Z6998 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z483 90),Z4558,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1375,(R (R Z5138 u38 38) u84 84),Z1375,Z1375⟩,⟨(R u57 Z2516 57),(R Z5790 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,Z7221,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4749 u14 14) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5456 u38 38),Z1606,Z1606⟩,⟨(R Z2767 u125 125),Z6407,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3775,(R Z7437 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4052 u14 14) u84 84),Z7677,(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z4914 u14 14) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5570,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6848 u68 68) u98 98),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4356,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,(R Z5036 u14 14),Z1200,Z1200⟩,⟨(R Z2345 u125 125),(R (R Z5722 u38 38) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,Z7071,Z3422,Z3422⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4602 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1433 90),(R Z5155 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2582 u52 52),(R Z5814 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3618,(R (R Z7252 u28 28) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z758,(R (R Z4804 u76 76) u107 107),Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5475 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2815 126),(R Z6720 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3818,(R Z7491 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4100 u14 14),(R Z7738 u28 28),(R u1 Z45 1)⟩,⟨Z1067,(R Z4964 u14 14),Z1067,Z1067⟩,⟨(R u121 Z2126 121),(R Z5605 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3190 62),Z6892,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4412,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5089 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u126 Z2394 126),(R Z5743 u38 38),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z7131 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z623 u14 14),Z4662,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5178 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2643 116),Z5841,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3670,Z7308,Z3670,Z3670⟩⟩,⟨⟨Z804,(R Z4824 u76 76),Z804,Z804⟩,⟨Z1782,Z5495,Z1782,Z1782⟩,⟨(R u127 Z2856 127),(R (R Z6759 u68 68) u104 104),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z3854,(R Z7525 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4152 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u22 Z1099 22),(R Z4984 u14 14),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2204,Z5625,Z2204,Z2204⟩,⟨Z3317,(R Z6922 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),Z4460,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5108 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2449 u107 107),Z5765,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,Z7196,Z3521,Z3521⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨(R Z1578 u63 63),Z5426,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R (R Z6003 u68 68) u99 99),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3722,Z7387,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z847 65),(R Z4861 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,Z5517,Z1908,Z1908⟩,⟨Z2908,(R (R Z6796 u28 28) u68 68),Z2908,Z2908⟩,⟨Z3879,(R Z7580 u98 98),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R Z7618 u104 104),(R u1 Z15 1)⟩,⟨Z924,(R Z4895 u76 76),Z924,Z924⟩,⟨(R u7 Z1990 7),(R Z5553 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6823 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4335 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5019 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,(R Z5709 u38 38),Z2318,Z2318⟩,⟨Z3373,Z7026,Z3373,Z3373⟩⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨Z1384,(R (R Z5142 u38 38) u84 84),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R Z5794 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7228 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5460 u38 38),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2772,Z6427,Z2772,Z2772⟩,⟨Z3782,(R (R Z7446 u28 28) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u14 14),(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z976,(R (R Z4919 u14 14) u84 84),Z976,Z976⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6863 u68 68) u99 99),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4380 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5040 u14 14),Z1228,Z1228⟩,⟨(R u62 Z2351 62),(R Z5727 u38 38),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z7079,Z3428,Z3428⟩⟩,⟨⟨Z547,(R Z4612 u107 107),Z547,Z547⟩,⟨Z1458,(R (R Z5160 u84 84) u107 107),Z1458,Z1458⟩,⟨Z2593,Z5821,Z2593,Z2593⟩,⟨Z3633,Z7259,Z3633,Z3633⟩⟩,⟨⟨Z776,(R Z4808 u76 76),Z776,Z776⟩,⟨(R u1 Z1672 1),(R Z5479 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2828,(R Z6737 u68 68),Z2828,Z2828⟩,⟨Z3825,Z7495,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R Z4114 u14 14),(R (R Z7754 u28 28) u104 104),Z88⟩,⟨(R Z1074 u86 86),(R (R Z4970 u14 14) u107 107),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2141,Z5610,Z2141,Z2141⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6896 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4430,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z5094 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2403,(R Z5748 u38 38),Z2403,Z2403⟩,⟨Z3473,(R Z7158 u104 104),Z3473,Z3473⟩⟩,⟨⟨Z631,Z4675,Z631,Z631⟩,⟨(R u62 Z1504 62),(R Z5183 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2652,Z5847,Z2652,Z2652⟩,⟨Z3694,(R Z7322 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z808,(R Z4834 u76 76),Z808,Z808⟩,⟨Z1791,Z5500,Z1791,Z1791⟩,⟨(R u127 Z2865 127),(R Z6773 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z3861,(R Z7551 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z4988 u14 14),Z1129,Z1129⟩,⟨(R Z2212 u44 44),Z5630,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3322,Z6940,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),(R Z4524 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1353,(R Z5112 u84 84),Z1353,Z1353⟩,⟨(R (R Z2475 u44 44) u64 64),Z5770,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3527,Z7203,Z3527,Z3527⟩⟩,⟨⟨Z693,(R (R (R Z4733 u14 14) u76 76) u84 84),Z693,Z693⟩,⟨Z1582,(R Z5432 u38 38),Z1582,Z1582⟩,⟨Z2740,Z6175,Z2740,Z2740⟩,⟨Z3738,Z7405,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z854 65),(R Z4865 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,(R Z5534 u38 38),Z1920,Z1920⟩,⟨(R u57 Z2938 57),(R Z6800 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3935,Z7587,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u76 76),Z7637,(R u65 Z19 65)⟩,⟨Z938,(R Z4901 u76 76),Z938,Z938⟩,⟨(R u7 Z1996 7),Z5560,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6838 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5025 u14 14) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2325,(R Z5713 u38 38),Z2325,Z2325⟩,⟨Z3384,(R Z7043 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z500,Z4576,Z500,Z500⟩,⟨Z1389,(R (R Z5146 u38 38) u84 84),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R Z5802 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,Z7242,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4762 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5466,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2783 62),(R Z6545 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3787,(R Z7452 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4080 u14 14) u38 38),(R (R Z7705 u98 98) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4956 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),Z5582,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6884,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u86 86),(R Z5045 u14 14),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u126 Z2380 126),(R Z5732 u38 38),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,Z7096,Z3437,Z3437⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4636,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1470,(R Z5166 u84 84),Z1470,Z1470⟩,⟨Z2625,Z5826,Z2625,Z2625⟩,⟨Z3644,(R (R Z7273 u99 99) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4815 u38 38) u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1720,Z5485,Z1720,Z1720⟩,⟨Z2837,(R Z6745 u68 68),Z2837,Z2837⟩,⟨Z3829,Z7503,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4132 u84 84),(R Z7776 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1079 22),(R Z4974 u14 14),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2160 u44 44),Z5614,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3255 127),Z6904,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4446,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5098 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2426 u63 63),(R Z5756 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,(R Z7178 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z644,Z4698,Z644,Z644⟩,⟨Z1554,(R Z5188 u84 84),Z1554,Z1554⟩,⟨(R u116 Z2694 116),Z5857,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3708,Z7334,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4850 u38 38) u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u38 38),Z5506,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2874,(R (R Z6783 u28 28) u68 68),Z2874,Z2874⟩,⟨Z3866,(R Z7560 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5004 u14 14) u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2280 108),Z5635,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3333,(R Z6961 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z444,(R Z4532 u38 38),Z444,Z444⟩,⟨(R Z1362 u28 28),(R (R Z5118 u84 84) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2484,Z5775,Z2484,Z2484⟩,⟨Z3534,(R Z7208 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4740 u14 14) u38 38) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1589 127),Z5436,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2748,(R Z6215 u104 104),Z2748,Z2748⟩,⟨Z3754,(R Z7413 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z868,(R (R Z4871 u76 76) u107 107),Z868,Z868⟩,⟨Z1960,(R Z5538 u38 38),Z1960,Z1960⟩,⟨(R u57 Z2942 57),(R Z6807 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z3975 u14 14) u76 76),(R Z7591 u28 28),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4038 u76 76),Z7654,(R u65 Z23 65)⟩,⟨Z958,(R (R (R Z4910 u14 14) u38 38) u84 84),Z958,Z958⟩,⟨(R u71 Z2023 71),Z5566,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4348,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R Z5030 u14 14),Z1191,Z1191⟩,⟨Z2336,(R (R Z5718 u38 38) u107 107),Z2336,Z2336⟩,⟨Z3390,(R Z7048 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z515,(R Z4592 u107 107),Z515,Z515⟩,⟨Z1393,(R Z5151 u84 84),Z1393,Z1393⟩,⟨(R u121 Z2551 121),(R Z5808 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,(R Z7248 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4766 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z5470,Z1649,Z1649⟩,⟨(R u126 Z2803 126),Z6579,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3803,Z7476,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4090 u14 14),(R Z7717 u99 99),(R u1 Z40 1)⟩,⟨(R u22 Z1032 22),(R Z4960 u14 14),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2105,(R Z5600 u38 38),Z2105,Z2105⟩,⟨(R u62 Z3181 62),Z6888,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4403,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5051 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),(R Z5736 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z7104,Z3445,Z3445⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨Z1485,(R Z5172 u84 84),Z1485,Z1485⟩,⟨Z2632,Z5835,Z2632,Z2632⟩,⟨Z3651,Z7282,Z3651,Z3651⟩⟩,⟨⟨Z794,(R Z4820 u76 76),Z794,Z794⟩,⟨(R Z1736 u36 36),Z5490,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2851 u63 63),(R (R Z6754 u28 28) u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3835,(R Z7514 u98 98),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z158,(R Z4139 u84 84),Z158,Z158⟩,⟨(R u22 Z1086 22),(R (R Z4980 u14 14) u38 38),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2169,(R Z5620 u107 107),Z2169,Z2169⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6911,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4452,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1328 90),(R (R Z5104 u38 38) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u127 Z2435 127),Z5761,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3512,Z7190,Z3512,Z3512⟩⟩,⟨⟨Z650,Z4704,Z650,Z650⟩,⟨Z1564,Z5421,Z1564,Z1564⟩,⟨(R u116 (R u100 Z2700 100) 116),Z5869,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3715,(R Z7359 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4854 u38 38) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1900,Z5513,Z1900,Z1900⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6790 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3875,Z7572,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z288,Z4316,Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5008 u14 14) u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z5640,Z2295,Z2295⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4546 u38 38),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1366 u28 28),(R Z5122 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2507,Z5781,Z2507,Z2507⟩,⟨Z3572,Z7216,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4745 u14 14) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),Z5440,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2758,(R Z6363 u28 28),Z2758,Z2758⟩,⟨Z3760,(R Z7418 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u22 Z883 22),(R Z4883 u76 76),(R u22 Z883 22),(R u22 Z883 22)⟩,⟨(R Z1974 u104 104),Z5543,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2948 57),(R Z6812 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7597 u98 98),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34020 ok34020)
