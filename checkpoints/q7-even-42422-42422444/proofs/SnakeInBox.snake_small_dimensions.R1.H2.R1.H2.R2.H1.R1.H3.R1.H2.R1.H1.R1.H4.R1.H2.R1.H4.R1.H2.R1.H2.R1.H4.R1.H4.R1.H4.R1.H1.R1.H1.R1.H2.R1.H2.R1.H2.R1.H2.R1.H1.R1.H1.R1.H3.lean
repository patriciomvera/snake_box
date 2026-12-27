import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29596 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641669690) (lf 90117) (lf 90117)) (node (lf 132504104607889) (lf 1008926169741606952) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 1026943867054456904) (lf 14430134471) (lf 14430134471)) (node (lf 16510730462) (lf 13288128534) (lf 16510730462) (lf 16510730462))) (node (node (lf 1433739) (lf 136348770959444) (lf 1433739) (lf 1433739)) (node (lf 12819325111) (lf 8855464070661142249516) (lf 12819325111) (lf 12819325111)) (node (lf 123709958095056) (lf 9150593984532266614870) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457325) (lf 8781587017975575740452) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293663) (lf 1026920777309929500) (lf 53330676293663) (lf 53330676293663)) (node (lf 963883583311200390) (lf 864793387868880954) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880550) (lf 1071947979034574886) (lf 136355549880550) (lf 136355549880550)) (node (lf 3318163) (lf 15973810286) (lf 3318163) (lf 3318163))) (node (node (lf 8633859947400709554314) (lf 1008900880973791272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1080969471201968192) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856689) (lf 1900552) (lf 132507057856689) (lf 132507057856689)) (lf 4832067591))) (node (node (node (lf 872488965) (lf 112159246352456) (lf 872488965) (lf 872488965)) (node (lf 1458340) (lf 1117019159478976552) (lf 1458340) (lf 1458340)) (node (lf 12765696388194831515674) (lf 1035940071327039564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 1044931880908357658) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 1080983766665396314) (lf 5435957257) (lf 5435957257)) (node (lf 12953567408) (lf 864791189650931766) (lf 12953567408) (lf 12953567408)) (node (lf 1603345245797105732) (lf 9150621008329054142554) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3244351) (lf 122056931524646) (lf 3244351) (lf 3244351))) (node (node (lf 15235080355) (lf 112155286896668) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1080966172667084858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 936856482887630916) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424615)) (node (node (lf 97318390243469) (lf 1053942375476805672) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 8412697187890150195264) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 747674506507845644) (lf 811091) (lf 811091)) (lf 112159514787880))) (node (node (node (lf 9740205152083120300038) (lf 126452897726536) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135252212596902) (lf 864785692092792876) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832853197) (lf 8855464088253328293964) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 936839987327189024) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 1053968765702455398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 918834385179476022) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 8855491123045232099428) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 1044942877098541098) (lf 3260743) (lf 3260743))) (node (node (lf 56628540153895) (lf 126450682986524) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 8265105217603160948794) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 180232) (lf 62129856897103) (lf 62129856897103)) (lf 3539313)) (node (node (lf 7449600047) (lf 1008911876090232872) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 9150639008433912496192) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147479) (lf 1044931879968833548) (lf 8121147479) (lf 8121147479)) (lf 94567060275244))) (node (node (node (lf 81000834017446539126980612) (lf 1053954472319729740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104466155389082) (lf 1080958476085690412) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070935) (lf 1117015860944044116) (lf 14967070935) (lf 14967070935)) (node (lf 3326241) (lf 93469494558756) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305635340) (lf 117653515862044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125358017388738) (lf 8412697182392592056374) (lf 125358017388738) (lf 125358017388738)) (node (lf 135805726941383) (lf 96764875374624) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 114362363281476) (lf 3391829) (lf 3391829))) (node (node (lf 1400875) (lf 1117015860944044060) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 8634103149472806371386) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 891803990382395400) (lf 16040911055) (lf 16040911055)) (lf 3219847)) (node (node (lf 62126769446959) (lf 112155823800360) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 128649974677576) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161204) (lf 10334978070) (lf 206716307161204) (lf 206716307161204)) (lf 100064886947894)))) (node (node (node (node (lf 155659) (lf 1026922978950807610) (lf 155659) (lf 155659)) (node (lf 8855301943827497320592) (lf 1117012562409111592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 1117015860944044104) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255903944894) (lf 909831583300042774) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1695879) (lf 1008923973604081750) (lf 1695879) (lf 1695879)) (node (lf 12819292319) (lf 8855491092258906521644) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 8634112172065223917654) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7453250308979743342630) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164884652048) (lf 102259413696540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355992209000575549514) (lf 936845487368699952) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3440993) (lf 8191246189211708604484) (lf 3440993) (lf 3440993))) (node (node (lf 1417261) (lf 1080958476085461032) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150503900445091135552) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587504) (lf 999906875724562440) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 9328820252))) (node (node (node (lf 4630618117) (lf 5637734411) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 819749695013699628) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 8043744298613848326220) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 114359544709146) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 5033730115) (lf 8855301946572114755638) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132963) (lf 8486529217773582450784) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375425) (lf 7453367402570055188518) (lf 3375425) (lf 3375425))) (node (node (lf 55528088969251) (lf 123151745351708) (lf 55528088969251) (lf 55528088969251)) (node (lf 129206375243971) (lf 8265060181606887161914) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 130857453969518) (lf 15906726061) (lf 15906726061)) (lf 3391851)) (node (node (lf 1062944631225090188) (lf 102259413696552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 8412724209487914467392) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 1044925282898968588) (lf 2023651) (lf 2023651)) (lf 125353386082344))) (node (node (node (lf 352267) (lf 131950455947336) (lf 352267) (lf 352267)) (node (lf 34638576050203) (lf 8412580083304722071596) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 9150621000632472748108) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 12751192096) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1117019160754192486) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 9150503894947532996662) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 9150639029324633423974) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 107763951239216) (lf 3162443) (lf 3162443))) (node (node (lf 127005875298467) (lf 1008923970718318620) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 9150548933142830039098) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503521126143398363182) (lf 747682203089190920) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3473779)) (node (node (lf 16040468655) (lf 1080969471201902632) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 981896874993221704) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 114358605185036) (lf 7986667575) (lf 7986667575)) (lf 94567328809004))) (node (node (node (lf 112159850864778) (lf 117656804573268) (lf 112159850864778) (lf 112159850864778)) (node (lf 35738356244527) (lf 1053936877918912556) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967038111) (lf 1117018059967332436) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 7674638258362913259556) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 126450682626076) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 8412724203990356328502) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 108859906113568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 111063962566726) (lf 3539285) (lf 3539285))) (node (node (lf 90067113590792198824411146) (lf 1117018059967332380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 9150620990736868098106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 1071947978161569800) (lf 62129856716849) (lf 62129856716849)) (lf 3441021)) (node (node (lf 62126769446957) (lf 1080976068271767592) (lf 62126769446957) (lf 62126769446957)) (node (lf 119861130453186) (lf 1008923970718318664) (lf 119861130453186) (lf 119861130453186)) (node (lf 16712130793) (lf 108856349032470) (lf 16712130793) (lf 16712130793)) (lf 1008906381149601846)))) (node (node (node (node (lf 548883) (lf 1080966174479351866) (lf 548883) (lf 548883)) (node (lf 3959873587) (lf 1080987063388209192) (lf 3959873587) (lf 3959873587)) (node (lf 2040023) (lf 1117018059967332424) (lf 2040023) (lf 2040023)) (node (lf 3318163) (lf 747682203089240090) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 1080981567373705302) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1441187619047604256) (lf 8043618185729653817398) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 9150639020528540401750) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7453277330577507614758) (lf 3522871) (lf 3522871))) (node (node (lf 6644080675) (lf 1053944574500093980) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 918836583665827898) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245291) (lf 13154295876) (lf 131407546245291) (lf 131407546245291)) (node (lf 3375461) (lf 1044957172494745668) (lf 3375461) (lf 3375461))) (node (node (lf 26941055082509) (lf 100060390408232) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1053947873035190336) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 127556905418760) (lf 958563) (lf 958563)) (lf 128649974218763))) (node (node (node (lf 188423) (lf 119852807815175) (lf 188423) (lf 188423)) (node (lf 11437512780695877238806) (lf 7084387488397454164012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 8855419052257054507084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 1044942876024799258) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 963870381587365942) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 8634112177562782056544) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 7453277332776530870314) (lf 3506497) (lf 3506497))) (node (node (lf 10773348921001831055364) (lf 131948912115740) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314768067) (lf 9150503897146556252218) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676941) (lf 747674506507681800) (lf 15906676941) (lf 15906676941)) (lf 3309935)) (node (node (lf 3288719399) (lf 1026922976333217832) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 8486529200181396406336) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 7453232280287582666764) (lf 1859763) (lf 1859763)) (lf 128651921014824))) (node (node (node (lf 1400971) (lf 136348770959432) (lf 1400971) (lf 1400971)) (node (lf 11585104751532957843482) (lf 918828887084433452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913153249393756454942) (lf 1080981565829988436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 13959299104) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 1117024658312331376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1053942375477051446) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 747674512212148236) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 122057602613296) (lf 3342667) (lf 3342667))) (node (node (lf 1035927981061849222) (lf 1080981565829988380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 8634058113476532584506) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090831) (lf 91262015504392) (lf 132507192090831) (lf 132507192090831)) (lf 3375481)) (node (node (lf 12819226791) (lf 117653516124200) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1053954470104891464) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130743) (lf 7674728317161321299980) (lf 16712130743) (lf 16712130743)) (lf 1026915282369413164))) (node (node (node (lf 647199) (lf 123154362794068) (lf 647199) (lf 647199)) (node (lf 11732417495893935505438) (lf 9150548925446248644652) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 193520556818512) (lf 1080992560946430036) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457321) (lf 108862657576996) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 94562832187420) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 8634103147273783115830) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404901) (lf 792724801734443046) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490135) (lf 130855172161606) (lf 3490135) (lf 3490135))) (node (node (lf 102816082665643) (lf 1080992560946429980) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 918839882200711232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792661942320) (lf 1071950177184858120) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3383707)) (node (node (lf 91882494582086001678942224) (lf 128649974677544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1080981565829988424) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 909817289648668694) (lf 1007675) (lf 1007675)) (lf 1053942377423388726)))) (node (node (node (node (lf 1335435) (lf 105562445086784) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1080989262411497512) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1080992560946430024) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 7453232287984164061210) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 1008926172358901850) (lf 3288473613) (lf 3288473613)) (node (lf 175926222913568) (lf 8855274924974350483510) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 8486529214475047567450) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 107763280150566) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 1026926274868150300) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1008908577555415098) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071986469458690250) (lf 13556998218) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3506533) (lf 1044949476047454278) (lf 3506533) (lf 3506533))) (node (node (lf 1351106279510409228) (lf 981884780365135912) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 8412679173491640680512) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 909804095509020684) (lf 974899) (lf 974899)) (lf 102263909990440))) (node (node (node (lf 1630343) (lf 123154362794056) (lf 1630343) (lf 1630343)) (node (lf 135802505322663) (lf 8633913990591875072044) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 8634085144969901506636) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 11140382752) (lf 3211535) (lf 3211535))) (node (node (lf 47832447049751) (lf 1053967666459263076) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624729795) (lf 1035927976699035702) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 9150639026026098540640) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227973) (lf 114360618450986) (lf 3227973) (lf 3227973))) (node (node (lf 15369347237) (lf 1053954470104891420) (lf 15369347237) (lf 15369347237)) (node (lf 8634058123378647646346) (lf 1035930175722389562) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 936825693675814920) (lf 1957999) (lf 1957999)) (lf 3441009)) (node (node (lf 4228243499) (lf 105557948629032) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 8634112159970596012096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958565) (lf 7453250294686092181516) (lf 958565) (lf 958565)) (lf 136348502523944))) (node (node (node (lf 42334217674757) (lf 1008918476045942860) (lf 42334217674757) (lf 42334217674757)) (node (lf 105015911211163) (lf 1008900880974020652) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 1026943867054456916) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 909831583300042784) (lf 3178785) (lf 3178785))) (node (node (lf 119859250946186) (lf 105557411561500) (lf 119859250946186) (lf 119859250946186)) (node (lf 97926681079912863791333380) (lf 8486466144289054965814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 765696606900404250) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244369) (lf 111063425695806) (lf 3244369) (lf 3244369))) (node (node (lf 22542605918217) (lf 1026943867054456860) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 8486511182484352008250) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 11006148616) (lf 16175194287) (lf 16175194287)) (lf 3473785)) (node (node (lf 26941189365801) (lf 126450682888232) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 119852807913544) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 7674755338759085572108) (lf 16577781975) (lf 16577781975)) (lf 1116987274916986924))) (node (node (node (lf 1302673) (lf 126452897726548) (lf 1302673) (lf 1302673)) (node (lf 106115691372703) (lf 8634085127377715462188) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321437) (lf 8855419057754612645974) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 130852890460196) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1080958476085461020) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 855775196920397862) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473755) (lf 122059750096976) (lf 3473755) (lf 3473755))) (node (node (lf 129205167038635) (lf 94562832187432) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 1008911876090298432) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 13288128520) (lf 132507192074449) (lf 132507192074449)) (lf 123154362793995)) (node (node (lf 132504104607919) (lf 1026938369496236072) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907479) (lf 1035947767908483144) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577847519) (lf 909820588183601174) (lf 16577847519) (lf 16577847519)) (lf 1080963973643681803))))) (node (node (node (node (node (lf 155653) (lf 102263910105146) (lf 155653) (lf 155653)) (node (lf 864788446912544912) (lf 1026940568519524392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038151) (lf 1035951066443415624) (lf 14967038151) (lf 14967038151)) (node (lf 16510730430) (lf 13556596758) (lf 16510730430) (lf 16510730430))) (node (node (lf 1695883) (lf 981902375571374166) (lf 1695883) (lf 1695883)) (node (lf 12819325103) (lf 9150611975841031946284) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 8634103164865969160278) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 6494019617145101828134) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 1053942375476805660) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 7527136375461634375738) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880548) (lf 11409514538) (lf 136355549880548) (lf 136355549880548)) (node (lf 3342687) (lf 1044942878440718398) (lf 3342687) (lf 3342687))) (node (node (lf 8633913991695816810634) (lf 1026915279751708712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 1116998268757803072) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 15972810760) (lf 132507057660081) (lf 132507057660081)) (lf 9060286492))) (node (node (node (lf 2483101701) (lf 112159514787912) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 1080992560946429992) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 1053954470104957004) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 107762474844186) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 3288604689) (lf 3288604689)) (node (lf 1581232) (lf 8412580088802280210486) (lf 1581232) (lf 1581232)) (node (lf 1603345245797105700) (lf 8855491117547673960538) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3277119) (lf 15570616358) (lf 3277119) (lf 3277119))) (node (node (lf 12013887651) (lf 5637734428) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1116994970222919738) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 127556503167044) (lf 16175177963) (lf 16175177963)) (lf 3457383)) (node (node (lf 130304007577765) (lf 1080963973643681832) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 8634058116775067467840) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 9395503116) (lf 811059) (lf 811059)) (lf 9060384808))) (node (node (node (lf 1138699) (lf 128651921014856) (lf 1138699) (lf 1138699)) (node (lf 135252682399910) (lf 7896071249239915102252) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101305037) (lf 9150611993433217990732) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 999890383049900064) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1053968765970890854) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8265060179407863906358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780423) (lf 9150639028225121796196) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 1044943976610185258) (lf 3293511) (lf 3293511))) (node (node (lf 56628540203047) (lf 128649974677532) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 8412679170193105797178) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 108856348950536) (lf 62129856897071) (lf 62129856897071)) (lf 3359091)) (node (node (lf 11879702699) (lf 1026926274868150312) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 9150666030031676768320) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147447) (lf 107761535320076) (lf 8121147447) (lf 8121147447)) (lf 94567328710700))) (node (node (node (lf 81000834017453136398098442) (lf 1080976069815566412) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816283967642) (lf 1116987273641525292) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070927) (lf 1035953265466703956) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 7231889378995314442276) (lf 3195173) (lf 3195173))) (node (node (lf 156132798865420) (lf 119852807553052) (lf 156132798865420) (lf 156132798865420)) (node (lf 15302435010) (lf 8634058111277509328950) (lf 15302435010) (lf 15302435010)) (node (lf 135805726941351) (lf 96765278027808) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 122058944790596) (lf 3424597) (lf 3424597))) (node (node (lf 32438747504683) (lf 1035953265466703900) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 8855464078357723643962) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 909818389160312840) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 35737416605737) (lf 1008918473160097832) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 131948912214088) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161204) (lf 909811792090447894) (lf 206716307161204) (lf 206716307161204)) (lf 963870384875814966)))) (node (node (node (node (lf 286731) (lf 1035930178205564986) (lf 286731) (lf 286731)) (node (lf 1080969475564880016) (lf 1026943867054456872) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1108007568553951430) (lf 1035953265466703944) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 909834881834975254) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 1026938371845161046) (lf 1433759) (lf 1433759)) (node (lf 7084410014100092207262) (lf 9150638997438796218412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 8855473100950141190230) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 1044928583178731558) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516225552) (lf 981886979388424220) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453701) (lf 8412580091001303466042) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992209000575549482) (lf 936845487771353136) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3473761) (lf 1044943978355015748) (lf 3473761) (lf 3473761))) (node (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 963875879145603136) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919390896) (lf 127556502716424) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 117657073008668))) (node (node (node (lf 4630814725) (lf 9328820296) (lf 4630814725) (lf 4630814725)) (node (lf 11437260579116744491030) (lf 8633895976193365557292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510733373595) (lf 8634040108973627719756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 122056126218266) (lf 3326217) (lf 3326217))) (node (node (lf 14026940557) (lf 1053965467436007520) (lf 14026940557) (lf 14026940557)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 8634103170363527299168) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 1044942876830105638) (lf 3408193) (lf 3408193))) (node (node (lf 55528357437477) (lf 125351037042716) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 8412634134196832010298) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 76967290437640) (lf 16175177957) (lf 16175177957)) (lf 3441003)) (node (node (lf 1062946280693858444) (lf 918836583665713192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 8634085138372831739968) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 6494001588452941152268) (lf 2023635) (lf 2023635)) (lf 125353654517800))) (node (node (node (lf 614411) (lf 131948912115723) (lf 614411) (lf 614411)) (node (lf 32439015923739) (lf 8633941012189639344172) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 9150639015030982262860) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 13153894432) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 1080992562758418538) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1008906378532257846) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 9150666050922397696102) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 108863462883376) (lf 3195211) (lf 3195211))) (node (node (lf 127005875364007) (lf 1026938369496236060) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 8265123232001670463546) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 765696601867108360) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506547)) (node (node (lf 11745452199) (lf 1116998268757737512) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 1008918473160097864) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2040055) (lf 122055186694156) (lf 2040055) (lf 2040055)) (lf 963864887586111532))) (node (node (node (lf 918828891648401546) (lf 117657073008724) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35738356244511) (lf 1080958476085788716) (lf 35738356244511) (lf 35738356244511)) (node (lf 8265145767599913156766) (lf 1053968763756265556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227943) (lf 1044931881579446308) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 128649974317084) (lf 4228128799) (lf 4228128799)) (node (lf 47833655337027) (lf 8634085132875273601078) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076843046387410583718) (lf 114357464334368) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 114362497499206) (lf 3359063) (lf 3359063))) (node (node (lf 90068884478223274941366282) (lf 1053968763756265500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 8855491099955487916090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317723713616) (lf 11408850952) (lf 202317723713616) (lf 202317723713616)) (lf 3473789)) (node (node (lf 35737416572945) (lf 1117004865827602472) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531287650685304900) (lf 1026938369496236104) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712122600) (lf 111055640723478) (lf 16712122600) (lf 16712122600)) (lf 1008906381418037302)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971498381370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691405347) (lf 1117015860944044072) (lf 3691405347) (lf 3691405347)) (node (lf 2040033) (lf 1053968763756265544) (lf 2040033) (lf 2040033)) (node (lf 3326211) (lf 10335027226) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 1080981567642140758) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 8264979114614571089974) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 9150666042126304673878) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 1044931881713664038) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1080966172666970140) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154308) (lf 102260219117626) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407411962059) (lf 13154345028) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391845) (lf 1071984267817238596) (lf 3391845) (lf 3391845))) (node (node (lf 1351106279510458404) (lf 918834384642424872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 1080969471202066496) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 127557308121096) (lf 1007735) (lf 1007735)) (lf 131948911755275))) (node (node (node (lf 319495) (lf 119855827861576) (lf 319495) (lf 319495)) (node (lf 11437512784544503480342) (lf 837764093523214380) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410684874907) (lf 9150566957436944203852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7674737332057157451802) (lf 3293453) (lf 3293453))) (node (node (lf 3422740499) (lf 1117015862219309152) (lf 3422740499) (lf 3422740499)) (node (lf 13624713411) (lf 981884780365283382) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 8855473106447699329120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 1044931881982099498) (lf 3522881) (lf 3522881))) (node (node (lf 11611185315) (lf 136347495497756) (lf 11611185315) (lf 11611185315)) (node (lf 8043708269824413548682) (lf 981886979388637242) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 9395339272) (lf 15906676909) (lf 15906676909)) (lf 3342703)) (node (node (lf 4228259887) (lf 1053944574500093992) (lf 4228259887) (lf 4228259887)) (node (lf 62127843385361) (lf 8634103152771341254720) (lf 62127843385361) (lf 62127843385361)) (node (lf 1728691) (lf 1044926382410612748) (lf 1728691) (lf 1728691)) (lf 128652189450280))) (node (node (node (lf 1663115) (lf 112159246417996) (lf 1663115) (lf 1663115)) (node (lf 11585104749883086422042) (lf 94563637723180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393488019486) (lf 1117010363385823316) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391773) (lf 14898937888) (lf 3391773) (lf 3391773))) (node (node (lf 120409073901723) (lf 94560953106460) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150469) (lf 1080963973643927606) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726957799) (lf 765688910319009804) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 15570698288) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981531652230) (lf 1117010363385823260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 8855419042361449857082) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 262152) (lf 132507192090799) (lf 132507192090799)) (lf 3408249)) (node (node (lf 16040452263) (lf 119852807815208) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898653840) (lf 1080976068271767624) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023655) (lf 1044942875085275148) (lf 2023655) (lf 2023655)) (lf 1035922481624170540))) (node (node (node (lf 81605370723245044590002182) (lf 123154631229524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11732412989545260630046) (lf 8634058105779951190060) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556818464) (lf 1117021358502264916) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522857) (lf 111061680865316) (lf 3522857) (lf 3522857))) (node (node (lf 6375596059) (lf 94563637493788) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 8855464076158700388406) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 792724802137096230) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 114362765934666) (lf 3359067) (lf 3359067))) (node (node (lf 129204361732267) (lf 1117021358502264860) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 105558754000960) (lf 1695823) (lf 1695823)) (node (lf 202317723467824) (lf 11811553288) (lf 202317723467824) (lf 202317723467824)) (lf 9060286475)) (node (node (lf 91882494649641645491159056) (lf 131948912214056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641470487) (lf 1117010363385823304) (lf 52232641470487) (lf 52232641470487)) (node (lf 25502367860) (lf 792724797103849494) (lf 25502367860) (lf 25502367860)) (lf 1053942377691824182)))) (node (node (node (node (lf 1597579) (lf 1008911878707740736) (lf 1597579) (lf 1597579)) (node (lf 12550856883) (lf 1117018059967332392) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002698) (lf 1117021358502264904) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 5435957261) (lf 5435957261)) (node (lf 12953567408) (lf 9150422830154240180278) (lf 12953567408) (lf 12953567408)) (node (lf 15772442787) (lf 8634103167064992415834) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 108862791794726) (lf 3506491) (lf 3506491))) (node (node (lf 15235063971) (lf 1035933474257109020) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1026922976333332538) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 13959602256) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3539301) (lf 1071984267951456326) (lf 3539301) (lf 3539301))) (node (node (lf 97318390292645) (lf 1008906378532012072) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 8634040102376557953088) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 6272586616372495335436) (lf 1007715) (lf 1007715)) (lf 9060286504))) (node (node (node (lf 9740061023700435124228) (lf 123154631229512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 104465887019174) (lf 8855274919476792344620) (lf 104465887019174) (lf 104465887019174)) (node (lf 990912328639266970) (lf 9150593979034708475980) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 882796790993436704) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 1080989263955099748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1053942375476953142) (lf 14161600707) (lf 14161600707)) (node (lf 1044961022799544484) (lf 9150666047623862812768) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162439) (lf 122057199960106) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642914) (lf 1117004865827602460) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478159274122) (lf 1053944574500307002) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 84664140349448) (lf 62129856929895) (lf 62129856929895)) (lf 3457393)) (node (node (lf 7449468971) (lf 105558753935400) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 8855473088855513284672) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958549) (lf 7674611223571009454092) (lf 958549) (lf 958549)) (lf 136348770959400))) (node (node (node (lf 42334217805837) (lf 1026932874287022156) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816351084699) (lf 1026915279751938092) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321431) (lf 1035951066443415636) (lf 15101321431) (lf 15101321431)) (node (lf 3211553) (lf 127556502716448) (lf 3211553) (lf 3211553))) (node (node (lf 981886983952621706) (lf 4832165916) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 97926681115941660810297348) (lf 8634040096878999814198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 10335772698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260753) (lf 114361960628286) (lf 3260753) (lf 3260753))) (node (node (lf 26940786663433) (lf 1035951066443415580) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 8634085135074296856634) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943847) (lf 891802890870751240) (lf 16040943847) (lf 16040943847)) (lf 3506553)) (node (node (lf 35737416622125) (lf 128649974579240) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 123151745450056) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 8781559983183671934988) (lf 16577781943) (lf 16577781943)) (lf 837769595577647158))) (node (node (node (lf 1433745) (lf 128652189450324) (lf 1433745) (lf 1433745)) (node (lf 12953575607) (lf 8855446056262632734764) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212113) (lf 9150566962934502342742) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 7305793448880598712356) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 1116987273641295900) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 8855491097756464660534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 891803993939427366) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490139) (lf 15570960464) (lf 3490139) (lf 3490139))) (node (node (lf 129205167055019) (lf 918828887084204072) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 1026926274868215872) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 13556596744) (lf 132507192074417) (lf 132507192074417)) (lf 136348502523915)) (node (node (lf 106114751766673) (lf 1053959967663112232) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 1053962166686400584) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577847487) (lf 11811553302) (lf 16577847487) (lf 16577847487)) (lf 1080963975456096310))))) (node (node (node (node (node (lf 286725) (lf 981886982677020730) (lf 286725) (lf 286725)) (node (lf 1080969475564880044) (lf 1053962166686400552) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577650887) (lf 1053965465221333064) (lf 16577650887) (lf 16577650887)) (node (lf 16510599358) (lf 13959299094) (lf 16510599358) (lf 16510599358))) (node (node (lf 1302663) (lf 981902375839809622) (lf 1302663) (lf 1302663)) (node (lf 12819325087) (lf 8855473077860397006892) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 8855464093750886432854) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 93469628776486) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293649) (lf 1080963973643681820) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035945575395639430) (lf 864793388674187322) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 11812118576) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 7453376426261984362564) (lf 3375457) (lf 3375457))) (node (node (lf 8633913990596238000266) (lf 1035922479140667432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8633995066380284166208) (lf 7449731143) (lf 7449731143)) (node (lf 132506789224625) (lf 909834881834975240) (lf 132506789224625) (lf 132506789224625)) (lf 4832067595))) (node (node (node (lf 4630585349) (lf 5637734407) (lf 4630585349) (lf 4630585349)) (node (lf 30239992635415) (lf 1117021358502264872) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 1080976068271833164) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 108861986488346) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 1026943869403299936) (lf 5436088337) (lf 5436088337)) (node (lf 1597507) (lf 8486367065097252634678) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 9150639022727563657306) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326271) (lf 130853024677926) (lf 3326271) (lf 3326271))) (node (node (lf 15235113123) (lf 117653516124188) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 918836584202731578) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726117) (lf 127556637384774) (lf 15906726117) (lf 15906726117)) (lf 3539303)) (node (node (lf 1062946280693907620) (lf 1116992771199516712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434569) (lf 8855419045659984740416) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 90169349013516) (lf 679987) (lf 679987)) (lf 117656804573224))) (node (node (node (lf 106507) (lf 128652189450312) (lf 106507) (lf 106507)) (node (lf 1107989974220161190) (lf 8043645201829859950636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160135155916) (lf 8634112166567665778764) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227927) (lf 1071947978161569824) (lf 3227927) (lf 3227927))) (node (node (lf 32437673631771) (lf 1080990363466727526) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 8412634131997808754742) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 9150666049822886068324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 8781541985277836836906) (lf 3342663) (lf 3342663))) (node (node (lf 88858040197222780681601030) (lf 131948912214044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 8634040099078023069754) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833839) (lf 122052099096584) (lf 61030076833839) (lf 61030076833839)) (lf 3391859)) (node (node (lf 11879702695) (lf 1035933474257109032) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 112155823800392) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 108861046964236) (lf 7986798679) (lf 7986798679)) (lf 918828891312324652))) (node (node (node (lf 112711552868493) (lf 1080976070084001868) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564735) (lf 8633995055385167888428) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1053967664244621396) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 1044928583044513828) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 123151745089564) (lf 1302559) (lf 1302559)) (node (lf 125358017388738) (lf 8855419040162426601526) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870068535266394310) (lf 958496) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473749) (lf 15570862148) (lf 3473749) (lf 3473749))) (node (node (lf 32438613270563) (lf 1053967664244621340) (lf 32438613270563) (lf 32438613270563)) (node (lf 130305886822541) (lf 9150611983537613340730) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 936839987327189000) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 62125695672361) (lf 1026932871938015272) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 136347495596104) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161204) (lf 91262015504406) (lf 206716307161204) (lf 206716307161204)) (lf 963870385144250422)))) (node (node (node (node (lf 548875) (lf 1053944576715079738) (lf 548875) (lf 548875)) (node (lf 1080969475564863632) (lf 1035951066443415592) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950551) (lf 1053967664244621384) (lf 16711950551) (lf 16711950551)) (node (lf 3227907) (lf 936856480001851414) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 1035945571099918422) (lf 1695903) (lf 1695903)) (node (lf 1581121) (lf 9150666019036560490540) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 9150621006130030886998) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 96768163708966) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 1008908577555300380) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 8855301948771138011194) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992209000575352874) (lf 127555160940592) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3490145) (lf 1044946177378304068) (lf 3490145) (lf 3490145))) (node (node (lf 26941055131661) (lf 837769590141796392) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 981890277923520576) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367650955440) (lf 127556636950536) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 123154631229468))) (node (node (node (lf 1105927) (lf 117656804573256) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 8855256905078282829868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 8855401037858544992332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 15570518042) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 1080987064931844192) (lf 14027202705) (lf 14027202705)) (node (lf 5570617411) (lf 918834384642572342) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425509) (lf 8855464099248444571744) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 7453376409769309945894) (lf 3440961) (lf 3440961))) (node (node (lf 10773096719422698307588) (lf 126450682888220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129206509461699) (lf 8633995063081749282874) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177933) (lf 693631310173929480) (lf 16175177933) (lf 16175177933)) (lf 3457387)) (node (node (lf 1433647) (lf 981886979388424232) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 91268860657676) (lf 2023603) (lf 2023603)) (lf 126452897726504))) (node (node (node (lf 1155211) (lf 131950724382792) (lf 1155211) (lf 1155211)) (node (lf 11585104751532957909034) (lf 8855301941074556616748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105784551419033653416149022) (lf 9150666036628746534988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 13288128544) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 1117021359777448042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1026920777310175286) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 9150666053121420951658) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 111062486171696) (lf 3244363) (lf 3244363))) (node (node (lf 819750800901554310) (lf 1035945568885194780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 8412697184591615311930) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192090855) (lf 10334978056) (lf 132507192090855) (lf 132507192090855)) (lf 3539315)) (node (node (lf 12819226795) (lf 112155286896680) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 1026932871938015304) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 15570403340) (lf 16712130791) (lf 16712130791)) (lf 981879286095626284))) (node (node (node (lf 112161729912970) (lf 119856096297044) (lf 112161729912970) (lf 112161729912970)) (node (lf 35738356211743) (lf 1116987273641623596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1080990361923141716) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 104464611000356) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 131948911853596) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 8855446061760190873654) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 130849736343584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 122059079008326) (lf 3408215) (lf 3408215))) (node (node (lf 90068884532267570048622602) (lf 1080990361923141660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 9150639005135377612858) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713584) (lf 909820588183601160) (lf 202317723713584) (lf 202317723713584)) (lf 3506557)) (node (node (lf 62126769446953) (lf 123151745450024) (lf 62126769446953) (lf 62126769446953)) (node (lf 186924762046546) (lf 1035945568885194824) (lf 186924762046546) (lf 186924762046546)) (node (lf 1007723) (lf 122052099178518) (lf 1007723) (lf 1007723)) (lf 1026920779927552054)))) (node (node (node (node (lf 1335431) (lf 105562176553024) (lf 1335431) (lf 1335431)) (node (lf 1499315) (lf 1035953265466703912) (lf 1499315) (lf 1499315)) (node (lf 16644833494) (lf 1080990361923141704) (lf 16644833494) (lf 16644833494)) (node (lf 3350935) (lf 90170288537626) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 1117010364392734806) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 8486340043499488362550) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 8634085152666482901082) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 8781442903887011250214) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 1116994970222805020) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 963872580610621498) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 13288513606) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424613) (lf 7674755370644922777670) (lf 3424613) (lf 3424613))) (node (node (lf 1351106279510458380) (lf 100061195714600) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1116998268757901376) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 130857453862920) (lf 974947) (lf 974947)) (lf 136348770959388))) (node (node (node (lf 581639) (lf 119852807815179) (lf 581639) (lf 581639)) (node (lf 93696104730988573316399126) (lf 8043618180232095678508) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999920078253867210) (lf 8412724216084984234060) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 11006148640) (lf 3326221) (lf 3326221))) (node (node (lf 5570224147) (lf 1035953267681312868) (lf 5570224147) (lf 5570224147)) (node (lf 14161584323) (lf 1008906378532159542) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 9150621011627589025888) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 108863060230186) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 1008918473160097820) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634004080183119200394) (lf 1008908577555513402) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 882782497342062600) (lf 15906480301) (lf 15906480301)) (lf 3375473)) (node (node (lf 7449485359) (lf 1080966172666970152) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192721) (lf 8855464081656258527296) (lf 62128917192721) (lf 62128917192721)) (node (lf 135255098540210) (lf 93467883945996) (lf 135255098540210) (lf 135255098540210)) (lf 131950455947304))) (node (node (node (lf 1155085) (lf 112159514853452) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 963864884029227052) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195735) (lf 1053962166686400596) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490077) (lf 1900576) (lf 3490077) (lf 3490077))) (node (node (lf 102265185853578) (lf 100059182333980) (lf 102265185853578) (lf 102265185853578)) (node (lf 55531042021381) (lf 1116992771199762486) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 1007638) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 1044946176036126768) (lf 3178833) (lf 3178833))) (node (node (lf 8486322024707295297670) (lf 1053962166686400540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 9150566947541339553850) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 114354578259976) (lf 16175194343) (lf 16175194343)) (lf 3424633)) (node (node (lf 16040583343) (lf 123151745351720) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1117004865827602504) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 7453376395475658784780) (lf 2023639) (lf 2023639)) (lf 1080958477629521964))) (node (node (node (lf 1187979) (lf 125353386082388) (lf 1187979) (lf 1187979)) (node (lf 106115691405471) (lf 8855419034664868462636) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457250336) (lf 1117024657037197396) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 114360215797796) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 1035922479140667420) (lf 4228112407) (lf 4228112407)) (node (lf 56630687948871) (lf 9150611981338590085174) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 11141029926) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 15570911306) (lf 3391835) (lf 3391835))) (node (node (lf 102815948431523) (lf 1117024657037197340) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 963875879145504832) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107241) (lf 12751192072) (lf 132507192107241) (lf 132507192107241)) (lf 112159246352395)) (node (node (lf 106114751783085) (lf 136347495596072) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 1008926169741606984) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 11140382742) (lf 1941725) (lf 1941725)) (lf 1080963973643681799)))) (node (node (node (node (lf 1597603) (lf 1026926277485690944) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 1053968763756265512) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 1117024657037197384) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 93468823470106) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 1026940571136852058) (lf 2214731785) (lf 2214731785)) (node (lf 12953567408) (lf 864791188845625398) (lf 12953567408) (lf 12953567408)) (node (lf 8634112179769926238370) (lf 9150612001129799385178) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 111061815083046) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 1080969471201902620) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1035930175722291258) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 13959651408) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359079) (lf 8191291228506517274698) (lf 3359079) (lf 3359079))) (node (node (lf 95119232770189) (lf 1026920777309929512) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 8855401031261475225664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007699) (lf 84671790792716) (lf 1007699) (lf 1007699)) (lf 9328721960))) (node (node (node (lf 9740205138888510980100) (lf 125353386082376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220161190) (lf 9150422824656682041388) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999919527894007962) (lf 8486529206778466173004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 891803990382395424) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 1080989264223535204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 1080963973643829302) (lf 15235342531) (lf 15235342531)) (node (lf 1062975421309026468) (lf 8855473108646722584676) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211591) (lf 15570649130) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 117653516222492) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1080966172667183162) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 2147663880) (lf 62129856929871) (lf 62129856929871)) (lf 3482023)) (node (node (lf 4228243495) (lf 963875879145439272) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 9150620994035402981440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 1044928581433901068) (lf 2023543) (lf 2023543)) (lf 819749699509993516))) (node (node (node (lf 80999653353768227677749252) (lf 1026932874555457612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 104466155454634) (lf 1035922479140896812) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321423) (lf 1053965465221333076) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 6494001601647080685604) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 112155286634524) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 8855401025763917086774) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 999883787524096026) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 108864805060676) (lf 3342673) (lf 3342673))) (node (node (lf 26940786647049) (lf 1053965465221333020) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 8855446063959214129210) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943823) (lf 765703198936973320) (lf 16040943823) (lf 16040943823)) (lf 3539321)) (node (node (lf 35737416622121) (lf 131948912115752) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 125351037141064) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 8781587004781436207116) (lf 16577650871) (lf 16577650871)) (lf 100064618414134))) (node (node (node (lf 1695889) (lf 131950455947348) (lf 1695889) (lf 1695889)) (node (lf 12953575599) (lf 9150593961442522431532) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 8634085150467459645526) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 7674737337554715590692) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 100060390408220) (lf 14966841503) (lf 14966841503)) (node (lf 118211393151171) (lf 9150639002936354357302) (lf 118211393151171) (lf 118211393151171)) (node (lf 131957033582820) (lf 936839990213214246) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162463) (lf 130855843250256) (lf 3162463) (lf 3162463))) (node (node (lf 129205167022243) (lf 94563637493800) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1035933474257174592) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 13959299080) (lf 132507191877809) (lf 132507191877809)) (lf 94567328481308)) (node (node (lf 132504104607917) (lf 1080981565829988392) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672326) (lf 1080983764853276744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577716415) (lf 127555160375318) (lf 16577716415) (lf 16577716415)) (lf 1116992771199516679))))) (node (node (node (node (node (lf 548869) (lf 1008908580441292858) (lf 548869) (lf 548869)) (node (lf 1080961229026328720) (lf 1080983764853276712) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631495) (lf 1080987063388209224) (lf 122609976631495) (lf 122609976631495)) (node (lf 15973728446) (lf 1900566) (lf 15973728446) (lf 15973728446))) (node (node (lf 1433735) (lf 1008923973335646294) (lf 1433735) (lf 1433735)) (node (lf 12819292335) (lf 9150620983040286703660) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 9150611998930776129622) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 7231889380094826070054) (lf 3260721) (lf 3260721))) (node (node (lf 10625612834976808796176) (lf 1116992771199516700) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035945575865442438) (lf 8043645209526441345082) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 11812167728) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225))) (node (node (lf 8633913991695749628042) (lf 1053936877918584872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 8855355995265201438784) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587536) (lf 936856480001851400) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 9328721948))) (node (node (node (lf 2483134469) (lf 9060384840) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 1117024657037197352) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 1117004865827668044) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 111061009776666) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1026943869671735392) (lf 5436219409) (lf 5436219409)) (node (lf 4765294659) (lf 8633941017687197483062) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245796859940) (lf 9150666044325327929434) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 119852807815196) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8043699252721969889338) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 127558247997534) (lf 15906726093) (lf 15906726093)) (lf 3359083)) (node (node (lf 1062946280693907596) (lf 864793387331960872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 9150566950839874437184) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154362794024))) (node (node (node (lf 221195) (lf 131948912115719) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8855473095452583051340) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 11811553312) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397651) (lf 1080990363735162982) (lf 32437539397651) (lf 32437539397651)) (node (lf 55530505150531) (lf 8633995060882726027318) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 8855491124144743727206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408201) (lf 104465416306736) (lf 3408201) (lf 3408201))) (node (node (lf 88859811084653856798556166) (lf 136347495596060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104516) (lf 8855401027962940342330) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143666798638) (lf 84664543035400) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3424627)) (node (node (lf 12819243183) (lf 1053947873035026472) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 963882476215304264) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 111060070252556) (lf 7986798647) (lf 7986798647)) (lf 94567060373548))) (node (node (node (lf 94567664820362) (lf 1117004867103031372) (lf 94567664820362) (lf 94567664820362)) (node (lf 35738356244535) (lf 1008900880974118956) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967038159) (lf 1080989262411497556) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 125351036780572) (lf 2214846491) (lf 2214846491)) (node (lf 15302492357) (lf 9150566945342316298294) (lf 15302492357) (lf 15302492357)) (node (lf 9076870068535266394278) (lf 1007648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 130855037943876) (lf 3490133) (lf 3490133))) (node (node (lf 58827831877675) (lf 1080989262411497500) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 8855473085556978401338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 999890383049900040) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 35737416605713) (lf 1053954470104891432) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 981902372551442504) (lf 14698569923) (lf 14698569923)) (node (lf 25233924212) (lf 262166) (lf 25233924212) (lf 25233924212)) (lf 981884783653765174)))) (node (node (node (node (lf 286739) (lf 1080966172666970119) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 1053965465221333032) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 1080989262411497544) (lf 1843415) (lf 1843415)) (node (lf 3260675) (lf 936859778536783894) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 1053959969877868630) (lf 1695919) (lf 1695919)) (node (lf 35738356162593) (lf 837769591081353270) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 8855491115348650704982) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 7305703377987562766374) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 1026922976333217820) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 9150449853951027707962) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992207350703931434) (lf 127555160989744) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3514795) (lf 1044949475913236548) (lf 3514795) (lf 3514795))) (node (node (lf 24741897609229) (lf 864791188308672552) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1008911876090396736) (lf 16040730831) (lf 16040730831)) (node (lf 1085497268139327664) (lf 936859778536783880) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 125353654517788))) (node (node (node (lf 73735) (lf 117657073008712) (lf 73735) (lf 73735)) (node (lf 11437512784544503578646) (lf 9150404810258172526636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 9150548943038434689100) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149))) (node (node (lf 114361021636748) (lf 1080987063388209163) (lf 114361021636748) (lf 114361021636748)) (node (lf 6644359235) (lf 100061195862070) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 9150612004428334268512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 96768432144426) (lf 3473729) (lf 3473729))) (node (node (lf 88255274378863047984037892) (lf 128649974579228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 8855355991966666555450) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 76967961526280) (lf 16175177901) (lf 16175177901)) (lf 3285391)) (node (node (lf 3288719403) (lf 1008908577555300392) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 9150593972437638709312) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 7231871351402665394188) (lf 1859795) (lf 1859795)) (lf 126453166161960))) (node (node (node (lf 1269899) (lf 136348502523976) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909018) (lf 9150449846254446313516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756520478) (lf 1053959967663112276) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3244315) (lf 13556596768) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 1117024658043895920) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 1035927976699134006) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 1007624) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 114361021104176) (lf 3293515) (lf 3293515))) (node (node (lf 1035923583015338118) (lf 1053959967663112220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 8486484160886587736122) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194347) (lf 909811792090447880) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 16040452267) (lf 5637734440) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 1035940071326974024) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130775) (lf 7453367388276404027404) (lf 16712130775) (lf 16712130775)) (lf 1008900883859898412))) (node (node (node (lf 385055) (lf 123151745449991) (lf 385055) (lf 385055)) (node (lf 96111964126363120197550110) (lf 8855401020266358947884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 1117019159478976596) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 107763145932836) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 136347495235612) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 9150593966940080570422) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 130850138996768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 15570878534) (lf 3424599) (lf 3424599))) (node (node (lf 90068884532267569981440010) (lf 1117019159478976540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 9150666026733141884986) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792661942320) (lf 127554757672968) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3539325)) (node (node (lf 91880723694654925561987088) (lf 125351037141032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 186924762046532) (lf 1053959967663112264) (lf 186924762046532) (lf 186924762046532)) (node (lf 1007707) (lf 11006148630) (lf 1007707) (lf 1007707)) (lf 1035927979182309430)))) (node (node (node (node (lf 1597575) (lf 105557948629003) (lf 1597575) (lf 1597575)) (node (lf 1532083) (lf 1053967664244621352) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 1117019159478976584) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 91269800181786) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 1117010364661170262) (lf 2214731789) (lf 2214731789)) (node (lf 1441187619047604256) (lf 8633913996089433210934) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 9150593986731289870426) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 104464745218086) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 105557948629020) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 981886979388538938) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 13556949066) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457381) (lf 1044946177512521798) (lf 3457381) (lf 3457381))) (node (node (lf 1351104630041640972) (lf 963870381587218472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 8043744292016778559552) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 9395421196) (lf 974931) (lf 974931)) (lf 94567328481320))) (node (node (node (lf 1368199) (lf 119856096297032) (lf 1368199) (lf 1368199)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 8486511192379956658252) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 765703198936973344) (lf 3162383) (lf 3162383))) (node (node (lf 47832446984211) (lf 1035953267949748324) (lf 47832446984211) (lf 47832446984211)) (node (lf 15235326147) (lf 1026920777310076982) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040516) (lf 8855491120846208843872) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 111062083518506) (lf 3195205) (lf 3195205))) (node (node (lf 15369281699) (lf 1035940071326973980) (lf 15369281699) (lf 15369281699)) (node (lf 8634058124478226456714) (lf 1026922976333430842) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8855504637150434525356) (lf 909804095508938760) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408241)) (node (node (lf 3154468903) (lf 1116994970222805032) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 9150611986836148224064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 7231889365801174908940) (lf 991349) (lf 991349)) (lf 131950724382760))) (node (node (node (lf 42334217707533) (lf 963882479772155980) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015911276699) (lf 981879282807144492) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 1117012562409111636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 15972810784) (lf 3522845) (lf 3522845))) (node (node (lf 119857371897994) (lf 102258474024988) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926090784102505085681668) (lf 8412679167994082541622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 15570264086) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 1044957171152568368) (lf 3211601) (lf 3211601))) (node (node (lf 26940786663461) (lf 1117012562409111580) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 8412724206189379584058) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 130849265942536) (lf 16175194319) (lf 16175194319)) (lf 3449251)) (node (node (lf 1450033) (lf 125351037042728) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 117653516222536) (lf 5839167571) (lf 5839167571)) (node (lf 2023607) (lf 7674737324360576057356) (lf 2023607) (lf 2023607)) (lf 1080958477897957420))) (node (node (node (lf 1187975) (lf 125353654517844) (lf 1187975) (lf 1187975)) (node (lf 12953575611) (lf 9150566939844758159404) (lf 12953575611) (lf 12953575611)) (node (lf 193520556703776) (lf 8265123247394833252438) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195179) (lf 15570599972) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 1053936877918584860) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 8855473083357955145782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 11141079078) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440987) (lf 130855440597066) (lf 3440987) (lf 3440987))) (node (node (lf 129204227498147) (lf 837764092583575592) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 981890277923422272) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 13153894408) (lf 132507192107185) (lf 132507192107185)) (lf 117656804573195)) (node (node (lf 132503030849709) (lf 1008923970718318632) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 1026940568519524424) (lf 52232641372183) (lf 52232641372183)) (node (lf 1933532) (lf 909818389160312854) (lf 1933532) (lf 1933532)) (lf 1080963975187660854)))) (node (node (node (node (lf 106663500660870) (lf 1053947875249963072) (lf 106663500660870) (lf 106663500660870)) (node (lf 1466533) (lf 1080990361923141672) (lf 1466533) (lf 1466533)) (node (lf 12765696389844702937114) (lf 1008918473160163404) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 7453277323980437848090) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 1080983766396960858) (lf 3288473609) (lf 3288473609)) (node (lf 1581246) (lf 7527136373262611120182) (lf 1581246) (lf 1581246)) (node (lf 1876069) (lf 8855473103149164445786) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 114360350015526) (lf 3211583) (lf 3211583))) (node (node (lf 12013854883) (lf 1116998268757737500) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1053944574500208698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 1900667) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408231) (lf 1044949476315889738) (lf 3408231) (lf 3408231))) (node (node (lf 130303739125925) (lf 1035927976698888232) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 9150548936441364922432) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 7231817308207136849932) (lf 1007667) (lf 1007667)) (lf 112159246352424))) (node (node (node (lf 79791760605864921497911300) (lf 125353654517832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135252682399922) (lf 864785691287486508) (lf 135252682399922) (lf 135252682399922)) (node (lf 15101305051) (lf 8634103159368411021388) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 909818389160312864) (lf 3293455) (lf 3293455))) (node (node (lf 10256777044239291965446) (lf 1117018061242564708) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161633475) (lf 1116992771199664182) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070777794724) (lf 9150621013826612281444) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 7674728333653995716650) (lf 3227975) (lf 3227975))) (node (node (lf 30239724216359) (lf 123151745450012) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 1116994970223018042) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 91262015422472) (lf 62129856929839) (lf 62129856929839)) (lf 3506545)) (node (node (lf 7449468967) (lf 981890277923356712) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 8855491103254022799424) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 96766418878476) (lf 8121147495) (lf 8121147495)) (lf 837764098019508268))) (node (node (node (lf 81000833945388945089052676) (lf 1035940073541779532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104466155454618) (lf 1053936877918814252) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321375) (lf 1080987063388209236) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 91270471270436) (lf 3277089) (lf 3277089))) (node (node (lf 156132798865434) (lf 5637472284) (lf 156132798865434) (lf 156132798865434)) (node (lf 13691822274) (lf 9150548930943806783542) (lf 13691822274) (lf 13691822274)) (node (lf 131407143526567) (lf 91267719807008) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 111063828348996) (lf 3375445) (lf 3375445))) (node (node (lf 1333091880732508196) (lf 1080987063388209180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510062301325) (lf 9150593969139103825978) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 11140382728) (lf 16040943791) (lf 16040943791)) (lf 3187075)) (node (node (lf 62125695688745) (lf 136347495497768) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 126450682986568) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 747682203089190934) (lf 2039929) (lf 2039929)) (lf 918834388870463542))) (node (node (node (lf 1302667) (lf 131950724382804) (lf 1302667) (lf 1302667)) (node (lf 12953575583) (lf 8634103141776224976940) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 8855446079352376918102) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 8781541981979301953572) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749213) (lf 1008906378532012060) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023044291) (lf 9150666024534118629430) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355080093924) (lf 127554489901094) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244383) (lf 15571075166) (lf 3244383) (lf 3244383))) (node (node (lf 6862972516324592599178) (lf 963864884028997672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1053947873035092032) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 14898937864) (lf 132507057856721) (lf 132507057856721)) (lf 100064886702108)) (node (node (lf 132503030833297) (lf 1117010363385823272) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038163) (lf 1117012562409111624) (lf 14967038163) (lf 14967038163)) (node (lf 16040845503) (lf 13153894422) (lf 16040845503) (lf 16040845503)) (lf 1116992772475125814))))))
set_option maxRecDepth 524288 in
private def p29596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4002351c0511f111a860288f868d3f00e47a7433380a60cca036c04d00d9053601b814c866b014c19a433980a60ce20aac03702a9054601b8150829f00dc0a74153806e054a0c3c051030d05fe028817e830301440c0418380a2060a340c0511e7d06160288184860700e41814069809a01a2033c04d00cd01ae026806a81af013c06b40d5809e035206cc04f01b10c1601c8304860f00e4183430180720c0233ec2b91ed119de01b8f288ca33f6c01d46498932007a323c73d0d01191629885f68c8714d40d2426f9ffa041a0b6c0f10066089c8014005800a3b62068c04701a100163288e911d12358c70c8df71c0603c404f802f049201240d990030c86191c322875f0e5e1d3c31080050cf61a840b681e304dd001601780490c921c0433e800502dd09ce35182728ca3380c0de86511a9e387c6f1809f02b640aa328c1bd008e03c433b80f1037a1944758430980720c2233bc249022605bc33b87610d3e09ca328cdf91ada056c818412d832204b2068c0d10ca205ba818c09f0cd940be29481a69ff7153c30346519ff61942816c5ab0c09380e74e82271c0540ae07a866c8da31a9c368464d8ebe1932814c04501320644013805ca04f045409d4f4180a23d0231ec39709dd01ce31e8072a04b037449c5023815a0e340484c2987ee30a27f1cfe300c1404e35d86209fc300bc0258fe1202540863a086b50d660a627bccf7909dd0016002803a8d971d84365501f80a2070c048433780a60cda80ec1ff01213f460398fd101790cee029833aa0370c441db50198042018280bc6250cf1404e1ba802f0556404a80ac02f20270c3c17c50118daa0ee2320c64100e5403e01780bc9ebf11bc7af500d8c4a1b6231bc63700e51a8e35180728e8b1d9c3a285a69fb300bc0ac8023007509be124826e9f8b11bc1de466d805e1924380866d028a003c0028fc48c9300bc31486491fb11a8e31e872f0d45402e2c282069f9301cc7e4810a9f97004c0398fcb0c154026380867c8d731d3c35c46c58d4e1b127f1cfe300e518e631c80729ebf01cc1de8f5f0c6d401e7fa82989fb73f6c08350058c4a18c2801c0b1017540061ef844908393ee601b8fb882d301240b44fff83c60a6234ac7670d293ff67e9865c9ff71cbc33d4ff98cfa1c043194ff7809a02a40d080669feb1d5435646158c2a1b727f9c1c50299178e2f18ff18be61d4c3b387648ce31cf4338461b8c361b9a7dcc1c51f711bd63b386f49fdf07b414946a99fa619e2349c6930ee21aa23aac7570ea918fe31f80728dc31d9c3704fed8526187e30f86929fd70e3c04846758ebe19d2335c74f0cd53f6e32e86258e9e1892060c03100e63f4406046858ee21a4a0f8c6770d0a07c2317c7610c5d3d0e2d385f31e861d0a7e1c5a71f861c42334c0490066044c7ed816b0cd23fa63b086769fcf00cc7ed4fe581ce0374039805f1fc718dc3af862c9fc31b1430ac0730c2a190231dc63b00e53f7e03982f90c761afe3a786be9fbb19b438086c29fb7044c0a3468981621a227ecc03b000602ea342c7610d093f5e029838901213f567e880728d131a240394fd38e9e19127e8c6450e9e18ea344c63d1eea02ea308c6110d113f3e3af86429f7b00ec0398fbd0c413f3639786508ccf1d7c33346bb8ebe1aea7e5c7610c713f267de86589f8f01e41014fc5817600ec321875f0c413f0e3b887429f7f01447df4fc18c2219b2394c7670e513efe0e681829f7b1d7c31b4fbb806e07447dcc11502993ede01b81d1022a053a39dc56d0c33186439d40db809e036a348c5550c05187630e86908243047c09085b48c37186c3ad46a98d520a527dac5bf0bc13ece06480de8c2f1d5430b86ad05253ec62e282f107f93e862f984751f421d927d7c70d0c361ac414a4fad8232007a30fc61f0d513eae0f68a809f53045c09d4fa7852a08bc7d2c6a90d171dc43454fa38dc23e863b387069f3f11042fb4f9d828208b23a3c7470b4d3e6e1e3858a8dc71d5c3714f998b96180a7cbc6fb0e1e1a6a7cac6df0de71dc43794f93883a3e462d386f70eae1d1a7c7c3fd1f1b1b7c375c7710dd53e2e10081f901213e2609281cf03013e1e0e6817e9f0b149c220832b06cd3e0e2f08f8188e20f4e3aa87570e110f2e1e5807d07a53dfe2dd83d707d53df612f82631ef7014408b81cd03013d6615c8f589ef3014c1c882b906753dde01c83030bb20c027bac72f0c8d3dce1818f71899e13642da4f6f842e08827b6c0830112007a7b5c5f30e2a1d5c3b441198232046c2da4f6980720e441804f6788860db237ec75f0df93d9622183709ec714d42fb4f61871a0f427afc75f0da93d76099801e9eb7172c2e984f89eb3014c1c883329eaf11ec2fb4f5587163d4e01c82b106053d461c583d09e9f0e2c1804f4d87ca16cc7a482209e9717cc14987650ece1aaa7a4c137003d3d1e2f7831b1e8b106c2f986f31e871dc43b14f41839e060a79fc11d02fd14362f7831b0a193cf62db85e309461d4c389c7670e253cee0c98f398be61a0439e876a9e6f14d479ac4430bed3cce2f7831b084117962db85c10bc93cc62d785ab09d613940e9814c8bcf16dc2f34f2f8b6e170c2f24f2d83d215ca795c5f10422099c1264f29823a072c0aa4f278bde11241ef841a9e4b07a40c94f238282057a2f0c5b70bc13c861d583af1875) (ReplayFast.packedGroup 6 0x37c6809803c9bd707242be838f0ac910be21780d69bb717543014dd5842e03520f8c52503e1373e103808f079d192624d864889bb137427085b49a2f175c300466d857a0aec2da4005800a35ec04e8e4e8c670adc16f43a18e421bdc20d416f8aae1802002c0051d6d032e10a8220800b3a740028d7b0196389c6f581b702260124019866d02de05646e38e731dea00841d0807d015a393c77980dd0c6637dc76f8189096a04ec00e8d170ebe0cf41704d1786f60ddc77b90331dd10e860e38049074218fc03990090cbe05ac0c48203051a393c33dc0dd020d0e860e383a1041616142bd8ef306f63bda1d0c021038e0a3472780dd1bee041c0c4865d040e18942c2803d1de60e8c1d08e0e8ceb0dec6ed416f8cda05ba335c3790c6d05be08981b70cd605bc13285f103ae371c72786511a2e3d2a336c1b70cda1884089867502d6062405480668cdb3f647fb8e728197032c713416d8baa116c30240cb9af63a74002816d015202b40658ed88c6700841888345007a401402f40cb9cb206dc0898049006609240b786790cf63fa43128fcd0cbe18e46e780cb000600f47278df91de505b672c8ed9000a3a746bd866d02b205b40db8113009200cc124816f0cf219ec7f490090c4a3f3432f86390c660dcc6e780cb000600f46e38e4f00be042419e83a908da0f347794dcfa076371a0b6ced9036e044c124816f0cf23f4c0b68ff71be119b66bd8e9d0cda0012335c1b7009200cc33c8fe90c4a19ac31c803b00823f9c1b9802500420bbc2608dcf1ea63752704c5270a3d36667d282928cdb06dc089866d1c1209240b786790c4a3f6401d8df100423662336c1b71cb219b41138ed89b333fdc6cc503f8aba180281ec48d096d40ee06e8e4ea073148c81bc54f0a3937ae07380ef1bd540d60e4857b040d396607880e71cb140ce26a8302a063160c2fb502b811e0f3280dc0fd0515406629685f68197092407880caa02f071c07e90229d9b124c28f4e1f854e0bda002c0051d99383e084805f0c5e196a002c0051d6d380e15b82e28ca3008406e865083e3123428f41458a46147a002ce271d3a044c0d88005031a393c06e8df71af500167138dc71c9e3a740028d7b02b6380c07380a31ce607c403d807901563bcc77a814500760104012830f1dbe387c7744145814601240d88033028907c60ad80e71c1e405c0f84e0f82b6383c80bc18900cd4056158840320230e5c1804df7804202546fb500f8ace13f2801c6f30e0a11c2782c0210075183e7ba860e9c170e2c1e647678afe17da334c0ab06be01a20f8c0a30156044c01981af009205ac33481f10cf23fa426085670c4a3f4c31c803b00820dcc001802505de0f3c1ae8e0b1e0a1d9c3995001849e3ac63428762828b188431386290c6e051432f8611051a3ac27fcc53106cd383e07380a3022600cc0d7804902d619a47fc86791fd2130470786251fa618e405880410e660dcc17783f1060e3c527fec11902753fe60d7804902d607c433c8fe90c4a18e41d280409fe718dc8084fe58d3a169a7e2cfc50515199e10b8262828b044c3338675028a05bc111824705153f8e1258f429fc3189401f4fdd87323d4a701c09f035e062c7014fdb851617547e2c1d50c013e262ea86009f0f1acc2f941f1835e07c40b54f738daa0eda7b4c5270bed3d3e25a82e29e7f1bc43a44f298de6106a758c10b074e07ca744c61d0b4d387e25a8e1985620b8a701c10f004605ac80b803a9bf30e8c0844df780ba3fe40b54de38be61acc14a42b7856e0ad42da477181e618da3b7c28b03aa1db62ea845b0c011dae3b4870d08e11d9e1f88306847708ec2d682428ecb3f7417c4761808a3f8a3afc0971fc91d5e01c8f728e9f0df47f047478142406a39ec3791f891cce074900e8e630ddc80a472f808a4062334c1b70cd100fe017803e807700bc01d403d805e00f2020c02f0081143e2f6850e8a1717b428545098bda142220fc5ef083d106e2f7841a894b16e425240cb808e032a0a2c03302890186022806082d701240b540cd808e033217cc03505f10176022805c863f012c18f42f7806a0bda17dc03505f5033e02380ce828f00cc0a340bd806202f205fc031017d02ee01880ba863b012c18e405f808a017a031c04500c50fbe2dd83ee87db16ec1f6416f809205ba190c04b064109362f8824c884317bc210441d8bde1072129c5f104a509462f88250849f17c412743eb8b760faa253c5b9094d12862dc84a0894716e425147218eae1d1a38ac7570e411bbe3ab86ee8d1f1d5c347470f8eae1c52364c7670ec919fe3b3867e8ca71d9c329460d8e9e183231bc75f0c6d1ad63af86c88d671ad4359469d8d6a1a72341c6b50d0519ce35a86728caf1ad432b470d8e1e1c3237dc70f0df51bc638786f08dcf1c3c37346558e1e1952396c73d0e591c8e39e87228da71cf436947178e7a1c5a309c7710c251c9e3b887268e3b1dc438e46a78d4e1cca381c6a70e051b7635386dc8e031c0439846658e02199232fc72f0cbd182e3b0860a8d6f1d8435b46638ec2198a2f9c76f0be51da63b685f28ecb1d942f947638ec617ca3a6c76b0be51d2e3b485f28b4f1d342d347498e96169a3a1c7490b4d184e3a185a68027184c009460f8c1e004a306c60d0025182e30580128ca3027401786509adb00dc7f94d4f8bde)) (q (ReplayFast.packedGroup 6 0x6c2b384f70aea0b8c1b580428f43020c03a879d8af20f423cbc04d1b9601d40288ebb031a3b4481a86008efb020400c814c85db0fc4041807f08d6013c3e7877d0f9a059606484491c55015e3bf85f100a6013c2e585eb00ae10e4223816302ca1f3c3e487c50f2e16ec175c3ad0ed505962f58163010601d4029804d003601441e682df22561e2443988551056016c1d48dbb1ba2059c166914c82c7020c03a8053009a006c0b182e306d20dbc2bf83d082c7020c03a8053009a14c427b90fc80b320ec2dd85f110b20b2c87740578efe172410885f1009a006c02885f508820b7c3de883b0f9e1e3443988590596016c2dd83d722ae36dc0b388aa8087006c16f80510032010c432882309ee218442e813b0f42059c3ef404387e2020c03a804d0086006c0288019009e0c041e682df00ae1e1c426805b09ee20fc09d879d05a204ac6d3405785960ea47178e0d1d7e3c1c6e880ef016200c40b1816505d60bb402c80571f951e5e1f880830102006c00c87c90f8a1f5c27b84f50fa20b940a687970fa60c243e182d102820bc475347bd888217c43de87c90f8a16ec1eb87690dce0fac16587c28f7b17d42f88053009a01443f087bd0b5e147c7b4878910f61f9602d81671b691f8622085f11ed221523dec04f00a610f422385f1009a01447b4878900b61ef42dc8cd310ee059c0f8887a8f7b1da43868471075220aa3bfd1470ffe1ef43bf87e70fc243943f2912b8be23da62dd8e638ed2367e37390988fbf0b3c0958e628eff1f7c3bf4cdda16a11ca3f5c3cd05be0ea41658ee08fbf032420887eb082e17c4041807f009e11ac3f28d4f08921bec66e87688f7b44ac3bf80c90f7a014c026801b00a2013c3f08f6908861f7c02d8d9b02ce1fcc0f887ed05ca367a7b4c77f01923da43de512ba25e1f9a81bc44322553da60268051009e38746ce816700b61fcc7b487de90c340dc430515d8a72181a8adc523206d456616884a09b3f0b446cf515780a601440f8851f114e120c16891558e92454e37383eaa2a31b9c3a4514f8a5617da8a6c87b03e221da8a5c2d107d5452624284c6a28f17c48a2c5b722871b248a0c7530bcd44fe249855b0a4144f60b38ebca277441c29c913984ca180a89bc5c3226b17c4894512b8a5a44aa886c04d00a214cc8865133809a01440fe9118a26317d40d3512f887e449a896c3810c7f1524380863e8fdf170c2df87ee99b3059c66c512b80a601341e1836ca25316dc2f1512780a6013c22c8438a0cb16dc3b4874b0dce4192892c31b0835448e1ec83eca243121c0b3831b0a1d447e26685b4a23b1d3430c856a99b317c4028804f04a63364758511b8a5217da88cc52f034d445e0b382530a161a6639686988e771cec3a651158e9a1c5c25051138e5a142a887c1a70102443a888c04d034e443e03a820aa21b04e40d45061a0c2142a885c74d0c3215ba872c053009e439281bc05300a240da884c4870945441e2f890dca20b0a4c881c6ad0eaa179a880c6950d1943fe30e875ca003032480050fd87a20db287dc053009e0f8c21d50f9804200f4802872ea1ef186c1f650f5810201d410350f38c321d32878d06b0e9543be83f83eaa1db153c2c550eb8b6e17843a990e98e261b242cd84a2a1cf016c6e450e587c6118421e50e3839604740a750e1838a435a4f0c9ef13c20b344e750df8b2a16841fe50dd82ce436e3b186850499436609181250b69435e08a814ea1ab02c47e850d388824252868c04b06fe18da867c0f9219b096406a50cb87320c1a864c58507160f3a863c1c30336431608b817ea187121c25250c1a1660244027826290b7430441082cf10b5430616882cb107942fe2db8ff19fe23cba85ec1e91e9542ee2b68df18c321d626eecdf105ed37662908527066508ce1cc8600845708ac2cc82328ceb19d46ee83811bb142e620c831c8ceb0dd433a50b7838e0a2a02ed00500b942d63868768a16701440e68090a16307440a650af8c16188a7e8c0311fa142b624a90ab8bb616d2854c4bd0a6214cc03650a7835e043c0c5816aa14b15a40f950a3880642861cb8306a11b0e448464fd581d23f5405f509f81f209640e6828a841b419c2384205841a01ec102509d8e2e426e24284a2a1330f5c1f650978ba213dc2f5509587c610da849c6530e0d42462f9869d04a1423e29185f6a11b0ae4181508b8e1e1caa844c74d0c3215ca843c0ab00d542161aa908385660b7a840c5b1097941fe3738768a0fb1b8438984a10b420faa83dc6e307d541e63a6872d0a1d41de2ee823ea0eb05e41315073891a1462838c441065610d2837c70708e10f4e1e985e0a0db124400f506b8dc60fb2834c7530bc1419e38387090dc241963aa83ed0b2e1782831c491091e007a830c7270ec5417e2ca85e0a0bb16ac21a505b887e17da82cc4431ed140760fb901ca0af156404850559fea0a52829c1d50ac9414629285f6a09f05e428d504d8be6164c2f0504b82f2412610b825ca08f073c822c1170301410e2f087550e554106023804501c3040c070503b9a9e40ce37b90098eaa17827f3c38d079202427e0c3d90841002e01986c30d7e3f0431d800b028d3f3602583810c6d3bde220843a9db30ac41804eb78992396639187429c4f0cdc19d82b31ec9383e24985189bf302641a1802900c137de012830d05f2) (ReplayFast.packedGroup 6 0x1e8c3d687a905e20b3c76e4cd3807235e40ad8eca991700dc41688271072210441e85c50b760f5c0a084850fba0a041208801041e17c43a2906e98f3172c2f5808900ee00dc74f83d1079a2d1e2bf8f9e91a31f3483748c78b8a3cfc7d848c387ae3ec423886eb0e0922de27987ac9167180477c879d811201dc3ce48a1806e09ec11d40078c4e1b0418782f7000e00f2005c1b1001503c607780f11f4d226e7d28294828f06fc0a34893876e3f8436c488986ea0cfc18e82d70d721b32442cf6d060521b61cc830290cf124c290486586aa2186159833290b3175c301460d804e06ec087818f0c1a19e40b54857836a026431d485582420532428c3e5109b0b042da483f88623d6241dd0550bcd1ffe1e284808fdf103c3f747fb872a144c16083348fdf16fc2e085c30b7a2b7464587ef18f21164302860104ca0a0429c855b168e323c21f85b70b32164c2ca85f30ec61a74393824f0a12030c18a84388fdf16fc2e08c8b0b862b742cc85970b6e1ffc132828705120a045a387fb088e1fba417c4930b32165c707851b062a058420d8f9704991fbe3f78b468ff7224c44885bd0c0214e42b0855b0122323c2cc85930b2a4374537882f185a14d43fd482f8b26165418d88118e9a1cb428447ef8fde093c405c69b0df610723ffc5c10b2a165c2de85990b8616fc645889311222b742db86050c06111c22f845d0a72158c2ad80910ffe2d1c10d841701ae097a37cc72d0df11ffe6478f47185a1fec29a8a6f0fde445a3fdc3c5191e105c3f7911714de01947138f668fdf03244a847ed8ea61c4c25047eb8bde08440648f928fcf15543f0c5d30c011f7e2ee85b48fb70b3c3ebc48709411f4e2eb827b0c091f461f18435211a102a3e7c2cd09411f36167907c8f8b0cac1b747bfa10612da3ddc53b091214223d9c12b03c606623d7c05300a23b323d5cee71b060c3477840d18086443406847999abe3a641868e9a81a3010c06887990b9603423ccd13309fa17aa3cac71b0ce6057a068c0432266034488684fa8eff3a1474e85071d4919460a0853b1d4903460408019029a010c89980d10ff61edc32888c681a3010c8998053009a01443bf80d10f3207c4294851f0f56069c0d4851d0906075c09385390ada1e5425147998f5e020c04087b30aca14ec78040d18fde010c89980830102014c02880d11d7a3bd42f087530e261e642b288c30a0e3c023ccc053009a01440f885290a3e22dc0d48483024e128a068c0810032053402191330106194406887990ac903460408019029a19440688f008f330344029804d00a207c429487ed034e06a40eb81270ada426c3cac70f0e71034602980510a7214ec06887f28eff020400c814d11921ffc3dd865182823a8a068c5290a39010e021865110261f6c2e1877f04ca17842e185b700a2013c3a987510d161b242f7859f0bda340c66a8cdb045a06dc08980ef016203423bfc0430efe20443ed87bf010201d400c87950f311e5e0dd8fd08f2b07940a682070f1b37ec74682271d8d1dfe0218651102616dc3ed8f2f0ea61b242f6915b101911d622384748efb3af46e6818d1da5194602187bf0fb600643be84130b9617ac328880b0efe194440587bf0106020403a805300a220443cc82070f1a07940a08e9103e23a0c40685650a0e3a523c6c80910221efc040807500321e64103813b03ca04ac0a08e5c8eff13dc404813b0f3204ac0a08e5e8ca3201c3df8083010201d400c84f509e61e644018811040e0f44404813b03ca04ac1d78e688087010c20980430efe451c3ec87950ca2110c3c6912711451e363ec87950422032482c8cd911991946026804f10ce016c89788a301923672021d14700861f643bf82110be222042dd86510f8a1e343cb88cd11a222cc041807507a201443c583af10a11f2e2e384891e851e5e02980510a4e147c24184931e86171c464478da28e010c328877f11021f143ec821100a601443c681f1119a059c1f686df0f2e1a14244824d11920994348c5d30d211e5e0b385bb042217c437286df0e5a1a143098797049a1f262de91388f1b1eec42888810fb2006c00c88bf05c604ec167878c8f2f14e40b387970a151f16029804f07aa0f6477b88a28ca3451c02186508f7b12e42d882208f4306446da479789121554464478d825639ba3c5c1671d71194643388811166020c03a801b0fd62142176c4710e0e346c36440598256129a021c04300b210443c5405985da010c3288411010601fc027888508d60162328c04d003643942e587cb10d617ac417816310ae016c16582df1b85058e220816285db010c041807500a6013400d804f088e0bb487284390f9622243c5886b08820b7c1e68857105e016c16583a91ba10bb602185cb0ca20bb4208877d00a6013c0288005083201346ce85eb088e006c3e5878b111e016c0f8885705c6149c30087a106d51946176865108221f2a328c051009e059c208878b01923872176c4111109059624285b91e85015e07386508087172c1f8808300fe015c235804f00861e24439816510d901660648e2a80871dfc02b82ed0bd60fc4041807f08d60844029804d07ae1e5c021878d1136032402c86050c02058c13287a10bea093c1b58697058a41ea021c5bb07e2020c03f846b0be2112441b86010a72010c45083af2239010e3d08053009a))) (q (q (ReplayFast.packedGroup 6 0x894171887d09e20f443d38e9f0453056473a4225861a0c3c0448077007208941e8885e844b00e401b87a710be3a642c28886841b08340d08039082a35e471783a2841b04c401c80371d363bbc43e8c8b0f4d02ee06e80ba818313140df863b0d7e0bec00882af055a030411482250bc2184c3a840098d821afc7ba863b001202f2098c46d041a00e46bc81311f020684098820d1aa6022403b8d7d07a236042c28d73014600dc6af879d1b0613141c282f30ace3504074802d0bce1dec31f48b5891612e244fc0371abd1d7e2818501091612f2276c0470ebd13a627685a909d1222e0748e10841b08340d0841490f33b941868eee83e70cf401c8037005a0c340128e9b1c02393476581bf013a03a401d86210c4618a47e6862f0c223ba40f983510206017c6e2485f9dd61ee61868ee0841b04c401b801707460c341068e9f1ca23b8477d809d05c621f424f8e750046217a106c30d011201dc01b83d1079a08343dc858510f221f474c888782b63b2243ec0171e9d21e666c8cda8f7300dc7518ee502b60d648188ed2841b04c40d087b9041a1e8a005c00b001a0bea1d1c3f1011201dc01c8eeb1c0239341e883cd013a0e8c71280b10e663dd431383b1007600840128dc506ba3b721d8c039006e3a6c66985851ddd0e8e3da808900ee0f341e8803908821d9c7774131807200dc00b83b1074635e474d8e2f1dde0b8c24f84b5191639c40118fd9021a04c2434c3f1082902ee022802100be18c431686251fa618dc01d813f0175218e2d2859907f9217e08681591fb204c631186630261090e27885d904851dd6195851887b7089c0de8fd487470e8c1d781a1061e0c2c3ba88cf0bce1d4c3ad86e10e1a217c43e8f7f07d611cc1ee83db07b2227c431889108c23512431c0e9017a192c36282fb0982140242fc30f1b011dd61878d8106160c3c3ba8d7690370aac18e4775861e0e8c1d483b1034200dc20a83f11abe35fc6a0877505e611843da8d4d0fd303bc86a47b5810a035a3bac04500961dd469983551af50bce0df81b11b0615ec6b941a183421ed46fb82f30fd2021c03b8039006e005c40d8d791d3638bc17184f71b76082c669481b810e01dc01b8017061e0c2c6af8d7705c613dc6dd84b50416340a3f4c039002e1044443881b09ea13dc3f4481b8f4e206c0438077007222b410581ed1ae60c3c76547e991520b8c17887499c5e35e2179ccd50fba37dc208882d0b92209c1eb85bb1b3e1dcc0d08039006e00b400b879b0fd213d427b8841107a0b8c0a084851d36357c6fa8cf71d320bcc05080b70e92009410990af00791fa63da8df719aa1f743cd8411105a172441383d70b7620546cf85e90342021c03b8039006e082c42481ed1d1a37ec7688d070fd20894113874909fa3b1c24185ff09dd20067d183ee8f6b1ed46fb47c7804a00f416c86b70c451ed63e388a10f6a068427b884910720eb441085310822022404280370fd23a843eacf9f08d51f1e3da84f709e6068420887c70faa21c41d7887c8fab068446283af1cdd1f1e0d083111cb91ed60d088011d06005c1718089010a00e420887c709ea1ed4424887d117622441d482cf07ae218c1f686e50e2e01643ea85350bee11042358d89061e3c223e3c4110f8e20f445a888b1cd221d23e3c41110021f1c4138849105a210474a83d707da1e6c3e086e5025642723e3c41103422004741801705c600e400a885f10f221a443e82f11d2a1e8c09d87c7025639ec1888d5a90bf06841d482cf07de1b9436f87170dd6217c446c4850941217e44688c110bd3a560fe82a291830f5c7d882cf03420e7c044808509421f6c86f88c1061e3e142358d889d0720e443888a5115a104416784f51cdf221c45483d71f623e341f54801802e06841718801107221c44528411059e221c1eb83eb0dca1b7c38b86eb0942437c1878d76900317a401c8037075e209c41e84110b7620b484c86e50dc61c5c80788010946120c24384ef0ab6210a400c1271ede20042f8874a918b23144488e6987ae3ec47c690989cbb068401c830b1af11ed627a87b49c5f0c3c1888edc8fd31fa46dd87a69c3b17442f54e0d861e3bb26fbc5cb0bd5374629985f69b7713dc3dac79b075e1ed266ac5d111651fde0f682988fd313cc27b8cd50fd20ebc3fb8141118936de1538df699ab13cc66a47e98fd205044544da786b217da6cec2651f31340e6ac81571ae5336e01b8d5f1d1a057472f4cd982b605647334cd58fba05044204c798a6604e445bd081044122ce01b87e3842a09020d0c5cb082217ac0d088b2848700e401b848b09d50686044808508d6172c03b8039002e17ac63c824307a23bac0d087e305c622dc3d282f10f351f8e6be80391dd63b84186879a834335f401c8eeb1c0a021c03b802d002e056c0ac8ecf1cea081c0cd81a10312068c75c8dc90bee06dc01080950882109421382df1de638a4770837d068603bc3b04243811202142358c790b9617ac03b8039002e005427a84f705c633543f1813b0a5e17dc2208425079a01a47798eeb1afa3b846e4837d0556090c04a8df68fc7005c1718c8b0486210443c88b5059e35dc0ac8e6e8487005c17181410fc6090a645c0391af2056473847e3898a1f8a121c0371916090c3ee47e3807200dc3d582f10bfe090c3f14cd5802e0b8c01c87a50f36) (ReplayFast.packedGroup 6 0x994070829700aa075c0d350dd87120e542c550d585a21fb2864c2810bae181283fd07f07dd430e15c8391066936266c48604a16b0f7c7a150af8bda121c852cf6b094542762f684871021424e2ea85b4a10f17342774ed183da3b421e9c3d308e5420e1338ec4909f002c427481580162052840c00b10853e5e7cb8252a0f717042f150798386061a839c3af0ad541561f2801ea00f401c2f0504381863f02807c7270e6940261409008a01740742c550098bae18227f0c5d3091613ba7eac6e70e313f4e37c84209fa3174c27747bb8b7e410c3dd4f95858a12f2793cf271f2a42627d3c48522293e8e39b856a9f27122475f4f8d815a082a768cecf1c8e11bc7684f878b9605ba7c0c3d91f823e541f54f67814e3fca382c6f30e093d3e7c382969e7f12247f24f0985e2131a77ac7210e56143a771c2cf1efd3b3618084ee9d8f040c762d0551e5d3afe2f690789d7b040c3bb478380161e0a75dc00b104d39a62dc8e689d6b040c06f4ea78b824022741c10308ee424c06f4e7b8b961812737c103178539a62f6848720f1224e05088928c1b011430640078142001a444c2a91111215e02288569cbb029c852474f81421d3a112c39f0449217e294885e855f009c15747c588821f126fdc0ad21913766056900a8e7b029439e488386ea220a6cfc0fb0d811cbe04a872e8d471494839442f81f610ba28ac5150d451a060e586809b1f0eb42384d898b5a09726adc61b0bc9351627985ea9a2f3ce40ca4d11843608f2681c27b10b1336e095909a838b07140a94cd3822a0542645c48d0a4a12e2467cdd90a3523162b98df10bcd230610b825e91770e540e785170ac922c62309094915b3bd478085071d7922a616890c2844b0c3c11248a584c6066c7be489f85a20b3c4e6405d8042017244cc0fb01a9225604d837b0ec1224624b801e910f0ac434f488385520cfc18e486d89aa21b243cc4b50276067c0f985f706b20f2a02ec09500ba00ea43acd17051521c629384990652146242fc17903491fb62df84850fda17820a3c4c5028d1ed62988f348ef30f641f54777a16a11da360c43101ad1916022804b1b6118561f485b487630a6423b870d0d610e8e7e980bc86c303dc1fb80bc85e707a414c42259e160c4478c420d87ae170436085e0826311041b640c1837e06dc762402d8ab613ba005c089018201dc17983d1001608340988039006e00b46bc8d5f1a8235dc1c18d8101ee0fdc153879d0b0a1eac6b984c505f61b141128d330cd21d9a179c00b041a00e46bc8d77061635f2112c0450362026432040c18182002c6a940c1818211b4005820d026200e40768d791aee0e0c6c0830b1afa11fc1b082f3044a34ca179c635011201dc0168045012e00a432082f3037a06dc1e78d751ad60cf402f80dd219e35321b0c0391af235041fb83830f6908962fb808900ee0d8411283ce8183227c005c039006e002c74d83a30c2a03040f9c47f0bed0306060800b00723932060c0890c2a01dc1e88567079a0304012800b041a04c401c802d013a03b443c83b10f3a161401d8ef103e618841c381bf0ef218da30ac0c10622002c01c8eea874703040128311001608340988089010e01dc01c802d002a217c43c8e010afe0e8c07b83cf1dd2393419e85350a4e0d841bf809d0302371475a81b70ec206341038eca855f064403040c18016083401c8edc80171854187830d02620e0c106808900ee00e401b802d1bfe03dc1fb885f10f23a6406083d10f3a16143d58ec9098a027c0ad800b055d030601b8e991a2634441fb80f7070600b41e18e4b081e104c04e88910eee191444a80c10bce37c42b8464b8e06192a30ac8710c2a0c3c186820d0262022403b8039006e217c6ff8e99079e19142c28ec890e30c3c106808900ee00e420783cd10bd1856106803910f10eee30a83ba90a7059c79547a78c36179a05dc09d017508363d3820c8f6b1c0c22947a7826200e400b82df08860d6422083530f6a214c3d38eeb1dd2389420c889908de3932429c01705be11043da835306b2110c6be8d7b1a9a106444c846f1aa51e9e00b82df08821ed41a983590262111c01c830f1c0a3bcc7148efb07ee106443e822111061dee2d985ad08151b0630d83ea817702c405d4645870600b407b83f70eee0abe04f815b036218dc7e88621000600ea112c2ad210d04c60988225055e11f46bf42af844a35fc0988225055e11e4322830b041a35da322c2251af918fe6c783431a710f6e42d8853059a21d2157c225007235e2112c131055e08921d1c08900ee15fc1a783ce855f0c3418882c500720abc23e8eec855f00e442f4225826200e4112847d08f208347178ee0848739441878e4c844b00e4776830f1df211fc771820d802e0b8c32282de826304c40d088b1041a089445485bf0bc21d4c37082af061a090a157cd81026206844588225115216fc2f087530dc2083401b8d5f098a360c3ce8d7d0616090e1f78870844b083409881a10ef2022403b8039006e00b400b822504860abc44f8d7f1a82105417183f10bb2354c27884ab07a222b42778d7d07660ddc1ed85ff1ae90abe098820d0486089404480771aee0c2c6be83d109e222941678870855b14bc2fb42439b0208960d0808900ee00e400b830f044a21e477d83d1082a090c1714225861e022403b8037002e)) (q (ReplayFast.packedGroup 6 0x2b6c165820ca59b104c57e49a19ffe2682965c1e9052d415e2ab9056a59309fc13e8090a58f116424052c5820611ca961c1ab035207d40c352c18a361a0427744e389c616d295fc489177935d674b81591ae942b6202866c8d4b12443525095842a42b22a9c5530386162a0c9c1670325115622a9094a57b153428d4e618d92111c83746a58a561a923d0ceaf0f423982959c05325654abe07e825ea24f14ac9579126a56b023c95a41c38386072428d52bb8f7e1a8a95cc1c302fd4ade0b3824ca41f01e49074fc781163f1a95ac07d040549f663d927d19214ace159801ea5630ce424792af856612f2353c34109d91a9600e91268a8f27b40a08c5a84e309c42a386a70d494ab60fe81aaa5570afc19952a999b2277a953c1d1029d4a961cb8302a547059c54352a187ee1fa23efc2150fbd4a7e19383668487090c6a95181a4de460462b529d898a36da94dd2950b694a36158929499b34a346ac8cd91cbd4a5610c801ea51b4a549464e8f871a0f326f9ce8f07ee37ca94cc1d3029d4a5e1d4847698ef0fac3bc83d718ed4a560ae81571abd4a4e6c08ed32523056c751528f827206aa2eec5dd04814a367468cd91ae54a2e27985cd09d54a261d590889a1334248445287875e46ac5e4528587ce0cd2941c2cf247539e62ec84e69ce7398473c85071ce54a061588304a1830f041e490c0a4ff121c284527d863630ba93dc2810d21176e2ed84e6972f0f641eb8b96a4eb0b4493a527988b61f9a90fc487243d3c2629d8f08a3d747ac3b15239a472066293bcfc3213549d61678bd4a4e30b449385273850615643015271859e2f22937c3d907be314a936c53b215d0f161e283bf012149ae37c8f32a4d316dc83d52679f160a8a20fc5090df2107a8d7c5ed235d49962ec85b5112312544485197a32e007a931c01d0275498622391d4a4bf049c90d525d862a106a8b6d16d0e2146361f2849523193fc62db8ff0a4b7140c275525983d2185a92bc5550fce162480b85868c5b1ad431652558b3a43dc2f350af8b721b243b190af0e6e1c9c2b6818b2479494e37083ec9fe317b47f852518b72450a8b1c5cd22c5493e16882cf17a522a67ea88a8a49b1b9c3bc524b85a20b3c5e54f299e521c42924c71b0e261acc39b829323fe15b2923ce7b245611aa807d00f247949162e89162a4870eb43bb524183da15b291fc127044148f6243850aa47717b47b587d6a4731a0c38d4a738bde17b45395021a04215ca91bd211052548d60f490bd0d92099439b919d1f31326e2f785ed193523461d788d0a4671f347d151138e9a121c889523183da2a22917c4890b8e14ec916c141099148ae7cc839b1cf50c8e2318323087148a61c9846aa44f0e54426833a9f833f04912c6f90a11488e00e83e8a4430a0c7cc81cf20910d1e18d8346a3870b448e1521f8b923d0a8d0c2d1234148763798710a43716e4857521985a21de490bcfd5094d48561689188a35b00748d6521383a62152908c6190d5d40ee2e0903aa41f02341e6520d83c63c8a905c539088e457a904c3e51e91481e1d69088a40b17b48a2456f8ade480e39f8470a21707a488552018ba6180a885d10b1e9647fe29c8d9ca3fb07a40f289baa3f709948fcc161209147de0f68a3ea3eb0f9484951f3801621226f8cdf10ae5442e0f4910aa2d345a42f951f187260cda8f7c1e50ad923161d681e51189410e18a9042a3db07a439d51eb8de6107239fc70d0e7d47a61d683a917c5479e22391e584ca39ea8f1c31b1e66107c2d091e1888e142429c915ea3bf07a42b647358e3a1cd28edc1e923b5477608a84eaa3b707944e051d987260cd28ebc2cb1efd475629c86009f233e4479951d3888e18128e8c3d923a1473e16583a9239d474616583a90636473e1f583470da61b928e6c3d908393e0618d8f80a397007416f51c98b2e43ba855c48b215531562f785ed18a92b3e2e185bf159d471e0f28192a38b078c14951c387ae43ba8d6c3e92359400e6a784492005470619b91bf87260e548af51bd891214ec28551bb80fa11aa8dcc08f00fa081a8dbc277053d46d62f785ed19492e8e2f785ed174541363ae904ca3670dbc05583d08a2b097428a85b4a36309dc30251af8ec61bcc79951ad843a12442da468980621a228d5c3ad07522ff28d4c31b1891469e27584e7234b0e6418051a38dc61ce28d0c5ef22e5467e36486ab0531467629c856ca337040c0f18e46a3330f7c20d51978bb6465624b85b4a327098c12f81cd030146461d48470a31f14ac24584f1096d46362ec85b4a31731645338cdb13d94536295914c8c2f185c2f05189a2a61f5a8c3c3d70fb70b3c3ed9153a2a61c628c2c0d704c5460e1ec918187ae31ea8bfc2d11f011b0e38086c2a2fb0534277517b85a20b3c5e85139a2720cda8bcc265052945de16890eea2df0b3c1f54389871245ba8bac70f0d5945ce1ec90eea2e30b4483e516f87860cda2e7c5cf0b6945b61eb8612a0db41b425c516b8bb609028b4c6b31ffd459e21985b4a1df16ec8775165878612028b1c4f50bd5458608180e1031a0a5a8afc5cb0c01204629c8810a2af171c2dc85e2909b0afc426514d89ee161a8a3c5eb09ea302a89cc08f00fa080c86e41979e72065a893c2df0979445e0818de2a22b075c0d250fd82ae0a4a02ac6570d66040c131825d0186) (ReplayFast.packedGroup 6 0x4dfe07581b30c6d06e602481b90c75447e15b801e807f028401f44d389a6447a9bec5330ebd4dee048905702de0e342c54b518bda2d429bcc211220d4dde20284010b692d462f785f116a14dd622e816ea1f3025487c43b9867e0ee2069c0d311814dce00882f69cef39dc75181591b014dc613180f904b94dae187830b1b150d669b583589f67040c7d9536b891615542e9936b09c90d6624585550ba60d64272536f8422099c883480d8be217b44065225875a11da6cdc16700a60134028804f00b636e46cd831b01922032402c5ef0be220122c4c31b244a106a1acc075231e14ac2c385891c160d64818536d810201fc1458690a6d7020c00d85550eda0c029b4c5290f5d42762dc909c90cf014c0288866a6cf16b42d884e4a6cb016c1a453638d0a3caa88cc04d00a244629b0c5f10206467a062c0c5018e3f2a9afcd5d0a0e35a29aec0dd0211199e028804f0ccd4cee2e98493267541b6298906ca6b716b411053598a6212da8cac5d323294d5e1f3933ea6ab014402981f090bf05e442f935383524d4605480689f1311847c4534f8b6e1cea899d3491edd404e16887d6a00b40143974725a266010a30ec61d0e49060e80981829feb3fd47da4fc39f8612829a6c0fd2165001e0508006a0ff119c0b74fd3a0fe294a286c41f063614342d08fd2883f0c6c20f4e798a0639e29a5c5290926146a9a4c17902fa04ea916c5c72459453627b852b229a4c9c2c4451584b610bc28a534789264d162ad851aa22b099c795829302c244529a1c267268317c47a5414d83ae41fa08fc1d11f76053408f8220a67f3bdc44c8434a0d341f4834533d8b6a13bc11bc121046d4cee2ad84e4a67314e468153378a063c3a11bc1d1046e053299ac4030cf94cce10c8220a66314cc09c88b4a4af1554278852b24ae161a997c55b22bd4cb62ea84690c094cae1cd83931c1d4abe07d92aea653174c2ad84e6a59f05049674ded81de039c0798dec9a8700bc6a14e8192fa07b45354d43806200d46a14e7f81de039c69e4e7d9d0239fc1bd8e7c9d030ddc1c28e8080e700bc04f81af00e54c9e8af90171f314c9621f80d69e530f6424382d109420c6c7944f8f9efe0f5c7c7512587be44928b3d16704c50986294817904c209742d88d9f0a3d37762498ddca64714c425f53218a9a383a98fc5650736181298ec1cf030d4c6e2e3814121d14c661c583069fdb3cac1338fec9da739dc76981571d454c5e9648604a62b16ec364530180464c02989c02300791a1e32f868685df00d41778636a62302c405e530fa1b205fa986c39308622182985c41708a14c261c98860a60f436435053058bbe140a981c1b31f914c060ae803aa5ff0aac1be82f8a5fb008401e52fb8b86170455852f980f202341e752f78a5e14b4531805b17a94bd6108824ea5e701240238d9aa5e303741c8c02700bd072e24584f30971047608e81cb02990c261c882b906114bbe1c3837b08e14b7629292dc8c1f14bc0d240f5846203d4018860ea5db0cac77b52eb887e116421b41d383a6054a239c44908e50ee61ba83b8a5d3175c10a827b047d43ae2dc90eb0b2a164c85240f5845a08c407a80bca5cf1754300846125cb0e4c1994e599cb2131a86ed0dd0aa21462971c27905354b86132813d047947961988434a0ff121c38b872d20fe128a889c6c919ba1aac22391e5052905a62dc911280c70aac1be8035009603bc32086390da23fa4317831d02d2032403144098812101c86c52df824205420c1c37d05560bda092c18302fe049428c52dd891a146a96dc54f0b114b662a7851aa4670ebc91946c78dc21b1a8e9c26523a54b5e2498f74828f0e140868146a5ab002c41652d38a2e0cd2968c0c91a9d4b3e108822ca58f0f5c1fe52bd861a3c3a945c5d500720f8c230840aa1ef43dc2f051d787ee000a896c5bf225143a61088267045941fe91e812702c2069241cc00b1071413e2458039006e4a2a811c4250a313dd6294904e9cbb0cdc29683891c4d37c60da8e5c9bbb148c95e432388820c8a157c099055d1f1629387c488ab10fc22a47cb8bda1f2a05dc03101751d96025912c81e3039c0784009806200221b5c5cd1a890da61b585f506d1051e2628765028d001e18880250079000e003830f1eea1ccc00880031bb91fa602387e89bd716ec83f4d5b8b7243a20fac1fb03ea0242571cd5b07d91fce21f92c683ab172c30081d51cf51fc62e985630c05186e6f885e08bcb07b47a543bf8bca1fcc3f88ae30c360efc55d461b82da1db413f827d071e4b3404843bf95c6104c57e85e515b6170423e8ad1204637ac1df8ac70bc2186c8eb50238b821fcc3f8902304fe09f42f083c50ea62b1c37091d69bd71fcc3f88deb25924b3605682a29bd70a6c6f58606a047174c30186050536158c22f902295c7104c57e8ae3154d495e3f385550d2213c480b85889ff3495c3484ae38bca0e7c23f840f15a22aec56d85c10bc21d4c3ac86e10c32475c56383c315f63cb47b18a2a8bcb4b343b68adb15c6120422c85e495c74b343b68adb087e179657183df15a22aec7fc87530826179457e52cda59a4b3c0b68adb0b822b4455d83d720d23fe637086f525a21204223845915c61de420d82c505960b3c18a8ac71ff22bc2968c44307d60b2c56352cf8bfe12042218abb0826103c5688ac715fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1642c5826511ea07f4474915f088e256c383891b232224da48dc91b0d56256c8e288f522be111c38385352852075c0f6896d0b160e7c238542992361aac149539586c601a283ad39502f214a483a93710bee10ac06b4e7f811a0cca6f4c3c90b1505ae5c089310206301a089c113036e05aa6efc5f1225903be07380ef1bd1222e44580e701de3792445c88b1bbd34ee73f8d4701d234ea0bbc529093605dc28d502f82f240ba11ec6811f7e08f2969c39525a51dc602387709ee70dd40528feb1ee530f607c825701a930865e78c21059e30f2a13c079011a0f42a12cf131d82141c78654238b5616a421b85f50a350cbe19793d29ecf0dec7b34457887e115c21c542181aa0364042844126ae4a52935c049035e18ea2c7c0ad07a10db622183c30b1e0db4054926aa473078c0959238a83f16b42d884e6a4d7019c1b646c787be032493543139efe1b1c189541d8bae1164302541b888e3d1aa0cd3bb09dd505e2808c8a9f4b3e9414a5415859e4552a09c10301921a4aa08c0c927ed503e2dc83709b33099c6cc931aa81b099c44dc89b2635502e2a7915ea8134fdc880d1012635501e2dc923aa78b0f649e2469384ce1a4c9fb42338baa0ac41198302a80b0eb42b95403888e4b128e6c55b1c1d1c168e6870525891e9e3d3916ea8030ebc75e53ff84ce4ff606483d91017202c97a4687814607bc343810a9e0b025478253fb812e01829fcc8e70206270a9fbc26725e94fd61658deaa7e7040c66e53cb81f23f12737ccbb1cde25d29dac54f1f1127962d685b321b108ce23382328877279421d413f81ce04fa9c0c49327954d7607480be86b313c41ac5357864e4d5a039c04900e54bc604b92f0a1bb148c86e481b86fa206a994c33f2701387e1bb8e1ea64314d47cf5311833a3ea297ec49326514bce04a92fc8c1f07f430752d98a464b62956c52f25591ffe22187fea07b149481e507f8baa41fa950c52326414a7e02292f290f3045c43c51558b764552857c383254141362f690ae9d9b16dc82645cd8b9a3b3205dc0e9017549b62f6926ca30b10fc8c2522988824a7a2a9c5230aa5050e2189228827f025c9ae403b81de4c42004c3f7006600249da814102863ef2004c6c5001218ac09f803aa7e30acc1aa82e0a72703ec9c953ef839e145c82247498e923baa9f6c1d102a54f8624293e0a7d71f9c9dc8690a7d317c47a7506985a241a28e4d1c922510ec608183b0a7cf12148a58fd522b1467e2dc81ed233d4f9636483af0e0e44749308470a7c7171c9674f6b9ed6336a0b7c46302dd4f869eb8f7e9caf15a472b517599b645d47ff53df8b7643c29eec5d704360a0411f51eb819247aa85dd0bb0bc14f6e242922ca003084480053d98b7212147b587cea7af3f542505165888645929eac45922bd0dbe2208531064e0b741b753d188ca4f4421c843501f216ac30453d38122118c2ae9009a0124f462fa9388a01310e421a80d50b5616bc8d890090c12427c29053cfa79a02442329316a79b118c81f4f3980b63ce40cc53cb8ab6383c29085290d014f262dc85bb17b94f1e29584b882ab07440aa53c58be243c29e1c39f0fe549ae18d926b0a114f0606492f4a77f16ec2f88f4f23ce33727d2cfa5045940860819020a71f14949c753bd8be208443a2532d83da25e2976c46107c641c2927d3910b5e4bb2759d24f17c60b346124ae387ae2b8a001c3770005169e24285c50b4d1f1624693910a624e3c3e28117033a3aca82bd2c9265a415a946c4d703a5361e2e9845d0ac218026c2c0392519279606a80d901f610d24f0cd870682361244fc89f13c227929ddc66d06014ee60e8901a93c3278444f82cb13ad227e44f89e086e317c4364433b86e2110419d8368a76f153c68153b587060fdc17d53b38ba618127e2cfc50c0942e61bf90b8836300bc0ad81b11f794ec60b391bc8c3b4b3c30e922ca75f142c34c824ca32f085484a9196a75b0f9c7a452878a9e376a618d287235630c2432c51f03520e54432461f84ce3cac30f82968eeb149c3ba53ab803a05fc0c281cf10e14ea619590389ff313d47fc53a789364e429d2cd731d9e0c447645239a472128a9d1c3ad0ad54c9699285f6a59714b479a52378a9e180a908c52f03fa163a79ec59b1e7941de10a90768bbb08542ee4e65a46e15b26dec1e9259648442b64da99cca37046d4818b1b7948a607d9228a74316ac2d9823ea73f07f414e539d8926123427c43cf8a5e14d41e7539b815a3d820cbc05b032d4e6629984bca72f14e496e50438b5216b40bc93952086098a8a5c3d722954e5629481790a3d4e461958e089d67019c03d80ab1f0a06021b3c36706de02ac0334e6b81464e426cbcde101ba365a614c419185139967328eb3031e39aa732c191031a3992335c0a50cd5475e04e91d6807f0094188803ea727109c06b5383a7060f3a332d0e109e2409a0a7c30f007d04be0ac810d004600fc09786650c510486090814ea72306d431d538f891a12f29c6c2b110d94e2e2bc838f015a07249c2d385079d3fae07690d089c702b47f5438d871a11f423544df89be138a9c4c6010b5214627afc0ed1ebd0be626282f89fd707247f553878dba0eda229c46f08a5387e1858e1ea1b343640c35301813e4c029c2c20727073cdc1e8538186ea0aa418f4f678ad23d9a7afc3791ebd) (ReplayFast.packedGroup 6 0x166c2f087590ea21d6c391868b0e1a26a40a0922d045a070497780eb04e11dee00485230a9e164c9e692370c0209fc2238f8b0f52162a2edc0090be2168c58085ed163e05549db8a8f0a46153c4018ff91f3226a458e827d0282054c67b41558be217b458f85ef162e0554139c5271f3d055623683cb0be250dc68e41318be2168c58085ed163e17bc58b85db16461dec0988e7b04fe055458c879b04e51eb639f93a28f37110419582a181aa10e2139c5f10f3505562f885db08262c8a098c0090ef617bc2f88b170b462c042f68b1f0bb62c8c2e593cd100611642328b1902aa163c1398f990abe33ac0489437015204c2139c0090be24b240548ceb286e04c61958527026105562f885ef162e116458c877b0bda2c7c15081550a4e14941398b12854317fc2f885a305422c020aac5ef0be22c5c23084590ef62c842d18b010bda2c7c2ed8b231f32340c6718cef0ad233ac1e5832b1c1e17bc2f88b170bda2c7c2ed8b230b964f3458e830719d2131466f8677274e05523bdc0090be2168c58085ed163e176c59185cb10064edc2918ff9246e2a3c4d48b1d04fa05040a98cde8bb717c42d18b010bda2c7c2f78b170bb64ed49db854f0a461f042d485d325b2146458e86770cfa33a467784c519bd176e2f885ed163e17bc58b87ad0ef61ec458a85db0f8216ac7ad84351a4e19f469283f719ad1f062c985f10bc21d6439185a3160217b458f85db0fa62a3c2cd86010a72156c58e922d13511ec62ea84611f12156c3e847ad8be217bc58b843f08822c643cdc3cb286e33aa3bdc5f10bda414458f45db8bde17c458b8593088e11641e98b188b4717c42d18b230b3a164c2f087530dc20fb458945a38be2104c58c89090206339a1bdc707258909ce2f88b1b08da2c44a1b83cb05ce0b4469041a18ad62c82044c5d3276618041328539049a168c28540878ab61f82042c0eb2176186c0e0837b014a09ca03bc52d1ec900e62f78f44806f05242ed4017892614a42908681210d002e4f08d3480130024209800b001200dc11085ad0bd60684223877b0b6620e403b80170f3620b4a1d844922be20cc81a8085264202249698069035100de004841125aa002420981a1088e049c8af8df7006e002c004883d2436210c2a79439010d00de0048cd5034201dc01c8037209e04e427b903500161f743cd884910821f040a081e51be515d62448f0885af0a9c16b4147854e051a214c1390a661ef2004c84f001215d475d400990d24b54004800b0f5a3cbc3a986e11d76002c21447ad91421f723d4c39f1f051e962f893de8f47354c6bf846f1af91e7e22491ea8ef700e43bd40898112005c294853506691e761a28c288f070b3c24293d71dc51dce02d8198810b0024042843d2362035224ec5ef0e950f6e2b6853b0a7e3f7a00ac2651ff5002600a881507b6213c0058773007200dc75d879d1072419c3c18103258a379c7268e391aa6127423b838301ee0a9c01287dd014200223cecebb0aea213a214d123085115d6005840f15c620b224ec0370476099441d43db91660f6a214d28b10650f6e75d8015109e002c3ee85c30bc21d4c370877907d620cc1eb928b1059005666a8014810f02240438077002e210441e8411082620b41718827107206841e8844927ce111c419882122be3e142b24015882237dc00a84f3010e01dc27a820b2872022420981a107a2111c768879c802b172c6fb8085002e005421484f70822104c0d084471f8a457c2bc85750a9e127400b82e30f460f6c3cf8eba87b7216c1ed88268f47022403b80170676019c10b93210c291e7e1f786e50e2e002c84087d710791e763cd87a90f4a1e8c8c387b08853172c2148601088e104c0d04429882237dc27e808701121594246852500ee082c2e580850072005c20988390f3a06842238fc5042e3dbc2da90750bee21f41f4806708521f14768879b0f5a1e946dd879f05e2375a768c839102a3b448f948b38bae22caa1dc03719b150e601c803726d7124c2ad8fd0a6cf16cc1f3817d04c54af62dc8fa684b716d412d930e9e334b2414f4d93844a364c95e8f18a42716c42d685b309d6484c9b34d8d8a32147c0e7930e93cb07344f24225844a4dac6c65437a86e2c441d68b20a86f0ea41d78b2ea3af19f435147358e6a15b287fc491022a12e282bd0572592376a845c267259e43fc7da4eff850248da703ceff1dde0e0c7034e558fae422c93f4e079dde395477d8e0723ae3602a1ac0fd0fc150ce28c92c2a8631a0c0c94f1d86f60e1c1c08f1c916b0b8c16f853111693c5681e93489e0f07b44e74dd79bae3c541a18f068d13011c344442d885a0e4c9554f7388de3dca6e5ce531b960374715517f863645faa17c1e303da2a32a16c5b90b7631a26dcc049008a012c6dc48d383da07a44694fdf854e3f7a857c047215d3f7e01a83851fbd50ae10a823e971b0f7c5c6542980a63e3400f51918b6a0f9e1f3801e9caf395c723509595fe2f0c1338b6e9f1b0afc84a476581d21d924a6ca27131607a44e5493786f615a41de491b9f1a023c2c748f592b61cdc6fb8411125a25344a083d711ea111c8af8539123641cc4b6491b89ee153c4b187db12d523d64ad8941082225341eb892d1bee1c1c2e5847123220e7c1d7893712da14b427b896311d20b3c77187db0dca25ac38b854f246e)) (q (ReplayFast.packedGroup 6 0x153c8ad915f229a085c84784272266098a130c27102ae172c0988217027a097c12e8f9904c214521abc44106564e44867843884e3055c09e8e7a82af055c2f68c1b24aa2f82122c5010971088e5f292751821055e0ab80850446118420a4223810a055c11193b50829088e0ab84150baa04f430241c180120f9c8f2801e82f710fc22c85af0b5210d4289820282af021421f84590262423c2fb813d2092144430341538012192209ec153034204f45c185cb038104f62ef81a102a604c41408a9d02f6085c13280850b3e164c4dc85e10ea21a2c116813d02822df42e9822282a705ec0988217010a09142ef815302ae156c24982030b6a0f8c20a4157848a177c2808d1e82a709142ef817b02620a141418281010a06842d585a90baa174c2fd85fd20e2054c2808f752012081433e835704e234a467f8d0f02ae27642628d2486af14943df42718bbe14042c98f3d19fe275c55b8141181509160bd813105060a040d082450b52174c2e585fb02a6305c55f8c1d13be3dd40a081ed040a33ca122c17b0262085c1408265010a167c2c981c1157e30744ef81ed05261ab4347822d027a050460b82238ab6124c97e85b51fa2140c1f191d6838302140bd81c10261086e2ad92d68383002410b822104e6199c2f78413079618cc6678d1d1a26001c31086b5110634641988fad08664d9a0bdc265010a06842f68b7f183205ec0e08c1b27aa30144ed81ed05261abc30c940517a24c841028d06838317b40d08b7f04ca07044ed420388b218020e0c59303da185a0bdc5ed183206845bf82650a7217b44ed81ed1cc9051e7ea914a810b17bc2f68bfb010a2ff4291817b028e2fd40d08b7704361ab438481c103ae162c1cf820304ca0a3c23a8ffa8407086c35685ef028e2fd40d08b7704060a5210dc0090bde17b45fd808517fa148c0bd88370262167c2c987550d1e17845ff8f991ff2099414089d317f23e7455941c18bde17b45fd808517fa148c0bd814703422ddc098829304ca48dc9438ffb0b5a16a412f81430a3102162f781a116ee05ec042915f038217bc2f68bfb0262075c0f48a570a5205e47ba85f7205e147424c835725c907062f7817b010a3e64132915f088e051c5fa81a116ee0a4c358870d258a249a042c56702f617bc0a38bf503422ddc2f68bfb106a20c4098859317fe09c42f087530eb21d7433f86190d6602149ce8f7514ae07a479682f3052646ac61883a7076a03ac08181c10a4e18e428d862f02c23c941c88194810b164c2f0875d0d6617bc0d08b77106a20c42f8821b17f2274c0f682930532343c04282230282071467f421b8ace05ec2f781a116ee17b45fd813125ae295c0f482051a1d05ee2f781a116ee17b45fd81310a72156c2a78bf917fa05ec14087348407040c493417b82f617e42f785ed17f6153c5fe855b17f214e40d08b770262164c2cd821b02f2295c8ef87390e2a132409e8203048a1cd2101c5ef040604c210dc5ef0bda2fec2a78bfd0ab62fe429c81a116ee04c412e820384361cd20bdc5ef0bda2fec2a78bfd0a7239ec1388bfe828f17bc2f68bfb0bb6172c5ff81470a72153c1388bfc828f176c2d685ef0bda2fec0988147050605ec12e4147801217bc2f68bfb0262176c2d48f7514ae06845bb85cb17fe175c55985d317f217542d6846d106a20c441b859304060c1c22e860708be0244049877b0ace07a43d482710bc2186c0e0826d0a821d4c3ae86410c6e19fc35986dd0cb20a641db87b10a4a09745fb84f90cee1fb4875812b1a4a051c67f47b18a3605840ca805b02111dee00482030bde20dc22e860708be024404985db0ba6175418385ed17f604c42d48f7514ae2fe42eb8ab308da06845bb883510622ff429192d91fce37a449386770152274c0a08d0119f6337c67c8cd119fa0e1407f81c100b60eea22ec009040617bc2f68bfb0262176c2d48f7514ae06845bb85cb17fe20dc2c98265050a1ea40488bfd0792148c3bd858a840717bc2f68bfb0262176c2d48f7514ae06845bb85cb17fe01f422e860704ca1ea45fe820321b91ea62c992588bb717bc2f68bfb02621ea42ed845d207d1ea6141879b8abe180a2edc5ef0bb6104c5ff47359566274c2cd81ed0e6a48b22edc0090bde06845bb85ed17f620dc09885930bb62ff42a78523246e099414280911bd21dee0eb86168bb700242f781a116ee17b45fd88370262164c2f0875d0d6609c429c86010c0603f413280910526075c0f48a570a5205e48178f750a3a01942d1c49925c909c62c985ef03422ddc85d81ed13a508d60b09396834346dc09841558a464b6a098c00902aa08d42f885ed163e168c58085ef162e04c458c8459010e1fcc0d0860704fe09f421f86010b5610d47eb83c90a0106862c985f10bde2c5c0988b19046a2c8c2f087590c321fcc1cf85ed03422c7a11ac0090be2168c58085ef162e04c458c84590fe617b458f88030b96075496693ce82ab17c40aa8df7164505562f785f1162e04c458c87f3073e17b458f85930bc21d6430c8155034314e42a781a082ab164c2f885a3160217bc58b8131163211642f68b1f0bc21d443458d27010e2c743e98a8f0fe6167c7c486071a522c5498c82651a4a13141fb8234826317c440185ef162e17b458f85a3160205542ed8b230ef6174c58e93b7151e159c098859f0b26) (ReplayFast.packedGroup 6 0x506c1d044c78a5e40740d243a1863615048af42d38422171c39083a10e564782163cb130b96153c169923722be03f422e8161039a438c14585cb246e0994263808521b5055e09e80172792055c16345138256274a0abc1570a262fec2cfc2d12475144e168808522e5092e58b82c1163d055e16885cb0a9e148c169923722be099407e845d02c20734145815704961c4438c86850dce09342d283ea84974564241824b0a310b1e5fb83d9058e1f9c16984471e8e3032163cbf707b2302c1638c0d0912144ca0d915e8a270c6c0428810858f302c5fb854f22be11740b090e3058e171418cc41117d50b1e2a7915f088e172c91b80fd04ca148c58d83d9010a0c6426382c7049a120c34d85190df64972263c20f0481117681c85a325b10c661328b1b010a2adc1458211039a0b1c24192d8827b005c9e48319027a2f12219c487010a1c8434b83e10a0e0932217c211083f4ba455643e1810a1c84309872b0e2248f4884816102ce049c3078a5084e313fc261413d97920f64588808504e204f43f342d38d2215542e984930a264a82138cbd504e22f3a163c72107421a5c18a824d02c240e2086c52309264a849958f5908660cca009cbe1090e0c6c41288290a72144493f82c705a61cac38787152136131c264810d08ba0f7c1f080130d8a0bdc1c1842f083d1176042845d0b11152e1088abe88eb121410885c71f8510ce00e917c86330c645fb8bd917fe49c404291c88633005c9e4808508ea0c648d08be117ca0c6c3b486fb08662f7c3f384470836165c89445418a724272288c31b1ca90c6618c8017279202142888be50be61a742198bdf0fce4a843488ddd088e0c5413281610072169412645139eb2098499e4511a34211d2261c0090a46153c2c3815522b64e2428c90170b5248da23ac319002e4f240428bdd18220f6423a8c0d063646bc7a384470fce302c2df84891fc63e4a23acc1107b2153c291843318161f9c9508691088e0c54132841b105e40ca219c5bf010a178a18cc01716362c8c58b8b1307b20b4418c8b1f242a2c4a18ccb1716261de4373875b1f6a3cbc58e8a8f0ba6124c950824b842a09842da4017a792005c5e48bc504930f6404290f0827b111c8f58920802f005c9e48249027a2f64938824a862f0f5c8c4413d8492005c09e8317279210cc18c445d8e42111c10887d3155d10ce16080850e9a1d8c39686f323c610be0648922881347a45ed43198492005c0428be122f645ca124c017027a0c5c9e4824917b90c5e58f8b1b16262c5c160c2d106363ca49058e54827b04f45ea8085228904f600b93c9010a04f45ec8be117ba2f9418d82c117be174c3b1909d0de614e4300844723322f5c5f18bd917c20c6c300876d23e20f2c5ed83ad0a063c7a160c7bb17c5092e91d8bfa827b4f2400b813d04924f24042874d0e961c5c3aa82d10fae456482f8c1a849330345fb83d9062e46ba09ecb1f16362c5c1ec9214802f005c09e81bd265e03ec06d413d85820214125842e802f04f42d585af0b6609241308433265e156c8e69381063244fc00b85290d4219b420483970b9910ce0de824984920b0628182c0884f45c48a042c1a6764bf47ac9380849302142178249058109862d592ab085a40fa124c13d07aa0984168808521dd04f609e85f50492109c24991cd1eb208da0abc157162d109e0de8248862f03244954249827a17d412485d30926156c8e6860305f33d6499e4249810a10bc12482c197be2f94138c5bf084d092627c82e704c20b44718827105a20924064892d010a4af209ec13d1eb20be48df8333058206f411bc5cb0b6a156c84382371f310be609e8f59062e2f5421385bf05f22f3a213c08522510c5e09e8f5904960be6281933a8497092c5fb8bd904e32ffc86a8bf88497021417c91a104c109261688157963a22349268718827b055c09e913f037b13f46fb413d82ae44fc042842f227e0b9c04284272792021427c826105f2141404283d905a23b0409e8e311e1a0c5c0de824904963c0c2ff85211e26120c24c81bb1f864a9478584c304e24bfa0decb2321aa2c720abc157037a3e6428885f6837b055c18c8085037a10be5ea912d179d06f60ab911b063202140de842797ee2f645fc9271257906f60de83198ba6156c30141bd85ce021427c8261037a0be65f2912d17bd06f6340850505a23c0c786813d1d560c5c18c81bd0bee14443018f130baa428478584c505f209c6361854a84c302140d08c1082af055c2e5911b260d055e0ab81cd04ca05849e4808504e2446c0bf8123232a09845fb8bd907222fe2130c1cd02fe126c09182e72792021427c930f212616f42eb85fd027a088c1308aaf16262f745ef8bd70422121485a439185a24af2138c08517922c44064909084c3021416881a1a25a302a0abc1cd05ce17dc294930f1eb617f4493892312562484168813d9e223c3420c8e3082630b447d34085826202140ab85cb027a06847cc8e7b2092230421382ad0a2906862f681a104c22dfc1328271180a055c4978103052a1ac438683912806457a1c8c1310bda09841388c0505022aec132813d03422dfc2cf85930aaa304c49781031f4a05044ed42718826055a09ec157026204f41388e7b1f32085c460842f09a637da138c26102ae04f47cc85cb0262488498f4261801204c40ab808504c2))) (q (q (ReplayFast.packedGroup 6 0x18722a0c485010a1d0c38b8cdb1d2a295a263cdf709ea4b2c2638c03157224b437493fc898f0f649658085090a150434d80c9098e2ad42088e95156228a4968921d19b51a6e24288fd0b8e4ef434692ce8a83021446d89910192131e10885c70d8904f601c82610866004c58d8b17001214b44018ff9163a26a474a8a3319b604f438c443384c2004c01c93c908662f645898bdd16e60024296882b1ff22f7c04289cf098e3dac529429184ca0a42219c43304c2004c01c852d27921abc34d854117ee2ddc4938bf513a6040c3588a5703c64efa358c009106e032c093813324361c6c5fd4541a7920f642a086b116f2245c2088b7525a241ac37b46b19bee13d43588c03125a032438286e9882211245f646b18e6a03241ec83ed01961b9436f86e9024e1c5c3798657221210747d986b118091cd604288db0e6a3dac478473580121e1c06581270266486c497871b8a9e21c400f469b8e361a6c5bb892717ea2fe44e98ab302065032395c1411f491a6e04283d90a821a6c5be8a9d1372245c37cc4850422171c0a087eb24163ada34dc69b0df11c6e004936d1ff11be66018ab9282624b234dc3d9010a121437c80c90e362ad4208869b0e091c6e10885c70df73f949fb46f9810a236c47e82110b8e3a2498d46af962e2c0458c86af12111b0e7b58a328d63111ca0546af8206104458a84730e0e1b8484c46778b5a16c410c92370d424b62309c48922a1183e5ed8103010a1d2c66e8755088e130e7da87e717bd0e4e0c3931d039a180a0ffc00903fe13fc3f38691254237741c9934c869b153c29684c3069a161a219c0392596004a124c493258100e69e4824900722c4c5ec829f04ca4ba45578085086500e61248261002600e45fe8b210c261044209860f17e2301c55e844916422ff414f826527fa24c2309c5351e6a24c4603841117e20a7c224826504f64ff455e460f8826104413d9247011601e410392e28a27149c9a24039a792004c13082490c2619dc2e5808525d20a7c13286c3082200e452b8ab317ce08441eb85c90a263d0c0b28bfb09061abc5fc40398826104414f826507b21ac4108860f0a4e00e49fe8447265e06f201cc085124a24a422485c9007205943648315239a23d2358c6b111f9144e0b3824d0d2e1c3c28991088d8b1c8434b92f48c1f0844042860f11e2107c49746c388260c62309d3c90026098412486770a6a3cd404283190c261da4373841121322f9a309c5351e6a4f241ec861308224ba4358c0850c1e47ac55a869b88922ac2309c3d91bee14d479a93c9010a24a497488fd0422104449284fd0b92448c79386df062a184c8e68487125d0c665fb892b18020f64974829f01922adc132880b08920c6233bc677162d0926130824917c62dcc0098b1317b24f242638a530d362dca263c0850a6a17dc22189230ed22f6c32a8fb28493098400993c90492131a357c527239a156c33e92c08d37021491a460f81921d8c8f586850c1d0926124867717ee2ff45bb8a57010a249ca0791ed0e0e14e48af8447258a104c5fa45e38bc6442233bc3d9010a4f7a2c4cc19265e3052124c5351e6a09245fe8b77124e2fd408185888c93099c88b45898b12274a307d1e725e9176e13385e48b1307b49df454196f624ac60080c908221c142248bea898f2c8458080850d921aac26392351465131e29a8f3512122c6408187f7135111d638785a1094510ce8008922883f121c82691071e8614e43e4426184c24f241f0441b8256273a1f0c24b17c90e869e4824a829b18640a6856c85a702148a28c10858307b44eb4017a792005a130d3c904c2092c5ff4261a7920922125c0852285055e3b4813d8dce448a00bc08522862c8a009d3c9002e04f40ab826100262f445e48b11178a2f3420f83d90496458c5e7424b885e121c04282d30b8e0f8429c8f9904ca10ca009c13d002e055c13091c12792092c5ec8b1317ba2f8424382c11c3a1f4c68184f5088e14e45ef85890b2e004a160c0090636172c4e7882b155e0b041ea83df17ae41fc82b807b10aa0e845ef85550fce13d420184e88743050474e42c180120c6c415808505a6106a125c13d002e055c13091c105ce4f241d092e90012092c1608bfb090e172c4e9883705a20214559916317f211d40a0888d07aa0f5c38892df17ce1c74754907f20ae48b403d850721b23a1a160c2d10582276c2638abb04f64e7c90c812b14bd131e1ec808508ea458c60943a18b9602145fb8b1b181a0f6418d83a1088e451c24482d30b124ce455b43a1810a1f9c3e98c0b156e0b4e24482d284c3172c2a7852322b648dc8af827f04fa1174130911b058e11120abc13d002e4f240ab8bc916222f145e683d90a822f4426385db074249145e745f999b604ac0f185e3a8621c6a2edcb110b962ab42d18bcf0aaa13d49f5941f09d20e5c20193ba898f002424383d9104602148af8e7b0fce3e1c29c8bcf0b462ab41449061243605840b38127098e29422d1c2110f9515062e5854f246e457c07e845d039a0a2c20880090b96208c2a7852322be48dc07e845d039a0984163846b00fa4dec86380ca874302143a5870f2136049c06542c780124dd47f3900a84c307340928261260d055e09e80172792055c5ec8bdd058e2f841d083df08222f5a20dcbdf1ff21f9c297844714a6106c37c91208743) (ReplayFast.packedGroup 6 0x18142ac828901220f243f9424b887e11640428c0d1816296c244816720c23afc29c831520ba080a0f3ca51229629520b5c16b010a1d2c3b186e30d0a1ac40f381671e5608de556914b1561079e5e8914b17dd05ae0428a6314ba455c51441638a9e1164101817b1ff616ac2eb92d9213e4baa015c013049608dc220816317ba00ac7b181e714a605ac5f0841b243500ae0b18be317ba08dc12580170026105c9e4808516e60b043a5870f02d62f843eb921b00560c8c9908a528647442c0b388891cd105ae042832b0a4e47345ef92bd058a3e141ed942701aa0c8a0b1c013049608dc0b581e708824d5c9e48085001237dc0b185cb21e2007c94a83d5023208821edc527065611048d98f8484a3030c45841e7a25e10ca0b5c237067a092c00b80132792021416083db1096211c5c08c0702d624c49908a610d921d8c2f986ab0d0a195c3bb93bf19ba079c0ed844706f239ec7f9826501e6458412843db846e004c9e4808507b62dec2f9874d0d061c5c9908a3f137204ac8e3921b094605845bf848327210f6e12582c1046e005c00993c9010a103436487690dda1cdc373841f085e07a488591ed277e0e7c1da8539020611bc0808f991f1224943c282651efe0b147c2892f220e0f6c431442fa792004c12580170582103420f88f102064cb49df441f810a29648f685391f12398c5f4440d80264c8411b4319890a171493b42d382ce0222127c211090e059c9d74237802e4f241608237178a2f6c8f4824f088e0b4a127c23717c60b045ed8bc523d2092c9e4840c846f0b04125801700264f24042824f088e118421782371cc62f1a11bc44705a245c4376831917e20f5c8a592150dca306438b9159111a120c86f8c1505d2156c843854b046d0c668b887070dda0b4422385cb0632107c5f486e507ae1c5c90a9159111a301424190df1806156c1748f99210e4cf42a5c42d270110be9e48c0f179a30041d682d388e20dc4383424f849610442a5824f04961f4c1608017279202141698bc7085e2ab41eb85c91e8605942438bcf265e2f42169c2d317e20c645f442d385a20f5c8a592150dca1c5c169888d0632300c9978c048a97092c16093c9181e2f3460083ad181e10368af8539010a4472160c4130495093e12580132792093c1608be31d6610345c08c07010a05ac889440d97a611642068bf107ae452c372871705a7485444685888583004c9e4808505821164364873705a602149e480130582093c230874b0dc6152c358cb7122962dd22a5c24f00260b0422c8461088e4f24042874b0dc61b24383841f179610d69628920883f452c6c78be88583092c9e4808508261b2439b82c105a72f145b98bdb1e0e5012160d3c90496104c042915f0a721b2439b82c116e24e8c5bc42c18496093c20993c904960b045e58e7b04ca021488b8920858302143a586e305a20fba127c24b27922dec0428bcd181e1b2439b841318020b04a02424b802e004c9e4808505a6092c22086b117ca30741278435088e11642308c0917e60f5c36490ef0e0e0b14238839f1f0a306c7b18a6302ce05a429c8d030a96107a21acc1d0fa62afc1088be5088202147b18a63086a2fcc1eb85c902ca305c20f80871835093e5f2808517061d2c371824f08c242645f9443588820f8c976843518360c540b38e68849f2f943748abf0bae02143b187270d0a1d2c37184410df22fcc1f192ed116210d460d80c3062a121c28485390c12099412785a507d91be60428e6317c91ba604287630d0a110410893f71e56030c0b088b1086e493c5f983d5243e306a362d26917ad1ac616986af810a4942125d3c904961abc5f18bc517ca1ac45ed83ad010a44a488e85c30a72340c55746b18d5e2f941258013010a11643e990bf155d1abe17386af07961ac4361cbd5183a088c60483ad266d1ac612582d300264f24042869b22521d2c3e985950b821c3c2309159178d1abe009824b08b21f4c16993c90d362f54111808521de1d2c2d0870f22b11a6e042874b22521c3c2ca85c322b22ab2125d3c9010a092c8a18be484970b4c042824b0d361abc60e8eb323911abe9e4808507422f5460483ad1d7a24ca34dcb71084e2e0a125c2d32792092c00984592792021411192bd0e96305c387808704c31f5c60d40178026098409e8261002e1a6c5898b1b05ce2c4416889a91bee4ba414f84f5151e2c740a0811f1d311a6e58d8261002e4f24009869b16220024401852d1ff22c7404293210d8626a234dcb1316021a6c58c82d10d5e457c2a7923b163d1abe8b88707088e4b14484469ba7aa153c2068b1f162a15061eb921484c3005c58d801316422c4c1308b111f3e4c842938a33163e26a422bc12b243510ce00485cb08b239ec3ff827f262e46fc06a845684c3098458c831985a241f438387371b1e482c9d1426185a211642068b1507ae3dfc3728717111a2c749979215163d04f62968f9e807308549dd401380124f240428013007214b413085cb0866131c3928ff9027a0c645ec8bdd139e248c5578bdf0192050437c83d507be4b7c5eb907f20ae01e406d8e16863304f4009803904c210cc9e48318827b04f458944c79c3a09ec681857b05390c66965831925d200246fb84f50a5a034414f826504fe131c55989d317f208442e384850a820f5c5f3907f20ae3e2c1e3858b0a72)) (q (ReplayFast.packedGroup 6 0x494c16482d50d1a1bb4383871f045608b41fe8473099202e405b821305ea04142a28fca8e0b30045f5892b17ee040c7d784728493079c20881e70b96015400993c9010a09243a5870f0dc617ac7b783ef09ea049c168909b184100260048f188df300248c843e780120f9a374c00928511b160048fac8d8700249d646b180124152357c00911211a6e00492648c1f002494d459f80123fe22cbc009232d163600490568b1300247eb454b8012447a271c00909c5150600490628a13002492b44c780124c9a0fac00903e9130e00492c889070024959447580124822232c00925290f1600483c488bb002486044358012499a219c00920d910be004901e8857002485944238012407220fc0091f150f860048f5c87b700247a443a180123d32048c0090121007e004801e8583002479841e7802e079c2ea93c9010a0b04604893302061b2466e86ab088e45e430242c18026015400b93c9010a1d2c36487550e0e3cbc7da82c1088e0e8496288fd24f624b21d0cab524f6300a160c7e721922ae2130c54f1eea05e42d885a92072098c0a1860083cf105400bc413002d043691685090e521c7a00bc0550026005c5bd92cb16e20b442078b750d624f8436f8b7d0de6174c2aa87e70d2249cc101844705022ddc892810d16fd005e00b805500264f2420792cb03ce24cc1118bf307ae0fac9658bd50dca1b7c38b86470de60e8421f826114c6016c160426197fe09842a781792086117430043a18c8e0ab42fb8a6325ee0b063d989de83cf4b2c20780850e9617cc3718ea70d062f1c49282d103ce10fc3bc8be683cf4b2c5e382ad03ce016c3d989d0802f30449e48085081e005a02ad3c9010a01545f18b7307422f6c491810307c20b048f48bc5010a1b24355810305e6294c208932119ba2f5c2248bd8874301549e4841307c10b067d0920b2239015600993c9010a01547b7812705810cbe08182f285831d2c23a90f08523085c14292af1cf5015602a841104934f240428e6317d501569e4808500aa450c5c1413d824e3dba02ac32f0582092409e801327920e8460e8c09010a24cc98a86ab0be6040c2ea8ebd19ba111c148805482d3110445840558206021410b82f314c614d402a817902c205a460d42918a7215a41488608865f304409e8013279202143a587551e5e2adc14090768583092417383cb07421b0a124c40f027905ae08184731d4e1c220a3c103248504f69e4816b04961abc5f94039a7863cb2015c45920e1005e83d8bea802700ac01c8017098e0024009802b0072005c2e5816f0e4a3c6403c9266802f002409e8b7317ba20ac00b803900564f2404281470bea3fe45ef89cf0e961c3c347909b2636049c0658aae828f04f45b98923007200ac00993c9010a051c20f8bdb046f040c889414796e6248c2e5808502c648dc1978bda827b00e42088013027a110421f83db007200ac9e4842f028e0b0421941478012110421f85f50b9605bc042854f22b648dc8af844708ca108c212814720724c1c80e858b073e08dc5ba892502063e8211bc3d7049211c209ec02b002604f41ed80170056004c01c93c9046e10ac8b1824b16ea2fbc4e88bed0bf24c8452a442ba792004c015803907b608dc20f842f085610ce5e3859f17dd10be2aa87e709ea1a44232924505164fac03d81c709d2382c2c6442b87ae4f24042874b21de1c3c168889f1842336c1568a50883f172c0b784590c0a106c8b2840c883703e406a440d88b24bac9428438846f00241ed802b002600e4291915b024a3fe49e48085055a08da0a3cbe91796492c601814711190f6e01c8013279202145bd892b082630041608beb08c239ec197c265222d0b069e4824b810a398a124d2530e0d08de11b874b0e1e1b8c1258cdb113e223211bc08514a2470c52a413d88c21f9c1604039802600ac09e8038824b0024296854f22b60cac9d48249024a4f440b9901d1f364f4a092c52d0a9e0cac9d48775024a16a40d0c1cd246d00e6004802b002e004c9e48085007220ac5ee81a10e9a0cbc5f082370baa118483f8f89262e1f9c29c8201058205a42fa81671fa50cbe9da823797ca021436241a197ca2dcc49183710ea6183c22c84c28073004c01c81a1046e0f8c2ea84610c0a09fc06a843d2186102a11bc1a1007200ac9e4816b046e2f545f98541183508de042874b0d361d5413d8691046d068601c802b0026456c9da824903421052138d1cd092607fe33e84ee834300248ad84591ff61fcc1e492c882d70214608926917d500e6015801700264f240b581a1007207fc23087e704e10c8e861843c84e302149e4874b0eaa08dc9e482232476306a11bcfb5084e2f3a0ffc0850d921c1c3a586e30eaa08dc7da824b0fce111c35881ff05a210d49254039a792004c00b802b02d606848ad8249007107fe042874b21de1b8c2cb9129046d00e69da85230a9e02140ff80390e950926004808f00fa023419740398dc600e411bcbd522962fca01cc6e30eaa3cbc7da82370bae00e4124824b979e452c5f641ff8a46153c156824b1ff64e24300842b284605cc43a920f0b1607fc2c3424b855a1094950827083430214608824b17d611843f381a08497170489a416b8056005c00993c908b210fc0b187e705820ab40b5824a858317543e8416b801211643f38163225e05ac2eb816f0406) (ReplayFast.packedGroup 6 0x84413393f71e5643a411780f1018e044c33c9099074504f62e185e10ea61b840818ec504ca099c59d83d3088e42645198b4481eb170c2f087510d161d4c34a89110be2084413393f71e5643a4934822f01e202c408986a90179037e54e8ff114b203d42e185e10ea6037c09e8caa81bf170c2f087530ca6040c76282651182030c06f40f592ca250c47585c30bc21d4434587530dc21c4c83e82d50592250c3c882170b862124891909907da25542d085a507ba1104251812901ea050434d896a953b3fc42e18b9114b749548944a599fe2296c54e85c30bc21d4c34a85330eba1acc09c91151472296459d4a9d9fe2170c2f087530b6e0dc454e8c3f165a04f609e8d5a953b3fc42e185e10ea642fc3e7c59b0f9e495463247cf8e2645643e78be0951f040c94b808494b7296c7f885c314af295c5c84a5b9fe22e145d98ff10b8641a45c84a598b86295e2f087530dc2249a52ad10d027231e416e8a5388ca0882416c3d910591d9e21983db096a1d9c9144a43828236ca51fc26721fa43a251cc1391edd28ce2ea860483330f6c2a091f4831706640ca816120920994149818b1d01279633383ef0a823e524f0d10d18f20b7400f9321043920a6245882893af36244a0d0470c0d24f62d6931d10d2180a49bc103210524ae6bd8d830a0e35aa491c93d12820bc44914745890e17b438987452212083c91f44c3972e130a493c3ef058a31e2484c5df0829087610e817504c7098c9b880d688671f041ed843291fb14c43af932291eb08447e1451185a21442478d1c524620a4a457c3d525d51e4e45790410f2523660f18a6e9167079452141ab835241e40d548b182820bc426548a19f7604748244891887e0ab2444cb6120d22cb2128c44104a10fae1d78c34849711a4125427785960faa11bc277046d029e05389368fa716fc845423384664a02229c37908a519960fe86648007027400144338f8210ca24bc5ad0fa500de24b803680ef0f0c03b42b5856a0fa21acc3590a1121f622093568f83123c3e048718b6e50b2434c25513c9031602380c490cb17b4830486390ca146a30ec5c70c3906c60178fbc813f027c0d8485fa31e4df242dc1b51ecd169e2dc85a68147028c9bf466b81da19aa229c0ed08a52156294885e909f110499f45758b8a15d2425c5ff053d21264a19099129d211e2d5805490870b0c2d584ea9083451492a8c548fa716cc3e992ea85cb0adc172483d96a2451241cc561001120d61678ac090670b3c1668b2490630b3c638469ba1f60f8c34d43d187a20da228ac5d3209223049d985150c0520be14292af2765130e5c68b8a88cf376c23384c2905b4ef43a948298ba61be2413c26523f20652412c26526f120860819224902b05b4829876c8e6b085c39a481191d6016c4f3480b8be217b44d947dd8b7e1f7222fc3d908bd1ffe16891548fef03247c047f1842e3dbc822825c8583477416046ed84221bb23f6c1031ffd1f762e085c315b11f5e8e48ace8fa7116461e86048fa314c47cf43eba39216741f547cb842210823e4c43f087509d613a84348f8b17c42f68a388f830b749ac4289851208fa3ddc8d9134e03244df45578aae161a143c2870ab221623d9c533251d1ec60c986470dc91ea608192968f0b01a40d341e78bae0a240f34781863603247e0477b8be233748e98f4e82434e8409047798bea11fc2c3477787164eea2b1c5630ac202423bac3e70b2d1d5e2f691168e87085439ac3e104411c6e1f2869a881310245e24719866214620ffc1ff1c1d10860b384208e2319b43ab4709979e05044e6470588d63f12376c1671de9108618d83df01923e5c210463f819240ea304d31f0c0516363888727247913262ad8d9c88bf03247994423875a24821fec5d30d5e16d217ac2051c8d09ee24092f91f8909862e9855b0c11092e2338090849309241a0833f1b85092676f83451b8d002e005863f067e0d1469b423784f6010c26142138aca181a0f3c45f0c09043614387f08173059c7f640b78152082a02ac5af0b66506200bd07f0b19004e00991b7002e2dcc02a80b727922f6c04282371245015605b801717ba015405c801280d702a40354105890a043205cc9230b964dd49398b7310560a4496589cf01222f1405c8be1090e043452982ad087e2f649ee831b020a2aba086c05b247104162e59375105614bc211859f1bd22f7c29c810c8173153c847847922bd02de0098055002e2f949e480b70ea6021436440b79e5e3ed4557927b17bd005e00b80552792021405b90190882055c5bb40b7802e2dec0428b7105a237aa00bc05503ce005c12480b720fe004c2e5829120321104333927301220414296859f27920214125874b0be61b2438786e30d661c1c05c826105ea040c96284471cf6099414b81e304250bd64968cdb11e1098689189d28497004c2e58291203211043339273012204149e480851802275c4958a5b0457040c8b44105878e14b43338217084601942c5902f244e380c1b440b7802e01540f380130492406422093c9016e0a449238265010a1d2c2f986e30d6602e408291c50427021488b88f0820b092c4e840b7802640642208291248e099414087050cce14b42cf8261016e4f24042874b0dc6445c05cd12317e902de3c287811252249446d892d124e23f449783d7090a171c0a084492312))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c73d87e1023e135425184a8898f27cc50c918713f912a6151938b0485128e151938b0f46128c7068ef8894711bc7028e9f1dd60fdc0ac921b190910a66fb84f3002617b41d784290e1618642b981d7054510a66fb84f300260ebc238844705461f8429c938b1a3644721d1c1c90ac90e862ff933c872b31cc3d291b716d90d2656889f1028231aa09ec13d06270a841898ccd06920e542078c1b199a32e41d78429151625cc466843318960f2c03690e6872b10a4545897318e6306c4668c9107ae0fb421986e518961b4c1d582cb26c90d26150831318e616ec1a48c1b199a103c65c83af119a0e84280848b0bb2103c65c88cd0b6a085c2328b6d05fe17c4730840a86930c4c150897318e6306c64884150a020a7c15183d707da1b943698ccd119a1ed46c3827f189607d41d582cb072a0d22189c2a1183631cc66185031a3e09da150cdf70626004c974831309fa17a41504315859e485c77142a18826104414f82a304ca075c1508cb712e2232c6478a23198231c41678ee30dca1b7c38b86f3236e09fc02c8b6b15124b440fd81f5194620e4231860085430a844b2895d045e250a150c41105420e8c18a8a0e854310442518c7d18ba2bac65582cf1dc60a8437286df1f3e1c5c3428c95094e049c7b793c116b5128e208831487bb1b84224906e874710442fa831518fa317465582cf1dc60a843728f630e2e016453c4315875e15cc39b86e1062a4264632940f236e2cea18acc4f0f9a320a189c5e9082213cc18a831317de2f8455d8c1313b60f5c14f83ed04ca1b7c34593e3236e2c7a18ac0cb042a04dc14f92a704810c4e279841308220c54481895d12e2253c4a188eb12d617241d782f106260b141658c79127223dc2988f9f03ca25542b984490e721bbc963431589e6104c208829f0546071c1ee84b3096212a4298853304423dbc85483cb040e010c2d98c3d08ca01f418382c304861d2418a8d97094627ec1d18c8e89470bc41fa8cb118d6473c62243dd89e60a8c0e2841107ba2bec6478cc71446050417884a31abe3a6c18892811d310f7614f82a3038e13cc2098411098e283c4f88a1d13f60ebc17883dd06260b1445b44c7853e0a8c0e384f3038a104c20883a309460ebc1d58cb115d630e4178814114aa3a6c103807d060d128e14f82a3038e13cc0e2841308220f741108f6f116e0864068801f05ba0f2c73a8d7d02b23a7a1eec4f30bd2087c25a84ad026e04e47fb82071bb2372403a807900fa3b846be8e5101ba1be406b8307061a38ca1d1c1c5111e2b6c63e8c89075e050474f938b098d0e5602d8a8a85430f2c1738ee1075e0eac61c42778b761d3438b82cf09421684877422fa4664984468413d9782104c5bf8bbf17560ebc09e822f1766271c52a8b91149608142dd81e51a0e4222117cb7f177e2eac5c888d1241648ca09ecb7f177e2eac1d78b85079604f477d841109e62e445cd8bb903cf0b2c0c5c2f1062504f65c28b7f17560ebc5d982cd05ce3b82089c5ed20c904360f385d7087e043422c820305420e5406a840c821b0a04a0e40f58bae080a078c1e7021a038e1e287f2818f24640648ba0807300e490283bf00724814553890315d6040c0638ad10bce1d4c3ae86e10d66249c4d08a2a818f00e49028aeb154e240c57881030bce20ec3a982650ca63ad406188c1281e2a5a01cc0f101c61ed454e80e3018e3fc408985c30b6e17843aa874b027a17c43ac861901ea2dac01c8b5081eb170c2f087590c321d7435985b70eaa1d2c09e85ef01ea1d4c370867f031616741f6418b984627c4638805b03ca062a09ec5e10eba1acc5448a7308b2261c47881ed04ca457485d41138b8617843aa85b70e96166c7f880f101c6170c2f087590e461d4c3708359081e0214089827713ce30ac4588c44822727c462788b118d503d64aa803912e1038e0638ff101e2038c07a81130b8617843ae86b30eb219c43a986e10cfe04f453c8a0f18ba4714132904902c208bc093920d1e4a32c41ac8cb6845f14c44f2413d842e170c2f0875d0d661d4c3708531074627947be80c307ba04dc09382170cce170c2f0875d0d661d6433890bf0bde04f408182f31ffe288c1178a0487bb170c2f087530ca63ad447b43a3928629a43f689f081eb03c407180c71fe22eac07a8a4a845f14c4220876681eb170c4e39129174611048a78bbf03ca186c1d78b7e81c7031c7f880f501c6044e85f85c30bc21d7435985f10f8a24445ad81031ffe26ca071c5c31fe203d42f0875d0d661d4c33f80c7217e044c071895d141e30e48e281e300b6209a071c5c30bc21d7435987530ca6038c92a894281c7040c7ff881101c5044e85f85c30bc21d6c3868112827b23ac4aa920d105225aa089ca7911ee2a3c53240f59fe22e142e185e10ea61b845c8827716fd03c60638ff1153a03d40788a7f0b8617843ac8619217e326c08992cb00723302089d0bf0b8617843a987cf187d03c67f880c701e103d62e18a9d0bc21d7435980c71fe203c44b28a7f1956040c7ff8a1681e3170c2f087531ab603c40958a5b13e103c652d8a68818f3fc42e18a590a6a031c09c89e118f20b1452b85e10ea61d7434a86e10d6644541f78b3a818f296429a8f35018d037e028804d221d031e0c48ff1153a037c07a85c30bc21d4434587530dc21a5409e8c5d16b6) (ReplayFast.packedGroup 6 0x4ba47dc83b30aca1fcc19b88ac8767174c32841938c3a02242ef8415053e04e415181c7040e01d42a083db015a01f403c821f1ef63fdc0eb8137024e12d4259850125d23ee42e685f7087e461471382c31fa20f5429c83b30b8606f42f390bb0ea62c84530867f03250ece0de8aaf25f643da176c3b3284a0c34176461d81124c14151829f1fee071c33c813b040e409c00e80ad0c3a0b8c182c3050d37364c00946798bbe1054151930503123cdc0d182e703e636047728dcd1df60ba41a290f881130a3404446518aea13aa30ec13b003a046c2e991a68c370e2c2c7461391fa295416e8043003d173626c85758cda3db49dd450789060acc09b82e286170c2c15144e386c644c2254c08310721f841cb933c84df13f409b8139038e081c03a801f1bb23fdc20984b3095a12d42f485f7043e09bc2da8445057e0da2229cd311aca026c69f8d491ac242bc6b34423a6be358a1fcc09d02150ece6c88d6f0a0e36521d2c3af07490b062d785ab05810d1e4ff82f114410c2e0568dce85db3c6c78b85071d850ba677d8d8106223b920dec749037a1ee46be42d39dfa3bcc2838eb884ff360477d830f1ddd093685090cb22bd03ce4f5831b1411022604480f283eb4d4463c853302720fe48e58f6f263a06a2044c413053e0a8c8db8089002624cc59187b507662f545318fbf02ce016c9a88db481130a7c13f91b701aa4ba41858413054607d43da824d1b0e0b4c1d98fbf046e022453880a91692254c3f28c2e81133efc02187b504fe09941eb82e90bfe138c0448915127623ec1d5878a81130fb437286df0da61cb4342804309c61fcc0448b3116aa0eac1658346811302240b38a2f278229da174c3d70916174c6c382650fc2111c23c8dd104fa0ba49dd820f07da1b7c34286eb258e172454d92b7145d0b4e4a38881184e00241d580ad01520bb2126c41305460a7c18591b725d209fc06a81f50f6a075c1268c53191a30bc29d83ab059615c48d183ee849b104c151829f061646dc974827f01aa07d43da81c7049a159403e84a8849b0b4c1eb92e9236e09941f686e50dbe1c8c342857511922da457c8541042209341fc92a285a731bc613853b05e20eac7808ef11bf63bf20fac27f0846361c1698897169207d42818fbf227a29c2169cd8704fe099422985390bfe17341eb87db07da22fc5b286e50dbe07d4396868505a62a0a2e6cc6911022cfc56a848703ea08449d785a582ce29b2229c5d30fc2080c223845307ae1f6c267c96916ca2bd49fe8c9c88a721c44a38c69167e2b5462b84870b9249bc3f5442389f238b42118c531692321c4a980c90fb622bc63d4423884614ec1788f0121963bba211cc6f230e32fa185c413053e09941518c9318ea0f5c1f686df0d0a0c2a1fccc790a6604e452a81fb1ba20b7c159939523963dbca19430b98ea0f5c60e91b725d22dbc57f8211049a17241858167198a2a341d9c1fb07f103ce0798414871f0ea4626430b8bda121ca0a40f3a5d203ca13ec4ef267a3ee42d9822084df17a427e8137095a1be20dece2f061635da079d1b70bda03cc1d981bd1252256c47f893f1292257c48684890a76171410885bb07ae0bc472c41bd8b9606f40ea8601219615941c78453002609bc1d78eeb1df2381449183f7045e252a0ded1b7088e06f414f827d04fe0a8c0eb84a900fa11ac3e884cf074a0ebc21144cf8bda2414498895112da244c4a2821107ae12242dd88c6876703cc6fb85cb099e172c8db80f3076616940de829f08a6099413e827f0836047c151939b095201f4054846b05da1f442e683ab1806275455a84c7163117364f18c370ca22b0a2d2c5ed15da32cc63f8c0716ba317c2e4821109120bc41eb85bb118e498472c43b3a36e17b41d985a5037a0a7c13e827f08360a8c9cd84a900fa02a423582ed0fa250dc2e68bf117c62af460a909907ae16ec2e482110c2517361d48c2d225630922d2cdf70b96133e300845309f90ece0de829f04ca09f413f845322be46dc2f682a303ae4e6c1d983af075a12a403e846b0fa22f3c55689cd286e131e244853b0c3912a61fc820688a70a7c13e8df70aca01f41fc903505450fe68db8c791ba214cc09c8a5523964e5496142ed89463942079cdf7236e17b4279801305da09bc07988ff127e25244ac890d0b9216ec1eb8487059e23d2079cdf709e6004c1d780f30546111c00983af03ae0e96901857281e737dc8db8e7b083603ca137c96712a2461c4a240f38fc21354151938b08a6394477c8e051c523bac6e480f301620d8404b826e85db37dc279801305da0e9463f8cad230e317a1d2c2ed074a37dc2798013236e172c14f82a304fe047c2ff81d7273612a42f683b307560fe2254c4a91fa216c43578e03009a014c1b444a9872e0c0443e846a87f330d42d08c1e8767346c84443a59bee1f8426a84f3002612a46fb87e109aa14e48db8e7b083613cc00982a303ae4e2c2b6873708a6128c1d983a507f1128e71480dd1b91114e02680a910710fe63708d971b9603dc08586590dfa114c22883f707f20fcc8918d150e8a3162214c3111c950bb66fb84f3002610a426384a31bee13cc00991b7053e0a8c13f811f0bfe4e6c1768fd10b621abc110925f11790bb622384f30bda133c1cb85cd08d621f417683a9188230942d0c5b92505128e2148df709e6)) (q (ReplayFast.packedGroup 6 0x1546fb8005082a416415190c70112123429287bf03e1022602a8df7082a0a8c863800520b20b9c044810f02760c2c00e8304821f0b9c20a852903e60304865869a8183146c28e805302a5022615190c70112409c97e4089843e14a49a5808903e6137434d409b857e134a02ac2a3218e001402a85030a02025e2ad92dc80ab431c002829f0bd209bc0e3821f092613cc2da8089040e409c03e855b00a90226249852926d20f8415f851e80ef484495686690559002e9ad85ea800b0014044800b019608842d682190bd616c49e3828d1d2a0a8c14f82011ada30f420a80671cee4b2c1738071913e015e72d8e311ba6015c6c5400b81120a8c0058071012e432c2bb808900ee0014060409781120a8c00580051d2a01dc03887790b0e120429590a30c261a6a038c089000a3a54151829f001601c410f8077012e15dc04d80c18bee11e4703409ba34a1384336409789d21de42c384810a560e5c09d801d060101de2c181f280e3087c7dc90e1204e08e4295918f0a0e0db4319400b800a37dc20a40058546002c11080890b0217dc2bd85ad000a105423c860080c739c41878e7480170a8c0448581000a018c0054033823216d4362848f0275002e10f808903fa3df401980ef03f241147fb85850af616040028567051a025c20a867d08da01dc2fb8479087e01c40058bd114a22c444908bc902ce03246a5407180e2394472780a106ea0562038c09d021e01c46f681591c51025e10f808903fa3df401980ef03f241143328ff70b0a15ec2c081d7024e0014146841500ee025c04d80c10376416c236929f1c4e0ce41b9801d027a04ec0a084f118262c7452e892d17da2f3c3e58bf8837711b42b385f7087e389c1b981bb012a02746d141bb82b23b8477e929d1dd505661de86d90c4a4bcc0038dc28183276c4bc89d1139e26a43d89098813711b414685f708f210fc7138373013635746b481bb08a5026e445929f013638f47088de51c8639146d08e3701620fdc04a8796812f0224002841500ee11b414f85850af616040fe8567051a17dc23c843f073a025c20f8279002613c406080e502b2002c5e88237155905660878e4d1c26379c7288e4f1ca60924614410f813a0fe432e86610c4a1b74979803d0cea00941de8ee08183222c060809b0846002c5e840c19c7a38446f28e431c763684720879d1c7d026e04e83f90cba1894979803d004a36ba04bc8451046200c3e187871b3620da019c0890b0200140198063853e030420a4033800a02242bd85850cca07f4077810f0b0219f42fb8ff703f241142b3828d1b7210542368479037e00cc0ac8d3b00c6002c04d8d831a663c7404b409b9a5e355c6aa8f1d01360eea0acc159036e0a7418882491dbe37fc7738e23070202ea14ec3691dc23bcc16984a3068624e20dfc369037e108c6a88d311a92002c81241bf9d320c4474f41b7885239420accdc30622372209ec0331a76018c09e80971a7a351c6aa809b0d1104f669d8d2f1a5a34ac69c80a50d11043e04481fd01de16140de40ef896a184a060c0f92649025e04b8fc880c706dc0df8d70800b022420984f509ee04f406582211ede16cc2d682190e4a0a7c96f801f1d2a0a8c4348c3d040215ec2c28067049a03040098d43054a06f416282e705660cf443e800500c60d241f786df0dd603bc121810f1a8235ac6c18d331a9a3564058860c821f05646f78e151cfa02ec6d240ef93f6283c50e8a0507ae11247d840639cbe38e47528dad1bea357c7428e9b1c2e02740c7810f0376018a060c24d0026350c0de82b30efe39cc12182d3014a24ac7ec830f0c423bc47128ee9018203bc7e6423786d20b4c1248708832705045e7416f9d963b241868d72827b02242f484f7027a087c14f813b0546007408d8201046e16d40b783e8827b3a54044c193044208647b780cb053a022424185b3051a0a8420a87c916a20efc85f813c853b064c14e8f6f0112088410c85ad019617ac1518d6d1cee28944f8880b20c90a760c98f6f01120a7406582a1082a140c3af83b3053e0c2c2fa826509020efc3f9844716a242fc4b98c7316da4ff4652429d832608842d8939906260a7400943138326088410c85ad1ede032c04485eb072a0a8c6b68e77144a27c4405889f23910a762d885ad0b66022427e850308260a7c15181fb09520a7400441938112049c0c982c50626179c30981370c3a24bc4228c1917de2f844ed8a5f003e3dfc0f287c10dca2f4432387728c3b064c2f3831305460a7c0e3820700fa02b476c827e8c27498c17145e7832604e417382a1072b3cdc20a42a181120a82189c19301120a3425a93050279064e044819306260a8c14f81c7072a081c05682e917de2b8c5f043958626177c20a82a3032604e40d181f305d2004a189c0890626324463983d707290c4e6fb81938112064c2ef9305082a31e425982a3053e071c1038f7b00f2087c97485f7230a10fc5a890bf077d0a7645588b910f608bc46541f59f723eec14e419381120c4a089c4d9277502260fa8193044208640658089054635b473b81128b9b14ec2b643b3844208647b780cb0c2507d60c9822101124c1448482a30b621ed40fa830b0fe62102089cff10226265219bc667042e1be20c9c61d027202242ef841505460a7c0e3820700fa04dc7bd821f015a01d42a081930866) (ReplayFast.packedGroup 6 0x10fc22c827a8b034d8c3b144a79bc6129c84a42a18baa11841f18fc50c0a102c07c82a08afb16ec88b4551846e2b5462b8c5318de31a459f855124de15de108869d0b4d154656a8c7314da214c59f454d890a0f5c3ff45278be2445a290ca4f123e2aac5c48b9f161e2e9c3e58bc08a3b23ec4b9896f24da25a2283cccd189a2bfc6498a8d12ea329c3e58b6e89e314ec36344eba21a1502189d2bd062513a62f885ed16d90e565e18bb7072a2ef2272cf411f7e180a26ec07b05161822269c1670c3d133e40a816d08b602347ed44bb96be099c57744a982fe1a843cd44a78be6378c35982f3147a099c51740fb81b603e407d860489471a840e6828b003a39fa24dc5290585126680d8600829f008c0a74495856e1852199c5b30b5a3634159849706664c240468fc488cf030402881530e32007a229c285085510a638e87628777164c2f883bb16c5108e2ad85d3010e4ee43014207a28a17bc2f882071fea2d3a103c5f10bde081c51a8b0712160cbc5a5441f8bde17c42c9822f166641a4593441b84ce2ba21f2d129217e16fc54a43d196ae243c9628b0a82f7035497c87f2805711640bd802b06ae40b21ddcb2f20d22cf21d9c5ef2259070622c843f03810e868c9818181ae022c0c09370873b2cfc88a8ad4872b2f049368a4e86e7032464f436d80b6345a1add08d1fba14621a4c1e91fd90cb686593190b0d0ca65b2816715050a7e6a9829f1c950c8e1f285ce8627501c664430b98e6169459f4057892a015c27241fb89324eac0fd4307892a210a182c2bf1dc90c0e6308c75075a309a161d35303490afe15f82c318d10bf69fb8c570192251a169cc731896470c64840898a4e3824044851885870b2c1678c42857f0b341678c2685471f640b388128543100c19141bb9e4206ea14fc30d1c990a762dc90a4836f06dc6a94209811601e4104427fa212426c664427da3064f7a13ac4a721360b44623426fa7fa325a11cc4cf18d108de2f785f116a908be2f785f11699081e2f785f116a5080607b8e2a83f70ca470441f58bde065a08acc59059630d2068ccad059e317a038c2cd059e307a004c009081e0012004c0050822002202ac7af0471014e026805300ea020c1e84009a5d20a8c03882a301a2015430d81fb022a42340048ff703ea0da20fdc04d00a6199c0218369221a38620fac2b11c320c0c09c91b88013423400282210432361400f82fd0b1e0da40548008822b015400282ff14a6087c357937680ab0a8c0fa805504ea001202ac1f5022a14040688433000a175402a821f03ea045428080d1000a380c0fd83e1054646e42c7869a83f7380c1f2885108160a8c7fb939b06d101560fa81150a0203440028f6f044216cc2d685b104324b7c219840b08ca0a8c9cd805503f6212c23340558a02004c6c982c51cee4eac02a880b0402289c4fa8a13045e286a100c7d7225107d600d80750106199c0218725221a4e0c28182e30d35045600285d9022a08dc11081f5040e046c10084eb0af60a8a11bc0050bb2484c2d882a3053e15ec13e4115800a17640688237040e04dc08d811524b508de11092130766140a103c21f047107f610f866c81a34ba4002841101a106667028edb044e3a7a068c2a3040e07f400280d1043e08dc13790f503320a82137c2bf000908de10f8237027243d40cc423785ce08da068c50107963dbc11082c301a216c414e84bb04de361413f4207854607f400282d3040e087c09b813921ea08e2103c00504423dbc169820705fe0b7c2328c790085081e00282d3044216cc2458207053d0b4e0fe850305a6004a174c6670e690b4e17381fd07960ba2161c2211cee08646b642bf826642b444242a1a372498c181426f810a09ba14ec3cb05ce004c44f81f91e1d07f697481fc8403176435784ee83fb0a8c038c201000a07f4038801684f30d6c6d341938326178213ac201002d064e3a987590cfe19c40af82750ee6064a13aca5d028228a2137c9df225a27620c9c193155909261f1909284731c6c00f423789fe0f2c34d42078bb20e8420541f983f20ea41d789e883f328441d589e2837f1abc27e41bb983a2f541d68c08828b047494692dc80ef06ec6af40718cce010a02bc5ab0585015617384831c11002e6ee92dd09fd001602a80050a460a3402b8145019608847b7800b191601dc151829f0b6616b42d882190e4a106c20a82011ada363400f905900ce39dc1598070828b015402b80050a463a54151829f037e15442be854d060e07e40a28507207a1a6a0fcc05104ea431a0a2c14503e2126c09d41bf818201447d4815308664aea02bc00500aa015c1108f6f0432148c74a82a30af64ae406040578a463a54151829f0af603040288117218e3ea400f8275065a1a8a02ac0550196001414682211ede08640df81f919160a8c6b68e77082a416414f82e726a2227c20d805683f3001402a8221037e140c2928219271e120c8e68500837f015411082190b5a16cc7b780cb000a17ac209829f083606fc27e80d10a4a4e3c00f85f709060b7435184450bfe10f20dfc055053e0a8c0e382210b5a17ac10c85b11ede00140df867d09aa1464290852902fd06fe02a829f0442086406590b10b5a16c4016800483773a6c1878e9e82b316ec79c413d8cfa13543514055a36e0152087c835158902260e7817e80ab))) (q (q (ReplayFast.packedGroup 6 0xb7424184651eda1404027807f206e3bdc3824333882a00ac10f802b0666125c21043338b621494199938e84f719a413d43c387ae30ba19cc58f0bcd0c4e4388bb713962c3c5ca85f10a4d0c160f1936082c719245e040b9869202e42dd84ba823714940a8814521fd00ae015841480d700e457e8bc10f3625ca015c009094601ac22c843f0056058c01c84810786004c27f82e7060900ae03584a3002605ec015831280d7128c438822119a6498c7d4813b0236141c96592d900720ce4354879d0a421e0c0f186ed00d61e1c2fc86508a0f088409384a30a0e161c82c80388a0f036403682e70e2617aa251c0090f6a128c210843f229e05ea210c03909d214843ce87830aa616ec37687870c8e141c29591390841191e0f186470e99154e38e89468947149482d8525091a08842c1873925b2128c3d685531ff51dbe3b78a4e8f4705046d6415993ea27ac4a6898b02b223ba39cc221026e123429285830906140481e472d949a28ec542931b145904165b4891516620414587470b995e25a40818bb68c93079429d856d0e6e1ce43948715276248bc54d46478c32191c2b681670a762da2323c6470e5a06548de870a8b1f00e427480b90f461922293c7b9149d09d627d887119a6049c03687c50b1e186c2f8874d0e2e1f242938c7504ea33123e4c9f513d6288450d93e713fd1f163ee8d1f22511f0e5178ad51592078c0ac4527840a07b429387728f8307b468347bf93e608344fe479d8f3a262a3cbc79713951ee65558bbd173e2c3c10885c7090a45b466d47a383c61e8c081936122ea2da23d1cb5f0f4632e2324ca2f147a23ec527864914f900569628103088e005414a47b1923e02e647d81e301711ebe5778cb528122d7a3bfc0391016272c3bf898a8f5b4314352817e8f4b17c468781ed03c628ea3a2c03915562ef45e1922f178112ee01c84e9094e39bc08184bb0bc9149e1d88c75212a2dbc65d85bb0a4d0ec60f6874502060ec414c8303075a1aac2dd837116611d1653e8aef196a1d1461d431380720d2401c8329059e13a418947a3996a17e465740b9922a241c05c89728f0f1e1c5b6479d9412289447789ff134a26dc3e589ea8f0f1e1c57e479b8f0e2db23cbca0913ea23bc4d293ff136d10863cb8cd308411e5e29586a52562054421046ed846e255c49d8953122a25bc483897324de0c6c2e286ec88431e0c0f1871d00d61e44108878710a644042104791957e2b245738afd0f170b2c3fb4787994a1c6c664406b96d22a6c5aa8b3116da050418d805b1d2201ac6d847838ede262a3bfca2513ea26944db81670b7616022a9cf570aa50c6611b8ba7176e272c5278aab177a2e7c58783df0b7204ac18c47138fba08be2f091290ea617bc2cd85f1045e1c4c5999159164d1dce4a38915120e16ec9a1476f945e2a1c51e88fb0e3629da3b3cae514ea483464f44c3846e2e9c5ca891f173e2c3c5d784c30b761e7a3afc10311f10efe1df8b6c8e9307943a2c14100b636aa38ecc5715aa31bc4fa8b3f0e370324a0446698dbe2d9437986688e3328245738ca116aa29dc652814102ce3a2a376c4890dd91c2e02d8c488e1308440b246ef8f5a4892142cc6105a230ea069c28501a51bae336884d060d115613b8012821b05b422a80f90edd03d62ad852908cd03c689780f501e2156c08646d389d22bfc6498ccd18ea198410883d70b92121c7f243bf877e25cca088ca48d3313a43b486e716923b8c00942fd85fa2cfa206cd870ba61032273c5d324024ee427345cf88464bf2127ca4f176e2aac587824f1781103622c843f081a4f2c9d9456f875e15ba20dc41b16ad084e10b88c101ae0234957821286932cfc56a8b9514da31d4185834886532edc2e78699065109f611b827c8513175c14446c790e213a459f8ad5172a0c2c2c046a9846e21c45db8b65197e31a457a85cf1986460c2e382111e7d18263048bb685fb0bf456a469b9102204c9e288a28d13225c7b488808cf3125425e467592de323465092d1196919a64b48c9d190e4b44657466598a6315c9688c608aef08dc6658c9316de31d46628aff0cc20f5c2bb466192ea2dbc84a8aff2782329a11ccbb70c1208e22c3c0130b0e21c411b874d0e9617cc38b86e30d3a19845db8b9f1dc62e52330c61521362d9457a94111939181e82c84ce834313940d084988ab307542b2445d8e261f344468b3887d70eac1f5443b842e10fc22c848108760a0c22e443b8fe2156430342bf88760cd48ec808d01aa10da111c2bf044513e600982e7079613e415f8d231e1e3c8418193f5189910862108b688ca32da44b78c8d19422be462487cb150d12662a78499246d18765858b570206243a30dcb6916922cc45b293e7167d16ae6468c6f2296312213dcc87213231a20bdc459087e05ec21b85ab04f517ae00982bf0bd518565b4896f1942504457c431984220c62306c237176e2d944b48af5193a4004304cb6504ce2bd22f5c4f91ba6161c71880dd1cb50ca66618cc5197e0ca48de45e7976e330c5b28af526de2a0a194c3291985173e2e78af48bb3310c6618b6512d22bd464e8a830f96321a210c96f191a32846248421150d173e6618b6510a62a0a2d3c3af075624d22d2c5ef0be22c1a2c7cbb7177a2e245cf93e71729161e4b78953128e1e0c4b445838a3e14642af90c484f7) (ReplayFast.packedGroup 6 0x10e41a7834b06a21dfc1a688710a06093c1608da90bca2a321a6c5af0d8612f2181c205067200e42e984e501f60c641a984e906920d342dd85392402099418185e5149d0c0e27481e5217a0c0a1a9ca8d16de25d46668bc3194e059c06481e31c350d3601c83490b760c64274834d149e28bc2ed8a3c869b00e41a485bb063213a410281e523da0c0e48f8b0f17820c0c5d343398ba605ce249855b0846173c0b9813d09dd0cae243832582560a7218dc3cb0376342218cc205131628944db88ef129a2824181c1670192386a0b9c0870ab6124c28184e682cb27ac5048a1b144a14444fa415195e22b442138ac68113121c2448a148057222459d4015801200ac00a8165082a00e40448f37112211748c085bb02e601ac0a8823106062a6c4838ac915ce03248bf4303a42a05ea0a8c0390112460422e85bb02e601ac29784e902721a94958815106062a6c3c88906860705ec181831912de32843c58c16863308442dd8489277a1c8434686f726362e9c22f891e86072da45a48b551646050418d82cb05e23aa49408eac82f72cc449d8c4917121c6c6194173807213a45128a21134a26dc47789cb1412122410880c90df5059600a8039011213a4015816502f60c0c43880c70d921c7c39b874502e62be457e8aff03da17320b9c03909d206140b94303807205ec2748533027209ec13f8ad515de241c57f8aab159216ec0a3427f807213a40b9827d0b762e544a38c7518c20c0c0f6902084fb1b243b186ab0e3e1a1488a874484f7443413ac501086505ce59f85bb02e505ee04484e9144a28844d289b713fe27d4244821107ae16ec7a14165802a00ac79b817b00720224274845d230216ec13a806b093612240b28adf1536241c57f8ac909e22b9a0b2c165042205042448eb70e4214ec34b866082cb05945b442758072289451089a50b4626da118c32516c9083634293f6830b16e4364874b0d1a1aac38f870f0e8a28fc13f417389d22da45b6816596de10a491740c7818e2d92092c15119a64cca082c141044e17945de40c79986331465f8af50c12131a00ac02b0a52031c82d8105055a04940b2818504ca00244388173002a17c41068af515aa2be40988ac8841b02244388211041a17c40448211046209ec13e8c3b127631245c4814104e909f616891771f4e0f5c646427b98c2251c88b8b94846328844ff89f50a9a27aa106ca1b197e1c2c3958bb6802b24545b28b5f167e2cc458791710d561c1c00a41738fba44d40b941858a9e48dc7fd85a9204505ce0158105018e04940b981650fba17843a9832b002505ce0b28b3716862cac10682cb002505962a78139091a449c351410582e60414044802b018e0ccc0b28ad522562b7a0b2c52920b64c8410885f110e21f240c282310e9a1d2c38b86e30b5612140b29159078508c62f88f69190d061610885f110e231bc6308c53060631a4242814106e21dac7a1868d07e608c20b9c02b018e041419993210c35041601583330841031e015817306720ccc063827b10e204148c08089046e06144b78709120d061611b81850d1a1c7c13e8adf15ce0c64577427d811208dc108827d069a0d4c0b28c8c86a708dc0448211063209f21a6c211142632d46408141090a132c11883f70fd509f60b28ca0830b022437a8675090a4ef456f8ae725a22bba082c27d167d031e015817306720ccc0c28009020a031a19cc17300560ab42a78445069a13fc09c86a306a64e3a0c2c7dd00560ccc27d81851a3e178498a8752830b061459943338272505a0b9c009067205cc82c841b066611741928089230208dc438857709462be41c88ac8894708dc108848105a23f0c242849b977a3ac430a44819712176c4f5445d8aa62e5220dc339046e05cc438905916d22d9459f813116610f464f989fd27ce287a199c173005614a419985f6867305cc82c87128667153c27f8778865720cc22e41738056416409c849b02e6002409c8c8b065216b424c8500865304e41104325993a286c4b48cbf15ea1c6c5db422d845a2d7a18cc3df0f3d0c4e081869284eb040c7d2422d975e325c509896101921eba0c2c5ef228905ae2f786c8820b17c492840c78fba0414063816b030a0844585861d1d8905ae551816b15d106160c285e10ea21a2c116814117623b1c4b14185975232a43e98b56818f1f740c280c7154605ae4808ae102d62b5a063c5e10ea21a2c13a80c71732099c5a140c78eb61c343a986f50892353c1e88267018d09d664c8b4d26362e820c2c41b1751041650188e7136227e431f8a0a80570024015408981122b7c2e28af88113171c2e48c8c80570ccc044803900560c4a06cc0b90efd00ae08292cb0056125c06c8089066600e410c81850b6616b496f820509f60ca418c87190b721e0c2a885770a3a07a434c80c91c4102260828333005608642d885ad0cee07ec044832b064a12a446788710a7209d41038237063215dc8f6878284eb4164082c333020a09d401c83138efe21c419c831284eb0414199802b0b6616b496f8677040a13ec21082751da61f22210c4fb0f890416199802b092e108401c85d90a421e743c1806b03c604ac2f18104884300ac24b8333043216b433b84a9040a13ec21083190f06087c0368da888430ccc01584970e250cce004802b0666087c29882190b6216b42d984b9097a)) (q (ReplayFast.packedGroup 6 0x3ca05cc11b000a039427480b913962e0c5ca85bb081e2ebc3a583af0dc6422449381e5149d02e608d80e5026207b40b1814d14aa02e20a6c00502da099479b814c82c704c40f6811b01ca13a40b181850a6604e40dd857321121cdc3a085bb0d2a1acc1ce418583da0814274831a82c7010c002816d04ca055c0a6c4e91e9616ec1a4413182360394274804309160054103813927320b146f589f481cb010c24580050baa156c21192dd0d460394277411b808600142ea80390926156c21184ef1cf24b7435180e5818e036606c81cd051601e410580e508024c1a072c13927320d543d940d985fe156c43384930baa0984203860e818f0bfc2ad92e68087001402180c7212a332c57f8b6f12ea289c5e181410b8e502410880c9194e04347378fa4818f010c06c800501ca09ec0638bb7161e2ef455589cb0b7217c424285c704223d0c0c292ed174e0f645ca40c7800a010c06c80e50c0e09ec29a811b09d2054409880c70b7205143a6814d243614ec093827d15f104c65108a25143614ec2dc814d0e99046e00280d901ca181c02192ed066608b411b82310b7217cc0a8869d005607b49b0877281cb010c06c800501ca2aac4e581310a6604e408d84cf04fd04c602180e517122ef458785f1176e4f645c140e58086036400280e503da04c429981390236133c274827f15aa2b2457785bb240d04c60f684f902da04341328871046e3d2a072c04301b2001451089a5136e23bc4f582670422039429981390236133c5128a13091214ec9d7810302c206a40d280a903ae082c9f481c919d903964db85f11442286c2dc813113e9010e06c80050b6e00e402180e502c60cf430392ed066607145dd8aa9161a2ed45d28b930b7e3ed4242882c838b071457b8a990fea24143fc8aed15e62b9456985bf1f6a040c1ec87a7200e20ec3ad83d303d60774135870d08963fcc23b41c58b8617843a987510d2a1a2c0e281f726364fdc1b9896c83ef170c2f087530ca61e4c3ae86b30eb61c343ac87230dc22d745b38913101e2cf45a9810327b60f648b78ec5053211dc136885a838b32f43e98b6282c7010c01c811b077642fc8968af681cb010c4da85f11346287c01c811b22ae2862021c039000a010c07292ed02c503960218039023603942f8859316062c148348b0a82c71694072c5b70e961d547978fb51549010e021803901b200140f6816325da0ccc27d91450bde17c46878a91038a03920b1c04303da00e400285d5023645142c9841f217611848ea411b86660362072c5ef0be233fc0a08b4e8087010c4c79137134d010e01c85b7000a0394976804281cb039408d8163133e377c4c641638b863cbc894875b0be21c344d7882111ad010e02185f103ed046e4d589e311ba24dc4c940e581b200e429485b7000a17541f8846d0eda05b422d810d1e6e157c7ed80fb066601e407284fb04161e1445d811b02c6169485f8aa3153e2a840988aa482c707b46fe8ed71c423b540588419089e192c05e411b8b6e07fc4cf8995133226744c985ef02610366002811b099e00e406c8a8d15fe2dbc5138bc31cde33340f184d281b3001408d84cf0072081c06c8bbd02c6293a06cc0050236133c01c80d882370054101811b212a332c57f8b6f144e2f0c737889a8237080c002811b25da08bc5878ba7172a16ec9e2422f802a080c103800502364bb43b781e5045e1dca08dc203002a081c102824f161e2ef45d78a4f15562e242f8814103ca0eb484485b919e2046c5db424f802a080c10381ed000a1dcc10285d5045e0f8c96f806d076108be116845d046e040c2dd84a6840f081450989a5136e23bc4a689cb04ce040c67093e88407005410182070b6e08bc356874b0be22d7451d8b0d0fda244a117c5b70eaa1a3c7da872d19662d9c4b683051775081e4e489b51422268c49b88ec840700540028203040e4bb48a285f1045e2c0c51888c5161108be10285010f49081e00a82068407005412741f78e961d5485f8fb5133d010e4d685ef07c900562078005802a010c00287e70d22155415680fd0342002414541a18a5e01ec0fb81cd0f0a069c1af858a800b001420a417394262bbc5d78c610b76176a0a8c9b7122a2d7c5b78b65161e040c8cf402b934a00ac4774145944a176c57e40058086005479b81a1000a00242064005802a010c0d08f37000a055c438815102e6002427486d3028a0b4c3a585f3090e1c3c34e82fd22b20b020b9c0150086068479b815710e20014004860c82af174c99885330272217c8e58393058505462748b3f16aa16ec0ab4145955608442dc8481123e2e7c5e08ba70b92121c06483df1f2100ae4e594111411001600a8043000a05140b99321005648140a8402b8b8644a42f885ed005505ce41e8145802a174c0b98042800b4cc40028039027b156c09e81451fc107fe2e1822e83433cdc2e984930a52156c04391cd20b6480421682f882e7124c294855b0a3604740ff4043801200542e981730342010c6ee850900721b1c43880390bce13a422a4173802a080c0b983030efe0d2405c8b0f22562e7a181c33900290b062408ac882e7174c0b98038827b04f4281424fa28a3b342f886b312ee269c4d7832f11ad080e10280150ba6361c19c803909d213941818497225e116421f87f3040610349d98fc50a72099407c93bb25d6) (ReplayFast.packedGroup 6 0x23bc4e58a130bda15f2070cf7b1281016e20a805b0072036409c800500162284093905b096614ac1029293144a17b40ac405b800a036409b800b0cce070420a402b8bf6213200ec9eb13ea289c5048a13003a16ec2f782ea801700ac086800a8057001410b8263023a199c01580e10ba6016c10e80d907c2152c336884d0a060c1a070c02b000a085c131811d09f6016c0bc8039236a3dbc093819b2526022202dc02b000a085c131811b00b6038208dd133000900ae00282170252174c08d802a82530014005866704e902265128089053a286a086d2cb0829007650489ff0892284a005c005042e199c005801d04c605c409482ad0d221f9c417810d088904a600282170016174c00e811b05ca098c08e866701b204a437583e082530014005801d042e174c281811b8a6604e42458678805b1634884401d8016001410b8263023a174c33386af0b6a0fa400e866d005a0e82015c5d3000a085c3338509091600ac2da82b5235a4e3c1d040e1842e0e82015c0051142085c09b83a1027a4bf2005c005042e002c131811d02f200e401582ad0a5e111451c82e709fe004c19682231e160d1c070811b1e1a0e242ab8e5c821b14bc2fe85ff058d00ae0058005042e098c0bc803902e2047408684fb0056046c10b82630426096417385ea82374d449888ed2821b14cc09c84eb0489038693e82f1194246a4664402b944a0594513853b1441002e002802b001611140708f6e8017001410b826300160e8402dc1171edd002e002821704c60474036802b0cce423c291854f02fa054c005801f0a32075c7e392b5085e21341598f5901ae0f242de825f04ca3dbc093810d0236016c0de893280b706f45ea8abf14c6305c02d87a2823706f44ef410d821a185c08d81bd122d046e0de8192821b185c0de89b881c3085c847810d1efa045c0c040c7a38a0a5447d810314f9002e2a7852302aa162c6f483c108f6002c2298ffa8057001410b820504c601b40b0811d0056031c07d80d9024e038207dc91f17122ef45e18aab0e92293a070d42f1a0a341c2f98f3b0ce62a1c7918a2e81b33dbc00240c7931627d44778a0913d625342dd85ef06d900ae10b826302c200ac7b781270fba081406385b70bc21d4c3aa867f01b22e945c3891d03ea293206cc5b701c1031e3ee85b70bc21d4c3ac87550ce2031c0b58766818f16dc3e0874a805700e43ee816101b2140401581271e2a0b14063402b840a322c015801701f644a2079d42f01e6058412e82651a1a3d2a086c21704c50416102898b11de27ac4a6805b1b8103ee0f48d0e81e7039448f8b89177a2aac527805b148503960728a8d15fe332c0f181411d2503960f68dfd1a1e3a4c6868f3b020a28ba070d1c7093a2912063c0c701b326fc1d989c4818f17843df87530cfe1b84792897f1efe25f2062c25f2726181205cc55f0aba0242035cc61195e32e46408285062d010e39486c90b761644639830b0a1500ae50c83d113d1005e4c1897b20d225f200ac2231dc9001600285d5002a005c0158461276a18147e280f90189005e83f8725002e01e421a402b802a001405c8b51007201ac3f386910aaa0d642238469051608e40158013008609dc363404383423d8a015c01500d60d6405c80390fce111c002840f0d2208e43cb887104ca2d4422282ad0d8e0384063804300562aac517812b0f8500ae9fe802a818f2bbc1378b5e80d702e401c8005018e11742078b510baa01ac52a8455046101ae01c845d0b7608b45a8877f00d61dbc07080d901ca2aac08181e30ef503962dd82112276059c2c092bf10c903662dd822b161d031e00a8005081e02e401c822d16a2175422e8445055a1dfc03580e10ede16ec06380e5042203cc89d80d881e71dbc22388250c09039656493f5157d038601c87b081b3031c2dd80d927e62aaa06cc16702f603645d3810303c6187a06cc0c90a19031e5988b5523a22c8a05cc015000a175424c9287017207346ee40c5a1a60a82061c52321d902e600a80050baa1264943854f038e073496e84ff02a9010e5878915222e2d7a015d117174d005600480050086005401580f3007213a484a8975178633142dc9117081e32ea015c02b002a001405c8aff16de25d45e1840f19760c4c06180c902d2329a05cc005008600ac298848b0baa00e42ad8423239a4b7406c84ee80570054021800501722f0c01c802b01e502e600a8043000a02e4079803909d2333484a8b6f12ea313466285b9090e445c65d876d021a14e463a8781194d02e600a8043000a00ac01c84e9212a25d405c8cbb222e16ec63a40b9802a0014021802b0072289c2ea876d021a055c07d82051e820d4a015c48b0baa156c21186a3018e13ba00ac043000a046c05c80f309d200545db845517290056072833d023602e4002804301e613a400a815110e2051436485f30d561cdc32b869d005607b43b985db02e61ff457a8ad502060cac14b9407243642242b6826904d60b541648129074e0ed444a80c501c100ae4d2802b04a24fda072c005008602e4079811b01ca2f045db8b89280e0b345c140e58172046c002804301e613a4072815110e21d2c0a2870f0262176c5648af520262b52098c8ef13d6051c50940f38926156c2118e7881cb1db408685390ab621c45a8860d0d9217cc3b187370d3a1c9c1df927f2482)))) (q (q (q (ReplayFast.packedGroup 6 0xf4003809d1c81062e91181188303022c0c04187830e07b40f28a40830f29ac0f18b92830b42dc0e3818180f2082a0b4c16911662e720bdd28d02f505f689f867d26d505ee7cc93b922bd05d644f8ee082e716e42dd89ee82e3509c1c68fc482db01e46ea416b80f640aa0b4c1ed11b105969f681d31f31058e46988ec82b33714699830d1b85055e6a68e29061e38920aacdc51a660c3c6e44153a142432c3004151873618f20a6ce9b07063a820a5c2a31199051e0a381e31f55051e4c181e91431051609c80ca820b0414065413d8752079a09dc55922bd04d64e289bb031626f2098c9d10892274a094c533092204d425e41218892230a026c5f10099046e2469390822f342c684404d8b7647b43b485390de2013208ad0f323dd04360958314820b174492280e1842a0384a1540f3859e03ca07dc5d1024208ea072c2cf01c903d61d784710e7e15aa072c2f10b8a3dfc7c786e5088e1c8c0728600809b457c1eb804c81e737ac2cd859d22a6129206cc5d701b1029624f8c2105a20292078c1bb19760e3c60e40e58a724522071c5291f1a383a070cfb7048103661408d1081a737b41008de08037006c0d540c78bae3bfa052c2cd17bd025e1788a8480af127c02b4089824624f202dc21700b5021e14880048103104c0024071a4420012035c0a51ebd016e027942080af0b34009405580e20452026c4471f61010e0bc8862806f4014782403383660a3c343401d98da31441788be280370b0c034807b030d00562ef8004801735d47364005800a4f7400292e9042a002c00d85dd20ee41fc13280150fce49e41ac8555231a0524230801d055a14bc3a186e9088a0154028804d2232075c00982e308060cec2c282ed119a441440f401d8bba1f9c065801d09a20ffc3ef401b8016005400d80330829006e00a8005003603c420a401d8aaa0d6401b813a8037002c00a8359018e498c00285d707d23ff200ac00b018e001410a85d7050e435c120400b800a4ba410a80e10016463420780150e8608848728805221a049c438869b22521654043401581c2002c00285dd0292005409d80c6802b001410a85d701c2002c2ee8681003a4ba420790ab01960f541f1847516a24f7c4408789103221fc439882b0b6e5002005c0e1000a4ba4063800b002a04cc3ba80f500a2006c0409111101a17d429a82bf07aa038a00ac0c701a60054813401d8926144c02d401581a61a0400280e10292002c10a90ab1052025c1ea880d01c5002e00280e1018e007402182150bae04cc00a86e9270204e4144800b0b2e0f5402b4015818e007409c80050bae085479b82e501c204cc374806b00864e045a880130aea364c112847d0c0214e406c80148087010c002406b803a031c09c850280af2d4443893df107a1d8c4a38b3f0de61992021c21522d5007600282150512036c06380e125d2175c06981490d02052c07d902701e61ba404b80e501120f541f4806b0a6219b402b806d0a721584048804308d618141328b5127be007441e8947172a040c6304043840a010c057401d840a20f400e84c306a636f453640fb818e034c00280e102964ba410282150512175c26884d70b6a01ac81384b3082a361c79a85f70fc20244036847b015d03ce10a90ab1ff9010e1cf804281cb122c04484b680872d4410280d90632010c1a940d98b6e0362071c68927be44a42e0886a8017020c035846b0016180206cc0d92251038600285d701a6031c7db942a81b344743f740d3800a175c3f140c781960012060c5410df102262578494810f1da414e86550f1e202444e88a71f662072021c0431f45016e249805b0b6901ae00d83e880b7021c216913e80670ab423c87e6802f01e48dd400b89be4a62002c00b0baa001410b86670066005c1f18461081619b439a4017800a085c131803300b6002c2ea8005042e199c08e817902ea05c48db801f00721ac41fe91f510a219b415b848f0816092c7b78127033a066c0cf85f7088a0da41e384fb2526005a019c00b0baa001410b866700d60f8c0198f6e80d7001410b8263000a002c2ea82170cce3dbc08b86b10065016e207800b800a46dc0054017944a17b4044400b882a0014333806b01b2002c09983e71142049c00b803900b6085c448905b2642068c1fe84fb25260302035c0170072016c005800500d6036409380d301c6099443880e1018e0432071c00500d6002c2209019002e016c06c80391142049c438904902c2038c28a8205007213ec072839481c728944c5894d0bda3cea069c0d30cce11644eb828301c5038607d8cae80d7001402d80d90016005c01c80f3042e049c060887101c209740358265018e03ee4b48bb70eae330a063d21b1ab62f0435580c681c321c4093816101c2111c03580fb2436356c4b9837b178103ee4b48a831886330c2f6819681e7034c82d843b0a6d030651289eb143627d44ff88a92295005e02d800b000a005c29482730182215200bc00b04e6105402d811b0a460814002800b01b201b44508127042e116404384fb002e041407d942f1a1e03ca00bc0050236002c22c805b0a46021c27d80d911420814036913325261f7427d82050efa005a08dc00b20b61052060c005042e199c9a4815304ba147c06085fb22cd016e00580050cce036409c83db00b61104298832705ba0d9a086ca2513ea) (ReplayFast.packedGroup 6 0x3a62096cd5f1c72003c74f80990126000207bc099001e3a7c04983b7067a03da000c02f0db21b54312866b000200f207bcf590132003c74f80a71d4a3a8c26a87fb04920c22018c00f1d3e3a841bc8099012601f40228df5006203dc31b86410daa1c0c1db833d068a0d0474c8e9d1eb2105c22683f11db10466752938d1d4502f602e8e9c81333a8c04c800f00fa02f426a81d4817b026403e80bd02323a647a984d90c01046600780ad1d3d02f60078e9f0132405474c80ad8622357a04cc00f00ed018615992d3066a0b847428505096a429c72f401f83c2042a007c093015a02ac7468dad1c72357c0228021005e007c752800f260200f47828e5f03624a442bc80611d361e640ff84b510f218bc74281c9035e3a741be863880c3007c75280ad1d1a357c0558dad001e3c1494885792602397c03a81a109aa21b428084fd057a04c2007c01f1d4a38e40558dad015a3a34049807d00f601d431086230c4a1ad4317800f036202f4750806101323a64751857909aa21b48468565054a3a74282834306fe0c7a04ccf550562221c9c684e1116a100436240619abe00bc01080450f32053405180991d463a5c74280611cbe40a406e90cf1c2d01860e284b5067a3ea40c48060817b357c010847d017a1e64751857907960cf415780611cbe06240c684b51f523a1205ec40303423a8a02ec0dd0d82385a007c01f1d4a38e40558dad015a01d40d88119001e3a7402e8ea1202a100c74c81a106864a4c00981771399003e0568e8d015636b471c8d5f003e3a940d881191bea188c33186211f9e008403e8075057219f44368f7707e2100494980bd001e1b140968e5e80bb38e400f8ea50362024c0568e8d015636b46af86270cbe188c3178621005e01e47f581b3035e3a5c742805d020e03748668e1680bb02b474681b31abe02ac6d68cf519ee07740ed81e100ba37e406c91171bd60f245ed41b181da03ac75081978bfe3a5a08cce9b0c4e197c3108fcf003e3a946af802f1c7202ac6d680ad1d1a024c08c837d029a3a740cb83f11bea00ec6cf8e16832f11f42ff81431d2e385c147867a8233188402280a31d2e17fc75080ff832e37d200fcd5f015636b40108093036204643cc803d02323a6c1c2801f1d4202b474681b51abe00bc0558dad008a38e4049862101fe18dc0738e168233007c75081b11d3202b474681b51abe00bc0558dad004238e403e80790806428c180838d0cfa130415284171d3a0e041a184ed063a385c36786d101fe1c0431a8f050a9207946fc401f9c7203b40558dad1abe0e1c04980ad1d1a06d40d8802f10ae189475181e70f3207dc03a81ef0802101408c81fd003d07be34f93190576087c7b841e7a5e6357a07fc621015a3a340da8d5f005e02ac6d680451c72024c07f81eb0c6d03fe04980ad015636b471c81b11d3203fc03e807900f601d41c283811d363a7415c883f08620f1400b8f77080e1b1207fc6290c22188c31786251d1a06d46af802f19b2397c157902903220d0c06e81ef1d3a385c07f88571b3e0e1c75041b183ce3a6c1c280ad1d1a06d46af802f015636b40108045012607d431c862f03ee06c40ffc021252212d417192630312018419e81c483ef01146af802119b206c20face3903d703a46fa41e7815a3a340da8d5f015636b401080451c72024c03e80750562221c7bb901508023a841c380ed03621b1466c41d59abe3a7c03b83111ea63a620e9c5cb22be406c30140e3800a172c294932f268e156c10d932b0c06038ca1a81a30855073e72680e91c0107362e88215047a3aba094d1cb025105f64a882f112d9047e85e91fb1e7504762e586010c06047c6fb84fd092604749b5817d02a24eec89981230d4107261a582e6838b12d4173417985520d0c85c862d00bd05de2a0935881b301c400240438a6612340bc938f00864e4442a40718026172c6a28009170227740bb8b2100e2085c2e58013182a3dbc6fb8127027212b486b8a610b6a03640f183d5157a3c8c5f183ed0dc219ba0bbc1cd00122e040e28abd04ce27744988013020605dc14a8a610d5a04e4299868f039607220bbc009170227740f18d9902ee30520e6c081180d072698d8c14838b104c603801313ba00240a28b8112622984102919a8383004c002800916ea27440e08bed1bee13dc5f881ed038a2ac40b281411d1a081409c8f6f162a0614133800a838b002400280131bee13dc0a2820513a22dd45f881ed010224945f481031c8d0476294934b023a09c20e0c00502ef0dac00940e382ee038c00f41bb828e2ed44e181e51491010604e8040835700d4025837d0c7506a65da8967020632b20d2d2271ef1068e03d80790515068626a90ca8237023403c808b0b0a4e1204cc09924d503ee08d8df70822274407d841313a904c61ed821f0645046e00a89de81f717a407d8601088e33946738cdc81f703ec1cc839b1c9a394c1fb8de681f703ec4ee84f7002503ee2b38131002613cc07d85650116073c08d40fb8bfe39242af8de701f6074c4c882271c7104c629c83f11ca604c40098e7b03aa13dc27989dd0aca1bbc24683571399046e1f885390dde27342b3801309e60684729813b023604c20d0c5390dde2734009853108da1f520cfc375067e1d1a0cdc05b0441036e12b80da832f3f3c35d83f707064dcc1b04193804a)) (q (ReplayFast.packedGroup 6 0x6600c802b1c31006615882df1c320064028808326aa221474283011d4613cc0048a550cce177401c814a80570ac400fc46507b60882007c191006d00360c192f2800300ac6d68d5f005e02a4746800d1d4238e4076800f1d3e11bc00f8379000202640498079008e3a1401f8189033a336402080330c42189c3158e970cbe1b7406d810b0e7a385c0f08770808f00bc076846f06f201240d7807324d601ac32f8625021607b4020403f805636b46af802f01523a340068ea11c7203b40078e9f08de0de400085b10b5a16cc049807b024605fc12d82551c2e3a5c023828f260500ae0068ea11c7203b40078e9f08de0de404c8093007e0edc36d865f021238e400f807901ba00aa01fc00f1d3e0d1474c801f001e3a7c03e833d0682218474e401f882e007c01f8e1700ba36b406e8e3880bb003400085b3007e10dc22085f5087a01d4036821f042e119410c8331003500fe0b68000803f38e40068ea101da003c74f846f012604240068ea101da003c74f846f06f2196437e8450801b02640078093015e38e40f5800d1d32357c0c986210c4e193432f803f1c2e007c084846d002e105c06680b11be9007e0068e990132003c6af81930c561b74313865f015e38e40f58e9f0126007c6d680a91d1a017400b846d014e042c0328ea480bb007c6d68001001a3a640308099001e357c0c986210d6a3a7c03a841711063a7415c8464807f003474c8099001e357c0c986210d6a3a7c03c80d71b3e033a00fc00d1d3202640078d5f0326188435a8e391d3e01e406e805d1c2e3a7406b8417110500366af8e391bea03a40178001001e3a7c04990151d360ddc00680a91d1a007c312926b1d0a048c01f804b09063a7201fce39202a3a6c00680a91d1a00bc6fa80e9001e3a7c1bb801f0c4a01bc01f401f8002003c74f821f003d01be71c90151d3600340548e8d001e3a7c1bb802f0132028c310801f00de02f2067c41711063a7205ecd5f01324bcc0208dad01524a4a057ce391abe003c74f809b8806040474d4065851e065a015c0d71c2d0006032802b1d3600040068e3880df12d4009400d9b5a357c010800f1d3e0ddc04c809319ee003408080af0c62193c32e86cd0db2075c979862100de3a6404d83b7027e0cf41a08e17261a3a7204dc045001e3a7c1bb8035012633d42368017082e026c1a08e9d0862385c06e80e7020e033c31b82692681026e049807900be206c05e406fa5e6188c35b86210d7600841a28e1f1ed20b5a032c02b1d3600040078e9f0152018474c806f003e3a8c0e2806501dd01be0078e9f000200ac74d80611d320ddc04c80930c4218a431586110dba026c1de806f1d4504061f880f7800637d2037ce3901523a340078e9f06ee00d404c809301b201bc74b85ff1d4a03dc74e93f1096a005427b92a881ef06d401a8fcd020237c400980eb896a336204dc001005638e40548e8d001e3a7c74d8377006a02642b48ea5032e01be132828f01460a6c40b40619c7202a47468d5f001e3a7c74d8377006a0264049807d00f600946db803d0982188431586250d6a1b7403085670ad23a942ff85651d2e141407581b926523a1428b8e9c80c3003c74f86bb1c3e0fc471c80a91d1a0ddc01a809901260ee41de8e9d08da050c70b804701ce028c01fce6b1d2e17fc752402b800201f4751840302264282000c02b000100c620284010e2100ae0078e9f1d4211bc71c40019d4200046d68e391abe03b40078e9f06f20264049807d001a1b6437f83b7067a0d041a28e9d1d324c2c430400d81321894979400180623a6c01a8ea10132003c74f80a91d1a38e40008e9d0096003475281b50ad201aa006ce9d055638e40548e8d1abe00d40078e9f1d42026429c802b001a3a62015c379004a067c19f88930db21b5c7b9815d0d721b2c0d782d9005a4ca2006ce9d009638e407680a91d1a357c01a800f1d3e026403e807b001a3a140d7874f00d613042b3856503e2004a006ce9d1c7202a4746800f1d3e003400f819d1f5212d4751401f9abe33640a78e5e801b03b401a800f1d3e0de404c80930c42189c3158feb0cbe1b7400f83bc800338e407680a91d1a00d40078e9f06f2026404980010c4218ac31286bb0dba49ac01583b7014e3a14152833d25a63a92000ce3901da02a47468035001e3a7c1bc8099012600041db83bd014e0cf42b38ea31d4a00fc74281af24d6003435f802a807f4b4c04d88ba801b02a47468035012601f400682a70c723a647f48060805702640078e9f06f20bdc1fb8df4800338e46af800f1d3e0264049800101523a3403e81b3036a06bc74b8ea51d0a145c01f802b066900fe0548e8d035e3a140da8ea51abe003c01f8e9e8063003c74f8ea106f200c408c8e9d057201bc6d680a91abe3a340da81af01ee3a9474286d925a6189401fc06506aa4fbc74c8cd9007d01be75080311abe046474e806f001e3a7c1bc8099012604b4310862b0dfa1b741db833d26163d62096c09925e504660078e9f06f2026408c86d90dae189435c86cb025a3a3405481e71b5904b60da81af1abe3a8c7528099001e3a7c9c68e99004a0cfc01f82a926520b640ae802c823302640078e9f01260edc1a0833f1b5a3a640548e8d036a0462018c00f1d3e3a841bc8099006236b40548d5f1d1a04b405380f71d4a3a8c74e938d033e) (ReplayFast.packedGroup 6 0x12ac5ad835b004e3b2c17884111681009e004891b0302070c05b80d5004d00f600181cb16b24e3c25f8b5b007717b400385bb000613dc4d78b5d03da14ec39d403980122c2201ac3ab135e2a4c5ac814103da4a240b28cfc8007001401a89af0012000c8b18030806b2c645ab8007059e17444d78215100e10445a08f7f0dca1c5c02c8a370e860adc6898276806710440024003800626ba018c36b16ae00145848b5d03da001c924803109420b3c58c40318b72166c2438f4b09922d6a001ca9316b20504001402f900e1422015c01516bd00960008ee91af23bb47658edd039e012c1bf8025013d009e121815501ba055a011c103148100660a08000801b08540a285d11c0604140658133082215d4070823f22d607446fb828100260a2426b81bd10ea0f2c990838c800f00140038009171e041462f800d14ce001c002814518b2085411081270ba227b40f68d5b0cde1aac0af92e11fdd00460928000800f0024439800d14ce006462f852f000a167c62d8011000d00665658b8f00323164002800d14ce14cc4f681ed004604e40e58c5b052636643568b350e2a010c9178c5c80470034533800504ca099c59a85cb1ba2085c062401993da2e3c0f68acb001a299c00285b926862cd400c82650b96180c29c904b209215b462e8161201d00660068a67171e2b2c4f681ed0b724d0c59a80190022086c62e85ed0bc900665c78acb13da07b42dc93431ede2cd2008cacb19a6151c000400d801a00245c7400d800a004462f8df713da078c0068acb031213dc27a8c5918b6151c0958795231500460088567051a062410281e91a0d00460f48567001a0a340c489ed040a37dc0088f4b23fe0452008cacb0b723164279854702ca33c2006c00d18be07a41468189040a341c00c8b35001a004462f4021846a3cea006c019166a00340638c5c8033006462f81e90be20a340c482051a0a42f436482650e6e467442c40198be200144f69097248a316462d848506490036002800d003227b484b924518b217e462d400d803221bc62f8021001a3182010c1e902ce17b42db934f0ec617cc79d91292206422429e853f0d0a1c9c34185950b320bcc287819504a6009c35340198042006459a4021966a17b401089ed248a425c62d8c5909120c92010cc6122520a0434885bf18b5006662f85ed002307a414681891ede08140938d05023d003662f81e902ce091c282828d031208140e64007898200140658acb0a8e000e0b28001801a006401180010006357c0088dad00420254022802f001a11b40038e9f08fe11f41c58e391d4203b40158e9d06fe0aa41a180311c2e013c01a83f900721b3436886250c6a00cc3204039851a3a7418e841701ae03e474b828f1d1a40c41044035812a00840188e17009e0d0c076802f0002197432d86590c4a18bc86880339e0a4fec0d681d91d46024408d8e8c806303740bc4007801a357c003837906ea3a8499a8e9c8047008c74e802b801a000c207867c8047008c74f8d5f001a0dd4003801980323a62011c001000600341c583cf03e50046001800100d2110c7b18066801b000c6af846d1d36003474f807706ee02840038e9900220cf41db86d90c4a4bcc6d683651e6900460038e990142000c236800100d20b7c6d682b325e63a743158341270d003674d800308fa38e475080111d32104c6fa83f7001a0b9c75184b103e500460018e3908fa3a846af809d1d360c34012803d01fe1882003c00308da0044003900d0e8d0046000833d068a01a46d640039c7200440018e99004600c4056879900563a8c74f84f508224c62011c0031d32000419e80691b5a0d140118e9e806300442088d5f013a000c74c85cb0026127c6a287c702a60a9c74d402380020cf41a1920f02d6162474e401180063a6420a83f11c72357c6fa809d004a00442b38031007a18843158fcf0dba00ec0118009002a2e0c6048e83126500c60088e391bea357c04e841507e2000c74c8001015a1e647518e9f0716100c2bc85851c1600c47508ea51d1a0e1c0da87e900b6385a011c09b0e7a3a82008c0031d32357c0128e39013a37d420a83f1005600f431086231f9e1adc9ae8733002202d4011849f0f8e0b6c19e83ed07961b9c74f875b1e5e03c2015c0031d32000405687991ea23a7a011c5031d45000e011827900460cf40158e391bea03a46af80191d363a7c03b800307ee3a840098e9b1d3e0ddc04e8415006e01c46fb84b509e617a472f93130c42188c31286bb0d6a18bc0198e9d210a050c6d692f11c2d00ce15581ab25fe0c7c0d685430a0a3a942ff931e8047357c0158e39013a37d420a80191d3600d41628cf705be0b9c15282b31d3a012c1be80331d3e01dc00183f707f60fd401b840907de1b7c3798df7038a17a472f863300464c4c10786210c46455435d86b502221cc4305848901621074190403789ee37da019c3cb09ee3a8a015c0191d3600041f88d5f005638e46fa80031d3e0f2c83f83cc80570fc400c8e9b1abe00ac74f84111bea38e4006cd5f06ba36b41a58e9d001a3a8c1be82ab012a191419e8cf519ee00cc17d84c1006e3c14074862105de3f3c35a8733017e0c7c05980b50b8e12242a28eb6806f140427f858501d500ce6af809500420cf435e862f0e5e017c0c480dd01de066c70b402b87e2006474d80f71c71))) (q (q (ReplayFast.packedGroup 6 0x5600284110b9600540a9829e802b00640028df709e6005410b801b09aa0a7a00dc00b000a00240108f9922be068c0c28f611cae394200ac0050012104401085cb0036005411081330aea0a7a00dc0051c96002c20885cb059e001c1d78e510eee0a7a00cc0051bee13cc00585cb0042339c7258ce500320b3c9f280068033002400a803500a61e3c453881d10ba010c43b4015840a06ec723400b800a00246fb85cb0042005406c800b003213cc019801b1c96003416788bd006a00745da4035842a1d0c336829e803b08140a38e46801b00340c382f4803700146fb801909e6002420880210352006c00e8c7f0206254200ec0051bee00642798009001600840d4801b0b9600cc06c8015006a081400e81e302563b2418a80d10206251201ac00500120034005401b800a37dc00c84f30042036400a800908222e4c5ce801b230e00d45df40198016001401080d9002a00242088df70b9613f40a98145040a00645ce8bbb05e23b2c6bc80e102ba39c200cc01902fa00e40818e4702d2078c04b403999660bc463f401d8ebe29ea00ccecb1c9a00fc0f1875e8017008400a800500120114005803906d6007451680191509007601080050b96104400480150016081401c836b02a600742dd804501b237dc02b8aa9009e014202bc01500320dac004820501b200545dd81e300ae3dbc25a816e80af00541b58bbb03c64d0c5b3405183c63b2a027caf705e22b7200ec01d030e3b2a01cc00b000a008406c8015082200ac027803914d6319c22b8c70809f3214647845714dd00e600a83d70072013c0868cc0809f17b47b4403995021f6c544402b804200146fb84fd0822156c08e401b97262e74526810d1769002e002802101b200246fb841100162eb45c98b9d07ae006c27e8bb5006a1f6c5df401b94aa0dac5c3813d1775002e0028009008a008420885cb005629541b58329027214cc6e8812918f2054c2d985b1042e111400d8483007210f423385ff002a336406c80270016241413389128057001400480211bee13f401a804501b200542e5802b042e199c7b782e91c06049c09986af0cda0cdc27781bd04c614e414f891b02c206a4020802d106100ae00280211bee13f401580050012008429a80df0b9610449908171008a1abc0278fc502a200ea027c0050012011401080d9002a37dc2e5808b0302074c66c84d50266087c2a581bc805700840028df709fa002402280d9002a0f2c17381bd036e13540d48f991d660614015404b80aa00aa024c02f01b207948fb4047859e0102022c0450009004600882291af901166fb817b11423dba01fc1ed03c629ea01ed1db130100ee2e587048073226461e8e7a805700fc9d24021800a37dc27b91630b9600ac0198165000a172c6fb84f7005600f4004804500720e7c06180051bee13dc01582c50042011c66c89ef280e27c2015c039073e001401581bd000a458c2e5803a804300148b185cb004200ee2088152804300146fb84f722c6172c004803b007a00cc022804702ca3364010404780720e7c00285cb001237dc27b803d0066011406182e70c26380c156808909c500ce10a8e02804300142e58df709ee00ec01e82e70a5a00cc01c839f22c600ac06182e7000a172c701821f011200842fb864306c6011c0aa818f0f41011e00285cb12fe26140728982808b15ec7cc81c703a500ee0028039073e06f40154039800a041401c4023800e008c4794039800a172c6fb84f7007615e47cc841122be03f41c6857f001201148b1816508fa428c22385850056159c0238e8f012617dc212804900720104087805705962b32024cd4302de1eac14f8001036a012444f8055028202946108c631762010c4b140499dba37fc76f84c50ec9011e0028df7007615e48af8f9901fa10445a3838c808b00f4173887d05c501060b7803f8002056c6bb403b800a00ac8b1803b082209340de403d842e380a01dc00522c608cc6fb84f70b963bac17182e71c060acc6be833d0a5a085402d8ef3002217dc714837d1c0a39441b180bb1b9100e64ca899b132e230c4cf4037931e040c46a401f938a040c474401581b200e44da8f6f13e6049c01e8081142200545138039136a27cc7b782170012272447681030f6e150400f8137064627f484c86e10b961c1c37c80368073020450888ed01b200244e4803913461edc1238267042227cc2dd803f003e010c4f48a55008200ec4c440438f520b2c400404194aa07ea01fc0d90be209dc50c403d81e6286201dd107144500e600489c9007227f400a8411144d00e60408a1111da040c01c82950d561b8484c89f28073005451385d1042a099411f403788e6281a01ad36901c500c62d983a0805f002404089d511b626e408180fa805700dc009402180c63562001c02b00060084018802f16b100c62608003004213dc2958b1908222d0419682f11ddd008601c8b5916ba00d451b89af03ca00c400385bb000637dc0048b09040a00ec683811500422d6a01cc36b000500d601c800316ba26bc0f6828d00622c6401a8e67123639d41d58a55165100d609c80028063049c0048b09135e00545af80070b76000c58c803d0a6214ac0658b2907962d740188034807b00545af8003007e13dc01e403f8f7a000a01ec00916122d744d781ed0006243400a8b5f03962d6401e8b190076) (ReplayFast.packedGroup 5 0x104400b846b1ec2007200fc0830d5e054200ec005001210446fb808b010e074c0d081bc802b003c01080051bee13f40008009008a10442e58e0305ce0b8c2d88217043e054443e8cd9030200ea007c005002600846fb84fd00020024022800d001610442e5801b001e38641628e0305ce0b8c2d8821709de21f400e85ff02e20ebc0cc400f800a0024006802b004a17b401085cb02e6004c6fb84fd000201140058411002a135433e9011072e3e64423866d01fa085c23581850346213c7b0800f02e9005600280090002002c20885cb004206f41e5942712360e340b7932127ca00f2000c00500120114006800b1bee10442e5802122be14e40d08015042e021c3338f6f024e007c27e80130056380c1fe84cd0ac60f540498001037a0f2c48d816f00464c841318161004a00b49fc8a0a804b271c4758103141d008e0dd80f323fa008a000cf6f042e000419b8133040a06f41cf803520e61cdc37080388003350c0d280d703160e8413188a503124c440de804107960cf40b781df0002056401280d302b600a43b083831afd007e0028f6f0cce021c10b84111bee068429c800d001600242e58021093e0dac25a813909660f6c2a08137018208142fb82a50b6a00c422283d501720cf4049801f006e012476487c71ae500de0048139040a12d420881bd073e00d401b803987da061c0b740378dca1b8430c87070ae247bc238816903da11245224035800e0fb437286190ae2079401f8a46803f00bc0de839f003e001c50089c1130216ec2f791ec803f007c01a8103137626f409089be806b238446f812111c5005600285cb0822002c0068009008a37dc8af81a1004239ec0c28fc5284e03e401a807f0442005425681be806b00242d98219043e3364017801b037a0b14241843d003a0ebc01a810311c2237c47183dd213100d64de87bb200626fa00ec007000631dc4728a0113821b7c064820c803700dc4cd4015800a008400485cb1f8a509c046807f1cf606142088df722be06841108015037a004c1b5813909660f6c09d884d0b0500560028df7002a0712007c3af009607e2006c005001237dc010800f0026127c00d84b5003a0014004800f00260dac20881c1005e021401081651ed2003200ec02f0002336448d82051ca206246a9812f1c69006e00780130042002463c82050092391a00cc1bb01ea001c023803c802b00146fb85cb096a03bc701802b0a6a3d8c10b808906c6069a007c005002a003c6fb938d202a457a007c015000a00242088df70b960084007803305ce0b8c15b821710fa05c4121400f801212d471a82430796246c1ae833d1c8e354c6d1815d001d)) (q (ReplayFast.packedGroup 4 0x32c000c00f000200140048003011e02348df922b08c60e6c06b828b0d46085c7b783291ef9000e00284110b96003c1b58153000200240108011005e000c0038f6f271e06f4a1384dd1ec1001e00a81bc80070014004800d0022006c017800f06d60004022800b1bee104401082c5096a3dbc001839f0796246c7b0813514aa068c00e878c800700140078df7096a3dbc1628009001a004400d802f08220dac022800b0042005c00c8a55003e0ebc00389f713822604506804d0005007e00f813480330b1400d81f9026a006400fc117003b00f4081816280333dbc3d980690346066200bcf6f040a061452a81f90331004600284110b96003c1b5815300020024022800d001637dc0108017058a12d425884ab1ede33640c2891b040a3e6452a83a30022006401385a6803302146f58408802f127c0048c79040a336400a81bd00923b247658d731d9e0a9c04e87c7067a0d140368dbe802b0f2ca138f610156014c235836f07b5003e0008447000a0024022800b1bee10442e5802109fa004c015800f002a007c00b801d073e0f2c48d932119b2087c7fe93bb07aa211c29c80190ade00d200ec009003a075c1029321074a001c02a8ee107560fac2d08c38803b06f466c821f2775005e00285cb0012011400080211bee13f400f80150026) (q (ReplayFast.packedGroup 1 0x142e58001000600cc00980211bee13f410a82890822052426d84d709a206f47cc915f267a0f2c1c6805307cd000e0018001000a0dac2e580e08007) (ReplayFast.packedGroup 0 0x81000a172c00082150482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29596 : (runProg 6 (evenMask 217) (s29596,get4 s29596 0) p29596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h64 h74 h76 h84 h90 h94 h100 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u74 Z576 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z585 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z587 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z588 74) 76) 108)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29596 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4374 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1228,(R Z5165 u84 84),Z1228,Z1228⟩,⟨(R u108 Z2217 108),(R Z5687 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R (R Z7250 u28 28) u75 75) u92 92),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4584 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u127 Z1592 127),Z5300,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5800,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3531,Z7560,Z3531,Z3531⟩⟩,⟨⟨Z768,(R Z4960 u78 78),Z768,Z768⟩,⟨(R Z1813 u100 100),(R Z5509 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6447,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3756,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z1072,(R Z5066 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5595 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2917,(R (R (R (R Z6846 u28 28) u52 52) u68 68) u92 92),Z2917,Z2917⟩,(R (R Z4073 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4470 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5185 u84 84),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R Z2320 u46 46),(R Z5712 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,(R Z7351 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),Z4640,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5433 u106 106),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5830,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3609,(R (R Z7594 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4991 u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5529 u100 100),Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z6611,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3787⟩,⟨⟨Z1114,(R Z5098 u84 84),Z1114,Z1114⟩,⟨Z2031,Z5626,Z2031,Z2031⟩,⟨(R u57 Z2945 57),(R Z6933 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4494 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5237 u106 106),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u126 Z2382 126),Z5740,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R Z7418 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z519,Z4694,Z519,Z519⟩,⟨(R u65 Z1704 65),(R Z5454 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z5857,Z2613,Z2613⟩,⟨Z3647,(R Z7665 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z926,(R (R Z5016 u78 78) u106 106),Z926,Z926⟩,⟨Z1928,Z5552,Z1928,Z1928⟩,⟨Z2831,(R (R (R (R Z6754 u28 28) u68 68) u75 75) u92 92),Z2831,Z2831⟩,Z3832⟩,⟨⟨(R u7 Z1149 7),(R Z5120 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,Z5648,Z2064,Z2064⟩,⟨(R u57 Z3021 57),(R Z6990 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z270,Z4540,Z270,Z270⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5255 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 Z2439 127),(R Z5772 u106 106),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3475,(R (R Z7502 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4912 u78 78) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5482,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2656,(R Z6305 u80 80),Z2656,Z2656⟩,⟨Z3708,(R (R Z7743 u28 28) u92 92),Z3708,Z3708⟩⟩,⟨⟨Z1023,(R Z5040 u78 78),Z1023,Z1023⟩,⟨Z1966,Z5573,Z1966,Z1966⟩,⟨(R u127 Z2868 127),(R Z6811 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3868⟩,⟨⟨Z1191,(R (R Z5138 u84 84) u106 106),Z1191,Z1191⟩,⟨(R u57 Z2102 57),(R (R Z5668 u100 100) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z7178 u28 28) u75 75) u92 92),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4400,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1232,(R Z5170 u84 84),Z1232,Z1232⟩,⟨Z2232,(R Z5691 u100 100),Z2232,Z2232⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7259 u75 75),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4596,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u127 Z1598 127),Z5307,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2518 57),Z5807,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7572,Z3550,Z3550⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4967 u78 78) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1817,Z5514,Z1817,Z1817⟩,⟨(R Z2740 u54 54),Z6513,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3760,Z7800,Z3760,Z3760⟩⟩,⟨⟨Z1076,(R Z5070 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5606,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2926 u128 128),(R Z6860 u68 68),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4475 u100 100) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1361,(R Z5210 u100 100),Z1361,Z1361⟩,⟨Z2326,Z5717,Z2326,Z2326⟩,⟨Z3357,(R (R Z7357 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),Z4654,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1666 1),Z5440,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2587,Z5838,Z2587,Z2587⟩,⟨Z3614,Z7606,Z3614,Z3614⟩⟩,⟨⟨Z868,(R (R Z4995 u78 78) u100 100),Z868,Z868⟩,⟨Z1903,Z5535,Z1903,Z1903⟩,⟨(R u126 Z2807 126),(R Z6711 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3803⟩,⟨⟨(R Z1127 u94 94),(R (R Z5103 u84 84) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R Z6957 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4502 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1461,Z5241,Z1461,Z1461⟩,⟨Z2402,Z5745,Z2402,Z2402⟩,⟨Z3428,(R (R (R Z7444 u28 28) u80 80) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨Z1720,Z5462,Z1720,Z1720⟩,⟨(R Z2635 u52 52),Z5864,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R (R Z7689 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z958,(R Z5022 u78 78),Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),Z5557,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),(R Z6766 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3839⟩,⟨⟨(R u71 Z1165 71),(R Z5124 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,(R Z5655 u100 100),Z2076,Z2076⟩,⟨(R u57 Z3034 57),(R (R Z6996 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z4554 u106 106),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1555,(R Z5273 u106 106),Z1555,Z1555⟩,⟨(R u127 Z2446 127),(R Z5777 u106 106),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3500,Z7517,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4916 u78 78) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨Z2662,(R Z6323 u80 80),Z2662,Z2662⟩,⟨Z3715,(R (R Z7748 u28 28) u92 92),Z3715,Z3715⟩⟩,⟨⟨Z1044,(R Z5045 u78 78),Z1044,Z1044⟩,⟨Z1972,Z5579,Z1972,Z1972⟩,⟨Z2888,(R Z6817 u68 68),Z2888,Z2888⟩,Z3876⟩,⟨⟨Z1197,(R Z5145 u84 84),Z1197,Z1197⟩,⟨(R (R Z2131 u73 73) u106 106),(R Z5673 u100 100),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u108 Z3105 108),(R (R Z7195 u75 75) u80 80),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1248 57),(R Z5175 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5696 u100 100),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3326,(R Z7294 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),Z4610,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5423,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z5812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7582,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z821 1),(R Z4975 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,(R Z5521 u100 100),Z1831,Z1831⟩,⟨Z2749,(R (R Z6537 u28 28) u92 92),Z2749,Z2749⟩,⟨Z3775,(R Z7815 u52 52),Z3775,Z3775⟩⟩,⟨⟨Z1088,(R (R Z5090 u84 84) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5613 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2935 57),(R (R Z6872 u52 52) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4107 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4481 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1365 u28 28),Z5222,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z5729,Z2336,Z2336⟩,⟨Z3375,(R Z7375 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z5445 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z5843,Z2598,Z2598⟩,⟨Z3618,Z7637,Z3618,Z3618⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4999 u78 78) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1914,Z5540,Z1914,Z1914⟩,⟨(R u126 Z2815 126),(R Z6718 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3824⟩,⟨⟨(R u7 Z1135 7),(R Z5109 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z5638,Z2048,Z2048⟩,⟨(R u121 Z2962 121),Z6965,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1471 u30 30),(R Z5247 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2425 u63 63),(R Z5758 u106 106),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3446,(R (R (R Z7448 u28 28) u80 80) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z625,Z4724,Z625,Z625⟩,⟨Z1729,(R Z5469 u106 106),Z1729,Z1729⟩,⟨Z2643,Z6051,Z2643,Z2643⟩,⟨Z3670,(R (R Z7694 u28 28) u92 92),Z3670,Z3670⟩⟩,⟨⟨(R Z967 u84 84),(R Z5026 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,Z5562,Z1954,Z1954⟩,⟨Z2854,(R (R Z6780 u68 68) u80 80),Z2854,Z2854⟩,Z3858⟩,⟨⟨(R u71 Z1172 71),(R (R Z5129 u84 84) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z5659 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3048 121),Z7011,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4562 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1577 u63 63),Z5283,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5783 u106 106),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3512,(R (R Z7524 u28 28) u92 92),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4925 u78 78) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z5495,Z1773,Z1773⟩,⟨Z2693,Z6405,Z2693,Z2693⟩,⟨Z3722,(R (R Z7753 u28 28) u92 92),Z3722,Z3722⟩⟩,⟨⟨Z1051,(R Z5051 u78 78),Z1051,Z1051⟩,⟨Z1976,(R Z5587 u100 100),Z1976,Z1976⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6828 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z3881⟩,⟨⟨Z1205,(R (R Z5153 u84 84) u106 106),Z1205,Z1205⟩,⟨Z2189,(R Z5677 u100 100),Z2189,Z2189⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7209 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4432 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5180 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2310,(R Z5702 u100 100),Z2310,Z2310⟩,⟨Z3335,Z7326,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),Z4622,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5428,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z5823,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R (R Z7589 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R Z4985 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5525 u100 100),Z1876,Z1876⟩,⟨(R Z2766 u125 125),(R (R Z6547 u28 28) u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3782,(R Z7825 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5094 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5619,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z6911 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1385,Z5231,Z1385,Z1385⟩,⟨(R Z2345 u125 125),Z5734,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨(R u65 Z1698 65),(R Z5449 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),Z5848,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3635,(R (R Z7647 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u90 Z908 90),(R Z5008 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1922,(R Z5546 u106 106),Z1922,Z1922⟩,⟨Z2825,(R Z6726 u68 68),Z2825,Z2825⟩,Z3828⟩,⟨⟨(R u7 Z1143 7),(R (R Z5115 u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,Z5643,Z2053,Z2053⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6976,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z266,Z4528,Z266,Z266⟩,⟨Z1487,(R Z5251 u100 100),Z1487,Z1487⟩,⟨(R u127 Z2430 127),(R Z5768 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3469,(R Z7455 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z4908 u78 78) u84 84),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨Z2647,Z6245,Z2647,Z2647⟩,⟨Z3691,(R (R Z7735 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z973,(R Z5036 u78 78),Z973,Z973⟩,⟨Z1961,Z5567,Z1961,Z1961⟩,⟨(R u127 Z2860 127),(R (R (R Z6796 u28 28) u68 68) u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z3862⟩,⟨⟨Z1183,(R (R Z5133 u84 84) u100 100),Z1183,Z1183⟩,⟨(R u57 Z2089 57),(R (R Z5664 u100 100) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z7022,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4570 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1585,Z5294,Z1585,Z1585⟩,⟨(R u108 Z2481 108),Z5793,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3521,(R (R Z7530 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z4934 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨(R Z2713 u100 100),Z6415,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3738,(R (R Z7760 u28 28) u92 92),Z3738,Z3738⟩⟩,⟨⟨Z1058,(R (R Z5061 u84 84) u100 100),Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R Z5591 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,(R (R (R Z6841 u28 28) u68 68) u92 92),Z2910,Z2910⟩,Z3947⟩,⟨⟨Z1217,(R Z5159 u84 84),Z1217,Z1217⟩,⟨Z2208,(R Z5682 u100 100),Z2208,Z2208⟩,⟨(R u127 Z3254 127),(R Z7232 u75 75),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4376 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1229 u84 84),(R Z5166 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2220 108),(R Z5688 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z7251 u28 28) u75 75) u92 92),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4590,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u127 Z1594 127),Z5301,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2507,Z5803,Z2507,Z2507⟩,⟨Z3534,Z7567,Z3534,Z3534⟩⟩,⟨⟨Z774,(R Z4962 u78 78),Z774,Z774⟩,⟨(R Z1814 u100 100),Z5510,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z6455 u28 28) u92 92),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3757,(R Z7774 u52 52),Z3757,Z3757⟩⟩,⟨⟨Z1073,(R Z5067 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1995 7),(R Z5596 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,(R (R (R Z6847 u28 28) u68 68) u92 92),Z2920,Z2920⟩,(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4472 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R Z5187 u84 84),Z1341,Z1341⟩,⟨Z2322,(R Z5713 u106 106),Z2322,Z2322⟩,⟨Z3352,(R (R Z7354 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),Z4644,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5437,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5832,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3610,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5530 u100 100),Z1899,Z1899⟩,⟨(R u126 Z2800 126),(R Z6623 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3789⟩,⟨⟨Z1115,(R Z5099 u84 84),Z1115,Z1115⟩,⟨Z2035,Z5628,Z2035,Z2035⟩,⟨(R u57 Z2946 57),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4498 u100 100),Z194,Z194⟩,⟨(R (R Z1392 u75 75) u92 92),Z5238,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u126 Z2388 126),Z5741,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z7420 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨Z1706,Z5457,Z1706,Z1706⟩,⟨Z2630,Z5858,Z2630,Z2630⟩,⟨Z3649,(R Z7671 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z935,(R (R Z5017 u78 78) u106 106),Z935,Z935⟩,⟨Z1931,Z5553,Z1931,Z1931⟩,⟨Z2832,(R (R Z6757 u68 68) u75 75),Z2832,Z2832⟩,Z3833⟩,⟨⟨(R u71 Z1158 71),(R Z5121 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z5650,Z2070,Z2070⟩,⟨(R u57 Z3022 57),(R (R Z6993 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨Z271,Z4542,Z271,Z271⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5256 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2441 127),(R Z5774 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3489,Z7504,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z4913 u78 78) u84 84),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z5484,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2657,(R Z6307 u80 80),Z2657,Z2657⟩,⟨Z3710,(R (R Z7745 u28 28) u92 92),Z3710,Z3710⟩⟩,⟨⟨Z1025,(R Z5042 u78 78),Z1025,Z1025⟩,⟨Z1968,Z5574,Z1968,Z1968⟩,⟨(R u127 Z2869 127),(R Z6812 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3873⟩,⟨⟨Z1193,(R Z5141 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2121 121),(R (R Z5669 u100 100) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7182 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4404,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1233 u84 84),(R Z5172 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2241 u75 75),(R Z5693 u100 100),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3319,(R Z7266 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),Z4598,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1600,Z5308,Z1600,Z1600⟩,⟨(R u121 Z2535 121),Z5808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z7576 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z783 u12 12),(R Z4971 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨(R Z2741 u54 54),Z6515,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3761,(R Z7801 u52 52),Z3761,Z3761⟩⟩,⟨⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5608 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2928 u128 128),(R (R Z6861 u52 52) u68 68),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4476 u100 100) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1362 u28 28),Z5218,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2330,Z5721,Z2330,Z2330⟩,⟨Z3359,(R (R Z7359 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z364 71),Z4660,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z5839,Z2589,Z2589⟩,⟨Z3615,(R Z7610 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z877,(R (R Z4996 u78 78) u100 100),Z877,Z877⟩,⟨Z1905,Z5536,Z1905,Z1905⟩,⟨(R u126 Z2809 126),(R (R Z6714 u68 68) u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3805⟩,⟨⟨(R Z1128 u94 94),(R Z5104 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,Z5634,Z2042,Z2042⟩,⟨(R u121 Z2956 121),Z6960,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4503 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1464,Z5243,Z1464,Z1464⟩,⟨Z2403,Z5748,Z2403,Z2403⟩,⟨Z3430,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z620,Z4712,Z620,Z620⟩,⟨Z1723,(R Z5466 u106 106),Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z5866,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R (R Z7690 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z961,(R Z5023 u78 78),Z961,Z961⟩,⟨Z1951,Z5559,Z1951,Z1951⟩,⟨(R Z2851 u63 63),(R Z6767 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3840⟩,⟨⟨(R u71 Z1167 71),(R Z5125 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R Z5656 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6998 u28 28) u92 92),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4220⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z4556 u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1556,(R Z5274 u106 106),Z1556,Z1556⟩,⟨Z2449,(R Z5779 u106 106),Z2449,Z2449⟩,⟨Z3501,(R Z7520 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4917 u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1767,Z5490,Z1767,Z1767⟩,⟨Z2663,(R Z6331 u80 80),Z2663,Z2663⟩,⟨Z3716,(R (R Z7749 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨Z1046,(R Z5047 u78 78),Z1046,Z1046⟩,⟨Z1973,Z5581,Z1973,Z1973⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z6819 u28 28) u68 68) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3877⟩,⟨⟨Z1199,(R Z5146 u84 84),Z1199,Z1199⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5674 u100 100),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z7196 u75 75) u80 80),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1250 57),(R Z5176 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5698 u100 100),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3327,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z334,Z4612,Z334,Z334⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5424,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z5814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R Z7586 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z4976 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5522 u100 100) u106 106),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2757,(R (R Z6539 u28 28) u92 92),Z2757,Z2757⟩,⟨Z3776,(R Z7817 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5091 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5614 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),(R (R Z6876 u52 52) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4482 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5223 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨Z3378,Z7378,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z401 1),Z4668,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1692 65),(R Z5446 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z5844,Z2599,Z2599⟩,⟨Z3619,(R Z7641 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z5000 u78 78) u100 100),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1919,(R Z5543 u106 106),Z1919,Z1919⟩,⟨(R u126 Z2816 126),(R (R (R Z6721 u28 28) u68 68) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3825⟩,⟨⟨(R u7 Z1137 7),(R Z5111 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2049,Z5639,Z2049,Z2049⟩,⟨(R u121 Z2963 121),(R Z6969 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4514 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1472 u30 30),(R (R Z5248 u100 100) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2426 u63 63),(R Z5759 u106 106),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3452,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z641,(R (R Z4904 u78 78) u84 84),Z641,Z641⟩,⟨Z1731,(R Z5470 u106 106),Z1731,Z1731⟩,⟨Z2644,Z6053,Z2644,Z2644⟩,⟨Z3675,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3675,Z3675⟩⟩,⟨⟨(R Z968 u84 84),(R Z5027 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1955,Z5563,Z1955,Z1955⟩,⟨Z2855,(R (R (R (R Z6783 u28 28) u68 68) u80 80) u92 92),Z2855,Z2855⟩,Z3859⟩,⟨⟨(R u71 Z1174 71),(R (R Z5130 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u100 100),(R Z5660 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7014 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4564 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1579 u63 63),Z5288,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5784 u106 106),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3515,(R (R Z7525 u28 28) u92 92),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4927 u78 78) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z5496,Z1779,Z1779⟩,⟨Z2694,Z6407,Z2694,Z2694⟩,⟨Z3733,(R (R Z7754 u28 28) u92 92),Z3733,Z3733⟩⟩,⟨⟨Z1053,(R Z5052 u78 78),Z1053,Z1053⟩,⟨Z1977,(R (R Z5588 u100 100) u106 106),Z1977,Z1977⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z6829 u28 28) u68 68) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z3927 u100 100)⟩,⟨⟨Z1207,(R (R Z5154 u84 84) u106 106),Z1207,Z1207⟩,⟨Z2202,(R Z5678 u100 100),Z2202,Z2202⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7216 u75 75),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4442,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1274 121),(R Z5181 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2316 u46 46),(R Z5703 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,Z7332,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),Z4624,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5429,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2551 121),Z5824,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,(R (R Z7590 u28 28) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z847 65),(R Z4986 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5526 u100 100),Z1879,Z1879⟩,⟨(R Z2767 u125 125),(R (R Z6549 u28 28) u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3783,(R Z7832 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z1103,(R Z5095 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5621,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),Z6920,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4488 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5232,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2346 u125 125),Z5736,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7415 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z514 u12 12),Z4682,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5450 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u122 122),Z5850,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3642,(R (R Z7649 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5010 u78 78),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1923,(R Z5547 u106 106),Z1923,Z1923⟩,⟨Z2826,(R (R Z6748 u68 68) u75 75),Z2826,Z2826⟩,Z3829⟩,⟨⟨(R u7 Z1145 7),(R (R Z5117 u84 84) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z5644,Z2054,Z2054⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6977,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z267,Z4530,Z267,Z267⟩,⟨Z1490,(R Z5252 u100 100),Z1490,Z1490⟩,⟨(R u127 Z2433 127),(R Z5769 u106 106),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3470,(R (R Z7466 u52 52) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u73 73),(R (R (R Z4909 u78 78) u84 84) u100 100),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨Z2649,(R (R Z6255 u28 28) u92 92),Z2649,Z2649⟩,⟨Z3692,(R (R Z7736 u28 28) u92 92),Z3692,Z3692⟩⟩,⟨⟨Z976,(R Z5037 u78 78),Z976,Z976⟩,⟨Z1962,Z5568,Z1962,Z1962⟩,⟨(R u127 Z2862 127),(R Z6799 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z3863⟩,⟨⟨Z1184,(R (R Z5134 u84 84) u100 100),Z1184,Z1184⟩,⟨(R u57 Z2091 57),(R (R Z5665 u100 100) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),Z7026,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4316⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4576 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u127 Z1586 127),Z5295,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2482,Z5794,Z2482,Z2482⟩,⟨Z3522,Z7539,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R Z4935 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z5503,Z1791,Z1791⟩,⟨(R Z2714 u84 84),Z6423,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3739,(R (R (R Z7761 u28 28) u52 52) u92 92),Z3739,Z3739⟩⟩,⟨⟨Z1064,(R Z5062 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z5592 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,(R (R (R Z6842 u28 28) u68 68) u92 92),Z2911,Z2911⟩,Z3967⟩,⟨⟨Z1222,(R Z5161 u84 84),Z1222,Z1222⟩,⟨Z2209,(R Z5683 u100 100),Z2209,Z2209⟩,⟨(R u127 Z3255 127),(R (R (R Z7238 u28 28) u75 75) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4392,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1230 u84 84),(R Z5168 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2223 108),(R Z5689 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R (R Z7252 u28 28) u75 75) u92 92),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4592,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u127 Z1595 127),Z5304,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2509 57),Z5804,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z7568 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z778,(R Z4963 u78 78),Z778,Z778⟩,⟨(R Z1815 u100 100),(R Z5511 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,(R (R Z6493 u28 28) u92 92),Z2719,Z2719⟩,⟨Z3758,Z7797,Z3758,Z3758⟩⟩,⟨⟨Z1074,(R Z5068 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z5604,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2923,(R Z6857 u68 68),Z2923,Z2923⟩,(R (R Z4075 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4473 u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,(R Z5188 u84 84),Z1355,Z1355⟩,⟨Z2323,(R Z5714 u106 106),Z2323,Z2323⟩,⟨Z3353,(R (R Z7355 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z4650,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1659,Z5438,Z1659,Z1659⟩,⟨(R Z2585 u54 54),Z5833,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3612,(R (R Z7596 u28 28) u92 92),Z3612,Z3612⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4993 u78 78) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R Z5532 u106 106),Z1900,Z1900⟩,⟨(R u126 Z2803 126),(R Z6647 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3792⟩,⟨⟨(R Z1124 u94 94),(R Z5100 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2036,Z5629,Z2036,Z2036⟩,⟨(R u57 Z2947 57),(R (R Z6949 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1393 u75 75),Z5239,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5743,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3425,(R Z7422 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z602,Z4698,Z602,Z602⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨Z2632,Z5860,Z2632,Z2632⟩,⟨Z3651,Z7672,Z3651,Z3651⟩⟩,⟨⟨Z938,(R (R Z5018 u78 78) u106 106),Z938,Z938⟩,⟨Z1937,Z5555,Z1937,Z1937⟩,⟨Z2838,(R (R Z6761 u68 68) u75 75),Z2838,Z2838⟩,Z3835⟩,⟨⟨(R u71 Z1161 71),(R Z5122 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R (R Z5653 u100 100) u106 106),Z2071,Z2071⟩,⟨(R u57 Z3032 57),(R (R Z6994 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4212⟩⟩,⟨⟨⟨Z289,Z4544,Z289,Z289⟩,⟨Z1553,Z5264,Z1553,Z1553⟩,⟨(R u127 Z2443 127),(R Z5775 u106 106),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3495,(R Z7510 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z705,(R (R Z4914 u78 78) u84 84),Z705,Z705⟩,⟨(R (R Z1763 u66 66) u106 106),Z5485,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2660,(R (R (R Z6309 u28 28) u80 80) u92 92),Z2660,Z2660⟩,⟨Z3712,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3712,Z3712⟩⟩,⟨⟨Z1028,(R Z5043 u78 78),Z1028,Z1028⟩,⟨Z1969,Z5575,Z1969,Z1969⟩,⟨Z2874,(R Z6813 u68 68),Z2874,Z2874⟩,Z3874⟩,⟨⟨Z1195,(R Z5142 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R (R Z5670 u100 100) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7189 u75 75) u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4408,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1234 u84 84),(R Z5173 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u108 Z2274 108),(R Z5694 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3321,(R Z7267 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),Z4602,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1606,Z5310,Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z5809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R (R Z7578 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R Z4972 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5518,Z1822,Z1822⟩,⟨(R Z2743 u54 54),(R Z6525 u52 52),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3762,(R Z7806 u52 52),Z3762,Z3762⟩⟩,⟨⟨Z1079,(R Z5088 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5609 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2929 u128 128),(R (R Z6867 u52 52) u68 68),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4478 u100 100),Z88,Z88⟩,⟨(R Z1363 u28 28),Z5219,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z5722,Z2332,Z2332⟩,⟨Z3372,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),Z4662,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1674 1),(R Z5443 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2590,Z5840,Z2590,Z2590⟩,⟨Z3616,Z7612,Z3616,Z3616⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4997 u78 78) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1909,Z5538,Z1909,Z1909⟩,⟨(R u126 Z2812 126),(R Z6715 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3806⟩,⟨⟨Z1129,(R Z5107 u84 84),Z1129,Z1129⟩,⟨Z2044,Z5635,Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4504 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1469 u30 30),Z5244,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2423,Z5750,Z2423,Z2423⟩,⟨Z3441,(R (R (R Z7446 u28 28) u80 80) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z621,Z4716,Z621,Z621⟩,⟨Z1724,(R Z5467 u106 106),Z1724,Z1724⟩,⟨Z2640,Z5869,Z2640,Z2640⟩,⟨Z3665,(R (R Z7691 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R Z964 u84 84),(R Z5024 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1952,Z5560,Z1952,Z1952⟩,⟨Z2852,(R (R (R Z6769 u28 28) u68 68) u92 92),Z2852,Z2852⟩,Z3841⟩,⟨⟨(R u71 Z1169 71),(R (R Z5127 u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R Z5657 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3046 121),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4224⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z4560 u106 106),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1559,(R Z5275 u106 106),Z1559,Z1559⟩,⟨Z2454,(R Z5780 u106 106),Z2454,Z2454⟩,⟨Z3505,(R (R Z7522 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4918 u78 78) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,Z5491,Z1770,Z1770⟩,⟨Z2664,(R Z6345 u80 80),Z2664,Z2664⟩,⟨Z3718,(R (R Z7751 u28 28) u92 92),Z3718,Z3718⟩⟩,⟨⟨Z1047,(R Z5048 u78 78),Z1047,Z1047⟩,⟨Z1974,Z5582,Z1974,Z1974⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6823 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3878⟩,⟨⟨Z1200,(R (R Z5150 u84 84) u106 106),Z1200,Z1200⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),(R Z5675 u100 100),(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7199 u75 75) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4422 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5178 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z5699 u100 100),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3328,(R (R Z7310 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),Z4614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5426,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5819,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7587,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R Z4977 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5523 u100 100),Z1871,Z1871⟩,⟨Z2758,(R (R Z6541 u28 28) u92 92),Z2758,Z2758⟩,⟨Z3778,Z7818,Z3778,Z3778⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5092 u84 84) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5615 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R (R Z6883 u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4483 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1367,Z5227,Z1367,Z1367⟩,⟨(R Z2342 u125 125),Z5732,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,(R (R (R Z7401 u28 28) u80 80) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z402 1),Z4674,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1694 65),(R Z5447 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z5845,Z2602,Z2602⟩,⟨Z3620,(R (R Z7645 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z897,(R Z5005 u78 78),Z897,Z897⟩,⟨Z1920,(R Z5544 u106 106),Z1920,Z1920⟩,⟨(R u126 Z2818 126),(R Z6723 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3826⟩,⟨⟨(R u7 Z1139 7),(R Z5112 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2050,Z5640,Z2050,Z2050⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6972 u28 28) u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4516 u106 106),Z247,Z247⟩,⟨Z1484,(R Z5249 u100 100),Z1484,Z1484⟩,⟨Z2428,(R Z5764 u106 106),Z2428,Z2428⟩,⟨Z3456,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z4906 u78 78) u84 84),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1732,(R Z5471 u106 106),Z1732,Z1732⟩,⟨Z2645,(R (R (R Z6195 u28 28) u75 75) u92 92),Z2645,Z2645⟩,⟨Z3689,(R Z7721 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z969,(R Z5032 u78 78),Z969,Z969⟩,⟨Z1957,Z5564,Z1957,Z1957⟩,⟨(R u127 Z2856 127),(R (R Z6788 u68 68) u80 80),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z3860⟩,⟨⟨(R u71 Z1175 71),(R (R Z5131 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5661 u100 100),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7016,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,Z4242⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4566 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1582,Z5289,Z1582,Z1582⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5786 u106 106),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3517,(R (R Z7526 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R Z4932 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1782,Z5497,Z1782,Z1782⟩,⟨Z2697,(R (R Z6409 u28 28) u92 92),Z2697,Z2697⟩,⟨Z3735,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z1054,(R Z5054 u78 78),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5589 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2905,(R (R (R Z6839 u28 28) u68 68) u92 92),Z2905,Z2905⟩,Z3931⟩,⟨⟨Z1210,(R (R Z5155 u84 84) u106 106),Z1210,Z1210⟩,⟨Z2204,(R Z5680 u100 100),Z2204,Z2204⟩,⟨(R u126 Z3207 126),(R (R (R Z7217 u28 28) u75 75) u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),(R Z5183 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),(R Z5705 u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,(R (R Z7333 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),Z4628,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5431 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2556,Z5826,Z2556,Z2556⟩,⟨Z3596,(R (R Z7591 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R Z4988 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5527 u100 100),Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R (R Z6551 u28 28) u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3784,Z7834,Z3784,Z3784⟩⟩,⟨⟨Z1108,(R Z5096 u84 84),Z1108,Z1108⟩,⟨Z2024,Z5622,Z2024,Z2024⟩,⟨(R u57 Z2943 57),(R (R Z6922 u28 28) u92 92),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4490 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1389 u92 92),Z5233,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2347 u125 125),Z5738,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7416 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z515 u12 12),Z4684,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5451 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u122 122),Z5854,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3644,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z917,(R (R Z5012 u78 78) u106 106),Z917,Z917⟩,⟨Z1924,(R Z5548 u106 106),Z1924,Z1924⟩,⟨Z2828,(R (R (R Z6749 u68 68) u75 75) u80 80),Z2828,Z2828⟩,Z3830⟩,⟨⟨(R u7 Z1146 7),(R Z5118 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z5645,Z2055,Z2055⟩,⟨Z3018,(R Z6980 u52 52),Z3018,Z3018⟩,Z4196⟩⟩,⟨⟨⟨Z268,Z4532,Z268,Z268⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5253 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2435 127),(R Z5770 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3471,Z7490,Z3471,Z3471⟩⟩,⟨⟨Z654,(R (R Z4910 u78 78) u84 84),Z654,Z654⟩,⟨Z1744,Z5478,Z1744,Z1744⟩,⟨Z2651,Z6281,Z2651,Z2651⟩,⟨Z3696,(R (R Z7741 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨Z982,(R Z5038 u78 78),Z982,Z982⟩,⟨Z1963,Z5569,Z1963,Z1963⟩,⟨(R u127 Z2865 127),(R Z6806 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z3864⟩,⟨⟨Z1187,(R (R Z5135 u84 84) u100 100),Z1187,Z1187⟩,⟨(R u57 Z2093 57),(R (R Z5666 u100 100) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3060 121),Z7030,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4578 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u127 Z1588 127),Z5296,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2485 108),Z5798,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3524,Z7547,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4954 u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1802,Z5504,Z1802,Z1802⟩,⟨(R (R Z2715 u84 84) u100 100),Z6431,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3750,(R (R Z7762 u28 28) u92 92),Z3750,Z3750⟩⟩,⟨⟨Z1067,(R (R Z5063 u84 84) u106 106),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5593 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,(R (R (R Z6843 u28 28) u68 68) u92 92),Z2914,Z2914⟩,(R Z4056 u78 78)⟩,⟨⟨Z1223,(R Z5162 u84 84),Z1223,Z1223⟩,⟨(R Z2210 u44 44),(R Z5684 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z7246 u52 52) u75 75),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4396,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1231 u84 84),(R Z5169 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2226,(R Z5690 u100 100),Z2226,Z2226⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R (R Z7255 u28 28) u52 52) u75 75) u92 92),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4594,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u127 Z1597 127),Z5305,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2512 57),Z5805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,Z7570,Z3548,Z3548⟩⟩,⟨⟨(R Z779 u12 12),(R Z4964 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1816 u100 100),Z5513,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,(R (R Z6495 u28 28) u92 92),Z2735,Z2735⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩,⟨⟨Z1075,(R Z5069 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z5605,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2925 u128 128),(R Z6858 u68 68),(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4474 u100 100) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,(R Z5190 u84 84),Z1358,Z1358⟩,⟨Z2325,(R Z5715 u106 106),Z2325,Z2325⟩,⟨Z3355,(R (R Z7356 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),Z4652,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1663 1),Z5439,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5835,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3613,Z7605,Z3613,Z3613⟩⟩,⟨⟨Z864,(R (R Z4994 u78 78) u100 100),Z864,Z864⟩,⟨Z1902,Z5534,Z1902,Z1902⟩,⟨(R u126 Z2806 126),(R Z6703 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3801⟩,⟨⟨(R Z1126 u94 94),(R Z5102 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z5630,Z2038,Z2038⟩,⟨(R u57 Z2948 57),Z6951,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4501 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨Z2401,Z5744,Z2401,Z2401⟩,⟨Z3427,(R (R (R Z7434 u28 28) u80 80) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z605,Z4700,Z605,Z605⟩,⟨Z1718,Z5460,Z1718,Z1718⟩,⟨(R Z2634 u52 52),Z5863,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3653,(R (R Z7688 u28 28) u92 92),Z3653,Z3653⟩⟩,⟨⟨Z940,(R (R Z5019 u78 78) u106 106),Z940,Z940⟩,⟨(R (R Z1945 u46 46) u54 54),Z5556,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),(R (R Z6764 u68 68) u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3837⟩,⟨⟨(R u71 Z1163 71),(R Z5123 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R Z5654 u100 100),Z2072,Z2072⟩,⟨(R u57 Z3033 57),(R (R Z6995 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z4548,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1554,(R Z5270 u106 106),Z1554,Z1554⟩,⟨(R u127 Z2444 127),(R Z5776 u106 106),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3498,(R (R Z7512 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4915 u78 78) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u106 106),Z5486,(R (R (R Z1764 u66 66) u100 100) u106 106),(R (R (R Z1764 u66 66) u100 100) u106 106)⟩,⟨Z2661,(R (R (R Z6311 u28 28) u80 80) u92 92),Z2661,Z2661⟩,⟨Z3713,(R (R Z7747 u28 28) u92 92),Z3713,Z3713⟩⟩,⟨⟨Z1032,(R Z5044 u78 78),Z1032,Z1032⟩,⟨Z1971,Z5578,Z1971,Z1971⟩,⟨Z2878,(R Z6815 u68 68),Z2878,Z2878⟩,Z3875⟩,⟨⟨Z1196,(R Z5144 u84 84),Z1196,Z1196⟩,⟨(R u121 Z2126 121),(R Z5672 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4409,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,(R Z5174 u84 84),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5695 u100 100),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3323,(R Z7278 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),Z4608,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1614,(R Z5419 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z5811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7581,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R Z4973 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5519,Z1825,Z1825⟩,⟨(R Z2744 u54 54),(R Z6527 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3763,(R Z7810 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z1082,(R Z5089 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5610 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u128 128),(R Z6869 u68 68),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4480 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1364 u28 28),Z5220,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z5723,Z2334,Z2334⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4663,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z5444 u100 100) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,Z5841,Z2596,Z2596⟩,⟨Z3617,(R (R Z7633 u28 28) u92 92),Z3617,Z3617⟩⟩,⟨⟨Z887,(R (R Z4998 u78 78) u100 100),Z887,Z887⟩,⟨Z1911,Z5539,Z1911,Z1911⟩,⟨(R u126 Z2813 126),(R (R Z6716 u68 68) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3823⟩,⟨⟨(R u7 Z1132 7),(R Z5108 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5636,Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z6963,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1470 u30 30),Z5245,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2424 u63 63),(R Z5757 u106 106),(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3445,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z623,Z4722,Z623,Z623⟩,⟨Z1726,(R Z5468 u106 106),Z1726,Z1726⟩,⟨Z2642,(R (R (R Z5991 u28 28) u68 68) u92 92),Z2642,Z2642⟩,⟨Z3668,(R (R Z7692 u28 28) u92 92),Z3668,Z3668⟩⟩,⟨⟨(R Z966 u84 84),(R Z5025 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1953,Z5561,Z1953,Z1953⟩,⟨(R u127 Z2853 127),(R Z6773 u68 68),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z3854⟩,⟨⟨(R u71 Z1171 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),(R Z5658 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3047 121),Z7010,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4561 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1574,Z5282,Z1574,Z1574⟩,⟨Z2463,(R Z5781 u106 106),Z2463,Z2463⟩,⟨Z3509,(R (R Z7523 u28 28) u92 92),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4919 u78 78) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,Z5492,Z1771,Z1771⟩,⟨Z2665,(R Z6347 u80 80),Z2665,Z2665⟩,⟨Z3719,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3719,Z3719⟩⟩,⟨⟨Z1049,(R Z5049 u78 78),Z1049,Z1049⟩,⟨Z1975,Z5584,Z1975,Z1975⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6827 u52 52) u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3879⟩,⟨⟨Z1203,(R (R Z5151 u84 84) u106 106),Z1203,Z1203⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),(R Z5676 u100 100),(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z7205 u28 28) u75 75) u92 92),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4423 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5179 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2295,(R Z5700 u100 100),Z2295,Z2295⟩,⟨Z3333,(R (R Z7322 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),Z4616,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5427,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z5821,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R (R Z7588 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4979 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z5524 u100 100),Z1873,Z1873⟩,⟨Z2761,(R (R Z6545 u28 28) u92 92),Z2761,Z2761⟩,⟨Z3780,(R Z7821 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5093 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5617,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z6907 u28 28) u75 75) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4484 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1378,Z5228,Z1378,Z1378⟩,⟨(R Z2344 u125 125),Z5733,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R Z7411 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z509,Z4676,Z509,Z509⟩,⟨(R u65 Z1695 65),(R Z5448 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u122 122),Z5847,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,(R (R Z7646 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u90 Z899 90),(R Z5007 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1921,(R Z5545 u106 106),Z1921,Z1921⟩,⟨Z2821,(R Z6725 u68 68),Z2821,Z2821⟩,Z3827⟩,⟨⟨(R u7 Z1141 7),(R Z5113 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z5641,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6974,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨Z263,Z4520,Z263,Z263⟩,⟨Z1485,(R Z5250 u100 100),Z1485,Z1485⟩,⟨Z2429,(R Z5766 u106 106),Z2429,Z2429⟩,⟨Z3458,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z4907 u78 78) u84 84),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨Z1734,Z5475,Z1734,Z1734⟩,⟨Z2646,(R (R Z6227 u52 52) u75 75),Z2646,Z2646⟩,⟨Z3690,(R Z7730 u52 52),Z3690,Z3690⟩⟩,⟨⟨Z971,(R Z5034 u78 78),Z971,Z971⟩,⟨Z1959,Z5566,Z1959,Z1959⟩,⟨(R u127 Z2859 127),(R (R Z6792 u68 68) u80 80),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z3861⟩,⟨⟨Z1182,(R (R Z5132 u84 84) u100 100),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R (R Z5663 u100 100) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7017,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4568 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u127 Z1583 127),Z5290,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5789,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R Z4933 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5500,Z1787,Z1787⟩,⟨Z2703,(R (R Z6411 u28 28) u92 92),Z2703,Z2703⟩,⟨Z3737,(R (R Z7758 u28 28) u92 92),Z3737,Z3737⟩⟩,⟨⟨Z1056,(R Z5059 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R Z5590 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,(R (R (R Z6840 u28 28) u68 68) u92 92),Z2908,Z2908⟩,Z3939⟩,⟨⟨Z1212,(R Z5158 u84 84),Z1212,Z1212⟩,⟨Z2207,(R Z5681 u100 100),Z2207,Z2207⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7221 u75 75),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4456,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5184 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2319 u46 46),(R Z5710 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),Z4638,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5432,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2560,Z5829,Z2560,Z2560⟩,⟨Z3608,(R (R Z7592 u28 28) u92 92),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z851 65),(R Z4989 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5528 u100 100),Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R (R (R Z6563 u28 28) u52 52) u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3786,(R Z7835 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z1109,(R Z5097 u84 84),Z1109,Z1109⟩,⟨Z2030,Z5623,Z2030,Z2030⟩,⟨(R u57 Z2944 57),Z6924,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4492 u100 100),Z164,Z164⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5235 u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u126 Z2377 126),Z5739,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7417 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z518 u12 12),Z4688,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5452 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u122 122),Z5855,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3645,Z7662,Z3645,Z3645⟩⟩,⟨⟨Z922,(R (R Z5014 u78 78) u106 106),Z922,Z922⟩,⟨Z1925,(R Z5549 u106 106),Z1925,Z1925⟩,⟨Z2829,(R (R Z6751 u68 68) u75 75),Z2829,Z2829⟩,Z3831⟩,⟨⟨(R u7 Z1148 7),(R Z5119 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z5647,Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R (R Z6982 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4200⟩⟩,⟨⟨⟨Z269,Z4534,Z269,Z269⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5254 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2437 127),(R Z5771 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3472,(R (R Z7491 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z4911 u78 78) u84 84) u106 106),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z5479,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨Z2652,(R Z6299 u80 80),Z2652,Z2652⟩,⟨Z3707,(R (R Z7742 u28 28) u92 92),Z3707,Z3707⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5039 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1965,Z5570,Z1965,Z1965⟩,⟨(R u127 Z2866 127),(R (R (R Z6808 u28 28) u68 68) u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z3866⟩,⟨⟨Z1189,(R (R Z5136 u84 84) u100 100),Z1189,Z1189⟩,⟨(R u57 Z2095 57),(R (R Z5667 u100 100) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7175 u75 75),Z3071,Z3071⟩,Z4328⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4580 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1589 127),Z5299,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 Z2491 108),Z5799,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3528,Z7551,Z3528,Z3528⟩⟩,⟨⟨Z761,(R Z4959 u78 78),Z761,Z761⟩,⟨Z1805,Z5506,Z1805,Z1805⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6443 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3753,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3753,Z3753⟩⟩,⟨⟨Z1070,(R Z5064 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5594 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2916,(R (R (R Z6845 u28 28) u68 68) u92 92),Z2916,Z2916⟩,(R Z4064 u78 78)⟩,⟨⟨Z1224,(R Z5163 u84 84),Z1224,Z1224⟩,⟨(R u108 Z2216 108),(R Z5685 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u127 Z3257 127),(R (R (R Z7249 u28 28) u75 75) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29596 ok29596)
