import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s31933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 10625756967207314849808) (lf 14630764634) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 14295801989) (lf 882806693846089776) (lf 14295801989) (lf 14295801989)) (lf 1108016365787996326)) (node (node (lf 9740061028098951421958) (lf 14630469643) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1417261) (lf 7231754255613330292744) (lf 1417261) (lf 1417261)) (lf 114912724082829) (lf 2040055)) (node (node (lf 3288473609) (lf 102263037575192) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 7010456379322219577356) (lf 3959873587) (lf 3959873587)) (lf 990909030104334484) (lf 3195157)) (node (node (lf 50031738740763) (lf 954875276826345512) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 7969903248337021779988) (lf 69823216705591) (lf 69823216705591)) (lf 15101304989) (lf 3227973))) (node (node (node (lf 1335429) (lf 9060024344) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 918834387998048310) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15637995717) (lf 936859785516154954) (lf 15637995717) (lf 15637995717)) (lf 15973564586)) (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 7305649318299359805448) (lf 103915728511117) (lf 103915728511117)) (lf 6375989323) (lf 1153058410315186360)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8781397853597086302220) (lf 101717107859607) (lf 101717107859607)) (lf 16577519767) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 136350985551916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144030826654) (lf 828759098794573850) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101321423) (lf 3490125))) (node (node (node (lf 2483101701) (lf 123151744958475) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 9150566950839874437184) (lf 819750800901554310) (lf 819750800901554310)) (lf 15638077577) (lf 7449944145)) (node (node (lf 253969) (lf 1117015860944044043) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 855785093397463048) (lf 7449468967) (lf 7449468967)) (lf 6510223437) (lf 17249018049)) (node (node (lf 83418980732527781374738436) (lf 837764092583575592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 7453340366678639755276) (lf 136352328261814) (lf 136352328261814)) (lf 15101272277) (lf 3195179)) (node (node (lf 990895282651873428) (lf 123157516910646) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231119024) (lf 8560036937906308562980) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9445746397716005191888) (lf 3440987))) (node (node (node (lf 13221666949) (lf 126453166161960) (lf 13221666949) (lf 13221666949)) (node (lf 10920940888539839889416) (lf 909808496441638932) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 13893198019) (lf 679987)) (node (node (lf 1302667) (lf 1116987273641295896) (lf 1302667) (lf 1302667)) (node (lf 4362477615) (lf 7010429357724455305228) (lf 4362477615) (lf 4362477615)) (lf 1728707) (lf 3227913)) (node (node (lf 12282224791) (lf 16643981352) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221098) (lf 7969687075554907602964) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510733373595) (lf 3391803)) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 1459208065340948484) (lf 855785095410728998) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 61029942616103) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558381068294) (lf 7674701315354766327856) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1908841)) (node (node (lf 106507) (lf 15033524320) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 828743704423596040) (lf 24741897609229) (lf 24741897609229)) (lf 121510062301325) (lf 2023607)) (node (node (lf 5436219409) (lf 1035944469373550616) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 8191048000041778364428) (lf 12550824099) (lf 12550824099)) (lf 14967054535) (lf 3162391)) (node (node (lf 87421711769747) (lf 1117012562409111592) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251522628260181950494) (lf 6493992586751244533782) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8265136760400524181660) (lf 3211591))) (node (node (node (lf 1335431) (lf 1105944) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9150566945342316298294) (lf 1368103) (lf 1368103)) (lf 14027382921) (lf 892973)) (node (node (lf 112710479126669) (lf 981890277923356683) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580123788) (lf 6494001586253917896712) (lf 846773498580123788) (lf 846773498580123788)) (lf 7449862223) (lf 1007707)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 7969759128750899150860) (lf 100617327796375) (lf 100617327796375)) (lf 1108004269683425430) (lf 3244321)) (node (node (lf 1946378253) (lf 9150449846254446313516) (lf 1946378253) (lf 1946378253)) (node (lf 175926223028272) (lf 7674701303260138422298) (lf 175926223028272) (lf 175926223028272)) (lf 1008928926708908190) (lf 3260753))) (node (node (node (lf 4630618117) (lf 10470088732) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 981901275455766612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1044953874094915720) (lf 7047094321)) (node (node (lf 253963) (lf 837755296490422296) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 1071957875511640072) (lf 12819243183) (lf 12819243183)) (lf 15101206733) (lf 3187075)) (node (node (lf 954848892909928580) (lf 1008900880973791272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 8781541968785162420236) (lf 1531963) (lf 1531963)) (lf 16711950553) (lf 3391789)) (node (node (lf 1302559) (lf 112162668904506) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 7969786163542802956324) (lf 5033730115) (lf 5033730115)) (lf 1153045214564909264) (lf 3162463))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 972862189759823898) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1679437) (lf 1728691)) (node (node (lf 1433735) (lf 14227767320) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 7674512144379207122956) (lf 4362477609) (lf 4362477609)) (lf 1744981) (lf 3178765)) (node (node (lf 1677910025) (lf 981884780365135912) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 7969741118750436147220) (lf 855786745484361882) (lf 855786745484361882)) (lf 120410684874907) (lf 3522875)) (node (node (lf 14966841503) (lf 123158993305676) (lf 14966841503) (lf 14966841503)) (node (lf 14295802051) (lf 936849888703545382) (lf 14295802051) (lf 14295802051)) (lf 108203214782563847118798918) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 8486340043499488362550) (lf 11208532131) (lf 11208532131)) (node (lf 1695943) (lf 909831590682116158) (lf 1695943) (lf 1695943)) (lf 8121032745)) (node (node (lf 1155211) (lf 16644104312) (lf 1155211) (lf 1155211)) (node (lf 11068532857727317475340) (lf 7969669054559328321544) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 990904631520952460) (lf 1693419988264583256)) (node (node (lf 11879456905) (lf 774704900767809564) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 7453223273088327909388) (lf 34638307581975) (lf 34638307581975)) (lf 14564253847) (lf 3293463)) (node (node (lf 120407060603027) (lf 123153758814248) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 891813891356016662) (lf 106115691372719) (lf 106115691372719)) (lf 12913288357932669026382) (lf 3342663))) (node (node (node (lf 1597579) (lf 102263641554968) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 7822284280641524072506) (lf 56628540203047) (lf 56628540203047)) (lf 14564335813) (lf 7449927727)) (node (node (lf 112711552835717) (lf 105562176995392) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 7969741112153366380552) (lf 3288719403) (lf 3288719403)) (lf 16040730831) (lf 2105533)) (node (node (lf 14161240211) (lf 7822257242551085383708) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 7674638245168773726220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66526963769429) (lf 3162407)) (node (node (lf 86322065875085) (lf 8265096202707324796972) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 7674755346455666966554) (lf 141300197744825) (lf 141300197744825)) (lf 6510338129) (lf 3490133))) (node (node (node (lf 9463472261) (lf 1105960) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1117012562812010586) (lf 26940786663433) (lf 26940786663433)) (lf 12175202411205714526218) (lf 1657384043480219696)) (node (node (lf 647199) (lf 85770362912792) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 7674755336560062316552) (lf 16040452267) (lf 16040452267)) (lf 1008921229322190992) (lf 3350935)) (node (node (lf 116558702747780) (lf 12214255656) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957843482) (lf 8560199054298754662412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1794139) (lf 3211569)) (node (node (lf 778271) (lf 126456320278586) (lf 778271) (lf 778271)) (node (lf 13356277955) (lf 1044936279626416164) (lf 13356277955) (lf 13356277955)) (lf 15637979301) (lf 3318163))) (node (node (node (lf 1368199) (lf 12482723851) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 101166881923120) (lf 102815948431523) (lf 102815948431523)) (lf 59928551710733) (lf 2023543)) (node (node (lf 1695919) (lf 16643981336) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 8781316788803793485836) (lf 106114751766673) (lf 106114751766673)) (lf 12544308434414017740820) (lf 3326221)) (node (node (lf 5972893717) (lf 100064014286888) (lf 5972893717) (lf 5972893717)) (node (lf 12953559213) (lf 7969786154746709934100) (lf 12953559213) (lf 12953559213)) (lf 990912328639266970) (lf 3309887)) (node (node (lf 4362313753) (lf 119860995244116) (lf 4362313753) (lf 4362313753)) (node (lf 14295802051) (lf 1071957877524906022) (lf 14295802051) (lf 14295802051)) (lf 131407277777063) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 864791192469504054) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 909834889216999492) (lf 15503777987) (lf 15503777987)) (lf 2040041)) (node (node (lf 1155085) (lf 1106046) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 6125057697579801018376) (lf 95119232770189) (lf 95119232770189)) (lf 5436465223) (lf 141303956185273)) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 7453232280287582666764) (lf 101717107957911) (lf 101717107957911)) (lf 14161600663) (lf 3244315)) (node (node (lf 120409073868947) (lf 116559775957036) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 828753601236353050) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 12913288357382577569822) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 116557292929048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 981886981804605498) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14564237449) (lf 16040911055)) (node (node (lf 7527046280383705464964) (lf 1117009264881107028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 7305703361494888349704) (lf 3154468903) (lf 3154468903)) (lf 14966972615) (lf 14093884496544902529118)) (node (node (lf 46731190509587) (lf 954848891365916700) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 909828289194442764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1549291054346960920) (lf 3309863)) (node (node (lf 103914386137229) (lf 105565330604086) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 6494001601647080685604) (lf 869299194305118384) (lf 869299194305118384)) (lf 123710025179345) (lf 3277145))) (node (node (node (lf 10000375941) (lf 112155286634503) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 747674511809495052) (lf 57727649128485) (lf 57727649128485)) (lf 120410282221763) (lf 974931)) (node (node (lf 1187975) (lf 123151745089560) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 6124985642184786214924) (lf 1450033) (lf 1450033)) (lf 14698586323) (lf 3547567)) (node (node (lf 10256632915856673923078) (lf 14227767336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276715) (lf 7969669061156398088212) (lf 105015911276715) (lf 105015911276715)) (lf 12765696389844702937114) (lf 3359031)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 7305703377987562766374) (lf 14161633475) (lf 14161633475)) (lf 1605796) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 14228185172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452195) (lf 6051162634893771505672) (lf 11745452195) (lf 11745452195)) (lf 12249124496039062568972) (lf 8523800679)) (node (node (lf 139277) (lf 100064014286872) (lf 139277) (lf 139277)) (node (lf 864788446912544912) (lf 7453160222693544607756) (lf 864788446912544912) (lf 864788446912544912)) (lf 119311307415701) (lf 3260687)) (node (node (lf 32437673631771) (lf 102263037575208) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244535) (lf 7969849205141493235732) (lf 35738356244535) (lf 35738356244535)) (lf 14832853197) (lf 3522881)) (node (node (lf 6510092313) (lf 14228111444) (lf 6510092313) (lf 6510092313)) (node (lf 14295801989) (lf 936849888971980842) (lf 14295801989) (lf 14295801989)) (lf 135805726941383) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 909828291610361904) (lf 1630279) (lf 1630279)) (lf 1071984270166769830)) (node (node (lf 9731907717) (lf 14630871130) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 7453115184498247565320) (lf 26941055131685) (lf 26941055131685)) (lf 121509793849541) (lf 16712130743)) (node (node (lf 5435957257) (lf 981890277923356696) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 7305604284502109274124) (lf 12550856883) (lf 12550856883)) (lf 990910679573102740) (lf 3227925)) (node (node (lf 85231410240267290920763402) (lf 112158642372648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672815) (lf 7010456384819777716246) (lf 69823216672815) (lf 69823216672815)) (lf 14832804045) (lf 3260741))) (node (node (node (lf 1597573) (lf 2684551179) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 954863185017077814) (lf 11611185315) (lf 11611185315)) (node (lf 13356277897) (lf 972891881070067792) (lf 13356277897) (lf 13356277897)) (lf 1654954)) (node (node (lf 81000834017453136398098442) (lf 981886979388424203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 7453223270889304653832) (lf 103915460010125) (lf 103915460010125)) (lf 7449731147) (lf 1153058410315055288)) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 828755799320117260) (lf 135802102669479) (lf 135802102669479)) (lf 1108007568621060294) (lf 3522845)) (node (node (lf 8043618172539877081226) (lf 11543756844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 860289795624386718) (lf 7674638252865355120666) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101321375) (lf 3178833))) (node (node (node (lf 4630585349) (lf 126452897726488) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1035933475868033088) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15638143113) (lf 7449944113)) (node (node (lf 385041) (lf 123153758814219) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 891813890416492552) (lf 7449600047) (lf 7449600047)) (lf 12396644407632502292496) (lf 17248821441)) (node (node (lf 117108525670547) (lf 864785690750451752) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 7969849200743446724620) (lf 136352328261814) (lf 136352328261814)) (lf 1777877) (lf 3244331)) (node (node (lf 990895282651873420) (lf 126456051843126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620096901296) (lf 828759099465662500) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1013431976714764496) (lf 3473755))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 909809595953266710) (lf 1400875) (lf 1400875)) (lf 14698537163) (lf 111830139851395718072385586)) (node (node (lf 1433739) (lf 12482723864) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 7231790286609372577804) (lf 35737416605737) (lf 35737416605737)) (lf 1728659) (lf 3260681)) (node (node (lf 819742003734659206) (lf 1032232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 828752501322055700) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610245066955) (lf 3440955)) (node (node (lf 14966579355) (lf 12885934144) (lf 14966579355) (lf 14966579355)) (node (lf 1459212463387459588) (lf 882806693175001126) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 57731273252903) (lf 3408241)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 15436071014) (lf 3422871587) (lf 3422871587)) (node (lf 1468229558850871302) (lf 7674755358550294872112) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 8121032807)) (node (node (lf 221195) (lf 15436144742) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 7969660047360073564168) (lf 26941055082509) (lf 26941055082509)) (lf 990906280989769924) (lf 2039929)) (node (node (lf 9731940489) (lf 123153758814232) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 8559982881516640485388) (lf 12550824083) (lf 12550824083)) (lf 16577716441) (lf 3211543)) (node (node (lf 102815008792731) (lf 119855223881768) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405495) (lf 828753600967917590) (lf 106115691405495) (lf 106115691405495)) (lf 1826911) (lf 3227975))) (node (node (node (lf 1597575) (lf 196619) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 8486511180285328752694) (lf 30239724216359) (lf 30239724216359)) (lf 15638143175) (lf 7315497005)) (node (node (lf 112711552868493) (lf 1008911876090232843) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 828753600028393480) (lf 846771849111306380) (lf 846771849111306380)) (lf 14027448523) (lf 1007675)) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8191120057635816423436) (lf 105015642742935) (lf 105015642742935)) (lf 1108007568620961942) (lf 3277089)) (node (node (lf 15944730714125) (lf 7822338316140471222316) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 7969849208440028119066) (lf 106115691421881) (lf 106115691421881)) (lf 1843297) (lf 3342673))) (node (node (node (lf 2483200005) (lf 10469212171) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 8486511196778003169364) (lf 26940786663461) (lf 26940786663461)) (lf 1044953874766020744) (lf 1657385143260479568)) (node (node (lf 385035) (lf 954848888546885656) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 7969849198544423469064) (lf 16040468655) (lf 16040468655)) (lf 14027432081) (lf 3195139)) (node (node (lf 116558702747794) (lf 1035922479140667432) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576050203) (lf 7674755338759085572108) (lf 34638576050203) (lf 34638576050203)) (lf 2040025) (lf 3457325)) (node (node (lf 253979) (lf 116560715481146) (lf 253979) (lf 253979)) (node (lf 5033746499) (lf 8560081973902582349860) (lf 5033746499) (lf 5033746499)) (lf 1153045214430691536) (lf 3211615))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (node (lf 10994520702001000833034) (lf 101166076616740) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 44535388921925) (lf 16510501042)) (node (node (lf 1695879) (lf 14630469656) (lf 1695879) (lf 1695879)) (node (lf 3288670225) (lf 7969660049559096819724) (lf 3288670225) (lf 3288670225)) (lf 48933972254741) (lf 3195149)) (node (node (lf 5972893719) (lf 1008906378532012072) (lf 5972893719) (lf 5972893719)) (node (lf 12953559227) (lf 828755799856988180) (lf 12953559227) (lf 12953559227)) (lf 999920078253867210) (lf 3162431)) (node (node (lf 999903581552459926) (lf 126457528238156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 972878685722574886) (lf 1614019) (lf 1614019)) (lf 108203214782563847118798886) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 7822284278442500816950) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 936853188446388286) (lf 15503843527) (lf 15503843527)) (lf 16712016103)) (node (node (lf 1269899) (lf 16643981323) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786243596) (lf 8191029983444245594120) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 990906280989720716) (lf 1693419988130267224)) (node (node (lf 14026940553) (lf 10469310492) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 6272640659568023879692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16577667223) (lf 3326231)) (node (node (lf 120409073885339) (lf 136347898544168) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691372703) (lf 972878684648833046) (lf 106115691372703) (lf 106115691372703)) (lf 12913153249393756454942) (lf 3162443))) (node (node (node (lf 1335443) (lf 102258473893899) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8486367067296275890234) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15638077637) (lf 8523735087)) (node (node (lf 112711552966797) (lf 981896874993221643) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8560036922513145774088) (lf 3288719399) (lf 3288719399)) (lf 13893198023) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 9150422815860589019164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 7969786150348663422988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332287332377) (lf 3211559)) (node (node (lf 103914386186389) (lf 9150539918246993887276) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 7969903251635556663322) (lf 141300197744817) (lf 141300197744817)) (lf 6510288977) (lf 3178841))) (node (node (node (lf 10000343173) (lf 327691) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 101164197568520) (lf 57727649128487) (lf 57727649128487)) (lf 12175256455500754599946) (lf 974965)) (node (node (lf 647215) (lf 327704) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 5534689831825006821388) (lf 12819226791) (lf 12819226791)) (lf 1728595) (lf 3449251)) (node (node (lf 1237015) (lf 12482723880) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 8781559983183671934988) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 52232909840411) (lf 3244337)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7674755351953225105444) (lf 13624713411) (lf 13624713411)) (lf 1900740) (lf 3342687))) (node (node (node (lf 1630343) (lf 12885426187) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 1044931878425788464) (lf 11611234467) (lf 11611234467)) (lf 44535388872717) (lf 8523817079)) (node (node (lf 7600842271574581133446) (lf 1032216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 6051207673089068548108) (lf 864788446912544912) (lf 864788446912544912)) (lf 12544308436063486509076) (lf 3162383)) (node (node (lf 48929945329673) (lf 864793387331960872) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 855785094202769428) (lf 12953559197) (lf 12953559197)) (lf 999919527894007962) (lf 3350935)) (node (node (lf 6509797401) (lf 123159530176596) (lf 6509797401) (lf 6509797401)) (node (lf 14295867589) (lf 7674755353052736733222) (lf 14295867589) (lf 14295867589)) (lf 135805324288199) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 7822338321638029361206) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 936856486981271620) (lf 15503843527) (lf 15503843527)) (lf 16040681643)) (node (node (lf 42334217805837) (lf 1032203) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 6272631650169745866760) (lf 103915460059277) (lf 103915460059277)) (lf 6376005711) (lf 141303956054201)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 7674593209172499939340) (lf 105015777091751) (lf 105015777091751)) (lf 16577716423) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 119858310889516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299327662) (lf 7969741122048971030554) (lf 864796144299327662) (lf 864796144299327662)) (lf 15101321435) (lf 3375437))) (node (node (node (lf 1089541) (lf 119855827861528) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1035930177333149754) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15637979273) (lf 16040911023)) (node (node (lf 7527046286980976582794) (lf 116556688949259) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 7453277314084833198088) (lf 4228243499) (lf 4228243499)) (lf 16040714439) (lf 14093884496544902529086)) (node (node (lf 46731190542357) (lf 1116978477951549468) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 936849886958714892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12691900407449987481624) (lf 3326247)) (node (node (lf 121506572181645) (lf 112162400469046) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545776) (lf 828753601907441700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141302345490641) (lf 3342681))) (node (node (node (lf 11074117765) (lf 123151745089543) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 101164466003980) (lf 57727112224777) (lf 57727112224777)) (lf 13758980291) (lf 974899)) (node (node (lf 1302673) (lf 11543085080) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 6272559594774731063308) (lf 35737416622125) (lf 35737416622125)) (lf 14295916739) (lf 3383707)) (node (node (lf 10256632915856606773254) (lf 14630469672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 8191029990041315360788) (lf 105015911276699) (lf 105015911276699)) (lf 12765696388194831515674) (lf 3424567)) (node (node (lf 6375596055) (lf 119859653066816) (lf 6375596055) (lf 6375596055)) (node (lf 945866985711370435) (lf 7453277330577507614758) (lf 945866985711370435) (lf 945866985711370435)) (lf 15570862244) (lf 3424615))) (node (node (node (lf 9739988966106397196292) (lf 14227767307) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 6272523563778688778248) (lf 12550791339) (lf 12550791339)) (lf 12249124497688531337228) (lf 8523800631)) (node (node (lf 3288473613) (lf 864793387331960856) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 6125012663782550487052) (lf 105564995960976) (lf 105564995960976)) (lf 990910679573217476) (lf 3293455)) (node (node (lf 32437539397651) (lf 1008911876090232872) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956091) (lf 7969876226739257507860) (lf 69823350956091) (lf 69823350956091)) (lf 14832853149) (lf 3547567)) (node (node (lf 10625612833327407104016) (lf 123159932829786) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1613957) (lf 972878685991010346) (lf 1613957) (lf 1613957)) (lf 135805726941351) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (node (lf 1468216364241534982) (lf 972878686393663536) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1108013067185733798)) (node (node (lf 79174032212100) (lf 15033171975) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 7674476113383164837896) (lf 26941055131661) (lf 26941055131661)) (lf 112713566560397) (lf 2023655)) (node (node (lf 401425) (lf 105561572507672) (lf 401425) (lf 401425)) (node (lf 12282388643) (lf 7453178237092054122508) (lf 12282388643) (lf 12282388643)) (lf 14564352199) (lf 3277077)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 7969687076654419230742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832803997) (lf 3342661))) (node (node (node (lf 1138823) (lf 94560952975371) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 8265123229802647207990) (lf 11611185285) (lf 11611185285)) (lf 14564335815) (lf 15973564586)) (node (node (lf 86321394720901) (lf 102263037575179) (lf 86321394720901) (lf 86321394720901)) (node (lf 846773498580123812) (lf 7969732104954111623176) (lf 846773498580123812) (lf 846773498580123812)) (lf 6375989319) (lf 1121531562716496056)) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 7305676342096147333132) (lf 105015642841255) (lf 105015642841255)) (lf 999917878626533526) (lf 3178785)) (node (node (lf 1286173) (lf 7527091331768779194412) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7969786158045244817434) (lf 1581121) (lf 1581121)) (lf 14967070927) (lf 3211601))) (node (node (node (lf 1409392645) (lf 136348502523928) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1116998269160849472) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1044953874766020804) (lf 7449747505)) (node (node (lf 647185) (lf 85764591550488) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 972878683709308936) (lf 11879702699) (lf 11879702699)) (lf 14027448525) (lf 141303889002688)) (node (node (lf 117108525670533) (lf 918828887084204072) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 7453376395475658784780) (lf 16644513974) (lf 16644513974)) (lf 16711885013) (lf 3260715)) (node (node (lf 8117414155484147122316) (lf 136351656640566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 7305703376888051138596) (lf 1597507) (lf 1597507)) (lf 1153045214564942040) (lf 3490139))) (node (node (node (lf 73735) (lf 11543085067) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 765696606900404250) (lf 32438747504683) (lf 32438747504683)) (lf 14698504387) (lf 2023635)) (node (node (lf 1695883) (lf 12885426200) (lf 1695883) (lf 1695883)) (node (lf 3288703017) (lf 7305577262904345001996) (lf 3288703017) (lf 3288703017)) (lf 14698569923) (lf 3293449)) (node (node (lf 1677910037) (lf 837769590141796392) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844155546) (lf 7969732111551181389844) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610245066907) (lf 3473723)) (node (node (lf 12819095703) (lf 116561923440716) (lf 12819095703) (lf 12819095703)) (node (lf 1459212463857246212) (lf 891813892429758502) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 65428391780423) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 16644030584) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106338197510) (lf 882809992917844030) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7047274537)) (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 8191020976244990836744) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 936861435992506508) (lf 13872496543863466164312)) (node (node (lf 11879456909) (lf 1117019159478976536) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 8781343810401557757964) (lf 837769598262853778) (lf 837769598262853778)) (lf 14967054487) (lf 3227927)) (node (node (lf 120407194837147) (lf 1035951066443415592) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405487) (lf 7453232285785140805654) (lf 106115691405487) (lf 106115691405487)) (lf 69825498701915) (lf 3260743))) (node (node (node (lf 1204363) (lf 1138712) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 1008906380545622070) (lf 56628003282983) (lf 56628003282983)) (lf 14564253833) (lf 1957999)) (node (node (lf 95118293049477) (lf 1035933476472012864) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580074636) (lf 7305658325498614562824) (lf 846773498580074636) (lf 846773498580074636)) (lf 14027448519) (lf 208915397509228)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 8560054939110678544396) (lf 135802505322663) (lf 135802505322663)) (lf 1108007568218308758) (lf 3326241)) (node (node (lf 1946329101) (lf 8265060173910305767468) (lf 1946329101) (lf 1946329101)) (node (lf 106115691421873) (lf 8781505947684724785178) (lf 106115691421873) (lf 106115691421873)) (lf 53332690018385) (lf 3391829))) (node (node (node (lf 4630683653) (lf 10470121500) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 1117009264277127252) (lf 22542605918217) (lf 22542605918217)) (lf 1663051) (lf 1657385143260479536)) (node (node (lf 647179) (lf 1008892084880637976) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 7453367386077380771848) (lf 11745452199) (lf 11745452199)) (lf 123709085556881) (lf 3252619)) (node (node (lf 116558232961156) (lf 1116987273641295912) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 7969903243938975268876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15101272277) (lf 3506477)) (node (node (lf 253975) (lf 119859250413626) (lf 253975) (lf 253975)) (node (lf 5570617411) (lf 855785095276511268) (lf 5570617411) (lf 5570617411)) (lf 6913024067) (lf 3244383))) (node (node (node (lf 1122439) (lf 12214255627) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 101166210785318) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 44535388921869) (lf 991349)) (node (node (lf 1433759) (lf 15033171992) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 8191020978444014092300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12544308436063486623812) (lf 3244301)) (node (node (lf 48929945346057) (lf 1035927976698888232) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107373) (lf 7969759133148945661972) (lf 12685107373) (lf 12685107373)) (lf 999920078253867162) (lf 3244351)) (node (node (lf 2080612377) (lf 136353133035596) (lf 2080612377) (lf 2080612377)) (node (lf 117111747289283) (lf 999900283486847014) (lf 117111747289283) (lf 117111747289283)) (lf 135805726957799) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8486367065097252634678) (lf 12013838499) (lf 12013838499)) (node (lf 1892551) (lf 972881985465417790) (lf 1892551) (lf 1892551)) (lf 1908967)) (node (node (lf 1400971) (lf 16644137080) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 7453178234893030866952) (lf 97318390292645) (lf 97318390292645)) (lf 1695823) (lf 141303956299961)) (node (node (lf 14027202705) (lf 864776894657396764) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 828753600296828940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967005383) (lf 3162395)) (node (node (lf 120407194820755) (lf 100067101294636) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 1071957876451164182) (lf 105015911309487) (lf 105015911309487)) (lf 105785658228184424664121374) (lf 3195211))) (node (node (node (lf 1597587) (lf 105557411430407) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9150449853951027707962) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027366537) (lf 69826438291535)) (node (node (lf 6346382602072256233604) (lf 1008918473160097803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 6494019600652427411464) (lf 4228259887) (lf 4228259887)) (lf 14966972619) (lf 17181671612)) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 855785093665898508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66526426865689) (lf 3227943)) (node (node (lf 103914386186381) (lf 9150593961442522431532) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 8560226083593100328986) (lf 106115557171377) (lf 106115557171377)) (lf 1585320401457315920) (lf 3211609))) (node (node (node (lf 11074084997) (lf 1138728) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 666609718516678668) (lf 57727112241161) (lf 57727112241161)) (lf 120410416455883) (lf 958547)) (node (node (lf 81605370723245044590002182) (lf 105557411561496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 5682263784414951669772) (lf 16040452263) (lf 16040452263)) (lf 6107603027) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 12885426216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124557991190806554) (lf 8781695091172493295628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12765696389844703002698) (lf 3260721)) (node (node (lf 4228112411) (lf 12483280954) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 828755801064947750) (lf 14161584323) (lf 14161584323)) (lf 1900708) (lf 3440993))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 114361558327376) (lf 12550774955) (lf 12550774955)) (lf 12249124497688531386436) (lf 8121147495)) (node (node (lf 1187857) (lf 837769590141796376) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 6272568601973985820684) (lf 105564995961004) (lf 105564995961004)) (lf 119311307530389) (lf 3211535)) (node (node (lf 5972893705) (lf 918836583665713192) (lf 5972893705) (lf 5972893705)) (node (lf 12684992669) (lf 882806691967041556) (lf 12684992669) (lf 12684992669)) (lf 15101305051) (lf 3375425)) (node (node (lf 4362313745) (lf 126458065109076) (lf 4362313745) (lf 4362313745)) (node (lf 1679557) (lf 828759099868315690) (lf 1679557) (lf 1679557)) (lf 135805324288167) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 85771235328007) (lf 1138821) (lf 1138821)) (node (lf 801734203301724323) (lf 8043699250522946633782) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14027382981) (lf 1071964475802632260) (lf 14027382981) (lf 14027382981)) (lf 1949898)) (node (node (lf 80999653353768227677749252) (lf 1138814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 6493992579054663139336) (lf 103915728511141) (lf 103915728511141)) (lf 7449747535) (lf 136904835801273)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 7969741114352389636108) (lf 105015777091735) (lf 105015777091735)) (lf 14966907031) (lf 3293467)) (node (node (lf 8043492070650799079562) (lf 123156845821996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144299327646) (lf 7674611231267590848538) (lf 864796144299327646) (lf 864796144299327646)) (lf 123710025195727) (lf 3391821))) (node (node (node (lf 872488965) (lf 123151744958471) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 8043735284817523802176) (lf 100617059360931) (lf 100617059360931)) (lf 15638143185) (lf 131407076245678)) (node (node (lf 7527046286980775231620) (lf 1008926169741606923) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 7969786148149640167432) (lf 7449468971) (lf 7449468971)) (lf 16040845519) (lf 14093884496544902398014)) (node (node (lf 46731190509573) (lf 11543085096) (lf 46731190509573) (lf 46731190509573)) (node (lf 136902151184567) (lf 972878683977744396) (lf 136902151184567) (lf 136902151184567)) (lf 1549304248486494232) (lf 3457321)) (node (node (lf 846763051944411276) (lf 116560447045686) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 7305658340891777351716) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 123709890961617) (lf 3359067))) (node (node (node (lf 13221601413) (lf 123151745089547) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 909804098395127820) (lf 57727649128457) (lf 57727649128457)) (lf 14698520779) (lf 1007699)) (node (node (lf 1433745) (lf 954857684640038936) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 6493920523659648335884) (lf 35737416622121) (lf 35737416622121)) (lf 14295916691) (lf 3178761)) (node (node (lf 100615985488019) (lf 15033172008) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 828747003763834900) (lf 105015911211163) (lf 105015911211163)) (lf 122610379350219) (lf 3522871)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 7969786164642314584102) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3457383))) (node (node (node (lf 9740061023700435124228) (lf 14228217940) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550758563) (lf 6493884492663606050824) (lf 12550758563) (lf 12550758563)) (lf 114912724082885) (lf 7986798647)) (node (node (lf 5435957261) (lf 981886979388424216) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 6272586616372495335436) (lf 105564995944592) (lf 105564995944592)) (lf 990910679573217428) (lf 3326223)) (node (node (lf 50029725442067) (lf 1116998268757737512) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 7969885233938512265236) (lf 35738356211759) (lf 35738356211759)) (lf 15101305045) (lf 3178821)) (node (node (lf 10625756948515482959888) (lf 126458467762266) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 14295867589) (lf 999900283755282474) (lf 14295867589) (lf 14295867589)) (lf 131407143297191) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 15033417824) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1044936280431722544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1108016365720617126)) (node (node (lf 1138699) (lf 15033491552) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 5534689829625983565832) (lf 59926672416811) (lf 59926672416811)) (lf 114912724033677) (lf 16577781943)) (node (node (lf 663569) (lf 1008918473160097816) (lf 663569) (lf 663569)) (node (lf 12282388627) (lf 7969687071156861091852) (lf 12282388627) (lf 12282388627)) (lf 14564352151) (lf 3326229)) (node (node (lf 85232590957989897410068490) (lf 1035947767908483112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 6272631657866327261206) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 14832738461) (lf 3162439))) (node (node (node (lf 1204359) (lf 196615) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 8486484158687564480566) (lf 94569074278532) (lf 94569074278532)) (lf 15638077639) (lf 893005)) (node (node (lf 95118293082253) (lf 918839882200645643) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 8560027915313891016712) (lf 792728653582860428) (lf 792728653582860428)) (lf 7449731143) (lf 1040507)) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 7453250294686092181516) (lf 105015642841239) (lf 105015642841239)) (lf 1108007568621060246) (lf 3211553)) (node (node (lf 1946378261) (lf 8043600165833586163756) (lf 1946378261) (lf 1946378261)) (node (lf 4362592305) (lf 936849887898239002) (lf 4362592305) (lf 4362592305)) (lf 14967070879) (lf 3244369))) (node (node (node (lf 2483134469) (lf 9060728856) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 1117004866230616140) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 972891882010476680) (lf 7315726385)) (node (node (lf 90119) (lf 10469212184) (lf 90119) (lf 90119)) (node (lf 11879702695) (lf 1044936277747367944) (lf 11879702695) (lf 11879702695)) (lf 123709085573325) (lf 3162371)) (node (node (lf 85771907383428) (lf 954857684640038952) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 8560181039900245147660) (lf 16644571321) (lf 16644571321)) (lf 1843417) (lf 3309867)) (node (node (lf 990895282651824268) (lf 12214845494) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4765294659) (lf 7453277329477995986980) (lf 4765294659) (lf 4765294659)) (lf 1153045214564942032) (lf 3539291))) (node (node (node (lf 188423) (lf 864785690750451723) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 909811794976522266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8043708269824413548682) (lf 2023603)) (node (node (lf 1302663) (lf 13690830872) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 7453151215494289850380) (lf 4362477613) (lf 4362477613)) (lf 14698569875) (lf 3326217)) (node (node (lf 48929945346069) (lf 864791188308672552) (lf 48929945346069) (lf 48929945346069)) (node (lf 846779546229620890) (lf 828753600833699860) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610245001371) (lf 3506491)) (node (node (lf 14966579351) (lf 119860458373196) (lf 14966579351) (lf 14966579351)) (node (lf 13758931139) (lf 909828290939273254) (lf 13758931139) (lf 13758931139)) (lf 61029808136231) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 7822257256844736544822) (lf 3422904355) (lf 3422904355)) (node (lf 1630403) (lf 891817192172601406) (lf 1630403) (lf 1630403)) (lf 66527500754985)) (node (node (lf 614411) (lf 15436177510) (lf 614411) (lf 614411)) (node (lf 11068532859376786292748) (lf 828744803935240200) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 990906280989769868) (lf 1693419988264583272)) (node (node (lf 14026940557) (lf 136347898544152) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 828752500785184780) (lf 1499191) (lf 1499191)) (lf 16577667271) (lf 3277079)) (node (node (lf 102814874558611) (lf 1117015860944044072) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 6494019608349008805910) (lf 106115691405471) (lf 106115691405471)) (lf 69825364451407) (lf 3293511))) (node (node (node (lf 1335435) (lf 100064618266648) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1035927978309894198) (lf 56628540153895) (lf 56628540153895)) (lf 15637995657) (lf 8523735143)) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 7453232278088559411208) (lf 1433647) (lf 1433647)) (lf 14966989007) (lf 2105565)) (node (node (lf 12013756563) (lf 10470015004) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 7453277316283856453644) (lf 135802505322647) (lf 135802505322647)) (lf 1777753) (lf 3195173)) (node (node (lf 1279038238836817932) (lf 9150503889449974857772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 7969885237237047148570) (lf 106115691389105) (lf 106115691389105)) (lf 6510338137) (lf 3424597))) (node (node (node (lf 4630814725) (lf 819740903148535836) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 9150621008329054142554) (lf 57727112241189) (lf 57727112241189)) (lf 99739700883462732043010058) (lf 1657385143260282928)) (node (node (lf 385055) (lf 1116978477548142616) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 7674728314962298044424) (lf 12819226795) (lf 12819226795)) (lf 15101206673) (lf 3318163)) (node (node (lf 954848892909928580) (lf 94566456066088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 8191264172823892541452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16711950553) (lf 3178801)) (node (node (lf 516127) (lf 123157785346106) (lf 516127) (lf 516127)) (node (lf 6644359235) (lf 972878685588357156) (lf 6644359235) (lf 6644359235)) (lf 6913024035) (lf 3277151))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 101166210834470) (lf 11745468587) (lf 11745468587)) (lf 42336231399437) (lf 958549)) (node (node (lf 1695903) (lf 15435874328) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 8559955859918876213260) (lf 106114751783085) (lf 106114751783085)) (lf 12544308436063486623764) (lf 3260685)) (node (node (lf 1677893641) (lf 1116992771199516712) (lf 1677893641) (lf 1677893641)) (node (lf 12685107357) (lf 828759098391920660) (lf 12685107357) (lf 12685107357)) (lf 999920078253801626) (lf 3277119)) (node (node (lf 4362330141) (lf 13691240524) (lf 4362330141) (lf 4362330141)) (node (lf 13758931139) (lf 1044936279760633894) (lf 13758931139) (lf 13758931139)) (lf 131407277777095) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 9150449851752004452406) (lf 11476983971) (lf 11476983971)) (node (lf 13893165251) (lf 1044939579503476798) (lf 13893165251) (lf 13893165251)) (lf 16712016103)) (node (node (lf 1663115) (lf 1032199) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 7969687068957837836296) (lf 97318390292621) (lf 97318390292621)) (lf 5436465227) (lf 141303956185305)) (node (node (lf 936845489248239752) (lf 918820090991149084) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107957927) (lf 7305658327697637818380) (lf 101717107957927) (lf 101717107957927)) (lf 14967005335) (lf 3195163)) (node (node (lf 120409073901723) (lf 112161729380396) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 7969732114849716273178) (lf 105015911309471) (lf 105015911309471)) (lf 12913288357932668928030) (lf 3244363))) (node (node (node (lf 1597603) (lf 105562176487448) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 954865384040333370) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15638143173) (lf 13503584176538181550126)) (node (node (lf 7526974222789667537028) (lf 112158642372619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 828759097586614280) (lf 7449485359) (lf 7449485359)) (lf 16040714443) (lf 69826438225983)) (node (node (lf 15944596496403) (lf 9150539909450900865052) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076626847213796245654) (lf 882806691430170636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66526963769369) (lf 3260711)) (node (node (lf 121506572230797) (lf 102266795671606) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 8781587012478017601562) (lf 141300197695665) (lf 141300197695665)) (lf 123710025212113) (lf 3227993))) (node (node (node (lf 13221568645) (lf 100059182333963) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 666609718919331852) (lf 26940786647049) (lf 26940786647049)) (lf 13893214411) (lf 958515)) (node (node (lf 1187979) (lf 119852807553048) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 6051198665889813790732) (lf 16040583343) (lf 16040583343)) (lf 1745107) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 13690830888) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916399648923) (lf 828744804740546580) (lf 103916399648923) (lf 103916399648923)) (lf 12765696389844703002650) (lf 3309873)) (node (node (lf 6375596059) (lf 112163071557696) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 828759099599880230) (lf 13624729795) (lf 13624729795)) (lf 15570862244) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 13690830859) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649251) (lf 5460866824533992112136) (lf 102816082649251) (lf 102816082649251)) (lf 12249124497688531386380) (lf 8121147447)) (node (node (lf 1140957193) (lf 864791188308672536) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 6493929530858903093260) (lf 97318457409680) (lf 97318457409680)) (lf 117112149942421) (lf 3244303)) (node (node (lf 1269787) (lf 1008908577555300392) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 909828289731313684) (lf 1564735) (lf 1564735)) (lf 14832853205) (lf 3408193)) (node (node (lf 6510092317) (lf 136353669906516) (lf 6510092317) (lf 6510092317)) (node (lf 1745093) (lf 909828291207708714) (lf 1745093) (lf 1745093)) (lf 128108608413863) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8265060179407863906358) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 1071965575314260038) (lf 14564253893) (lf 14564253893)) (lf 1949866)) (node (node (lf 81000833945388945089052676) (lf 1008906378532012043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 828752500516749320) (lf 97318390243469) (lf 97318390243469)) (lf 5302214727) (lf 1153058410315186392)) (node (node (lf 1812127763) (lf 102265050841116) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 8560036924712169029644) (lf 135802505339063) (lf 135802505339063)) (lf 16577716375) (lf 3326235)) (node (node (lf 8043618172539944263818) (lf 126455380754476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 7969759136447480545306) (lf 864796144299262110) (lf 864796144299262110)) (lf 123710025195679) (lf 3457357))) (node (node (node (lf 1409359877) (lf 123154362794008) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 954868682575216704) (lf 127005875298467) (lf 127005875298467)) (lf 14564335753) (lf 7449976881)) (node (node (lf 139275) (lf 119855223881739) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 8560081958509419560968) (lf 4228243495) (lf 4228243495)) (lf 1712209) (lf 17249018081)) (node (node (lf 10182728842672787832836) (lf 819749693805658152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12886417590) (lf 999900281742016524) (lf 12886417590) (lf 12886417590)) (lf 1549304248956297240) (lf 3162411)) (node (node (lf 990878240020267148) (lf 119858981978166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151792) (lf 7969741127546529169444) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 141302345441489) (lf 3391835))) (node (node (node (lf 11074183301) (lf 126452897726504) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331929636) (lf 909804098797781004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 120410416439491) (lf 811059)) (node (node (lf 1695889) (lf 1008900880973791256) (lf 1695889) (lf 1695889)) (node (lf 3288719401) (lf 828743704692031500) (lf 3288719401) (lf 3288719401)) (lf 1794259) (lf 3211529)) (node (node (lf 12282159251) (lf 15435874344) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 7453178241490100633620) (lf 102816351084699) (lf 102816351084699)) (lf 121510733439131) (lf 3359035)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (node (lf 11953868503918561476612) (lf 8560081975002093977638) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 61029942616135) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 14630838362) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6862972516324592599178) (lf 828739306377019400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 121510062301387) (lf 16712130791)) (node (node (lf 139273) (lf 1035930175722176536) (lf 139273) (lf 139273)) (node (lf 1466419) (lf 828747003226963980) (lf 1466419) (lf 1466419)) (lf 972894631594852500) (lf 3178773)) (node (node (lf 50031738724379) (lf 105561572507688) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 7674755343157132083220) (lf 69823350956087) (lf 69823350956087)) (lf 15101305037) (lf 3195205)) (node (node (lf 10625756967207314882576) (lf 136354072559706) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 13758931077) (lf 855785096081817648) (lf 13758931077) (lf 13758931077)) (lf 1108016365787996358) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p31933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25064a1894106f6253a3c3cd630f0d36360468ccc8f17035437b87ed0f16356a6c5ccbd0db93626032808f0d9e35726c3c7170f11361669282009b070f2c2294cd199a203526c0c2b9193135fe08a8d7a9afb1e243cac7ff0f2935ee04a82c501e51bce03280d50de61ff436e807d000e326a6bcc0d50de61bdc3fe87ed0dba1e2c03d8009080935de03882c701e535d636f87ff0efe0f826b9c0811ae333e41004d6983aa022c6b44d6f81be35b607882f69ad70c4439c4d69823e359e1888ccc99bf035437b87ed0f16337a6b2c0d50de6358e3fe8d618efa0f826afc0df05f53536080849f1a99357624b806519b9101e03284069ab3356406a4d5b80ca102a6acc6f70dc201f237ec6fd01a9166635b85989aaf1adc1c44d5585020bda0abc06502d2055a6a9c0db01da0bda6a8c30f0481353e37087a69a9b0974366c0650d99352e37980d49937326c11a47eb900a1fac331496586f625926a4c065049a010403c4d4786960e123a9c6e10ea535160b480ff04a20acc39c4d4380ca010c03d4ca98392036c07686b7070e0e9417d473980ca336c3e887390466004c0038ca899b70194372871119b5334666882389a8301940b481588edf1f7c3b74cb381aa32cc1004d3f81b603b417d4d3d85020bca69dccd50e3132de00c80d5196e1b2a3a3c7d10e8d1e063f687808f231dcc3c84d39875e0bea368c6d101a934de02d82991a6b084c11346f58dea035265cc34b01aa32e40c14cc38422330a699c06501ee027403d8d318dc21bb2133c34b04cd32460388c909a5f0b241cf4d2d811a099a695c25f1a531cf43fb4d138cda344a693c37b07511d8640287609a4b3354394474f80da1d3a68fc10d1a3d348e3d587730de1348616382fa99e30244086829f19e1347e14f82f69a3b0b1c1204d1b8d1e346635687f1100a200a39ec7e70e79345e06d80e719b1345620a852c8daf1b5c3d84c91858e3242689c6730d1d344640987bf900a1efa687c6770d1e0c4c12983a89a1b0ba41d447f38fea1fca37dc6fb01a91eb640287ac8e9f044466c473f8e7e1d3c17647758a8213f23afc3a90eea1d7a685c30107020d3a407c811101e3212380c7010ffe1b7a684c4b101e5341e25e85a8993b01bc0f28c9c9a0b01a437c873701aa18d411d4d0384d2035465b87409a031ff439f4cff8b7214a267ec2090bce08ea67dc7ed0e6933e639486e18fda1b8267bc06702ad33d60b481fa999b019c6664cf390221d7a375c7ff0dd51af636d86bc99e3016c05a4ce1811a01a41048ce104d21ccc677c7ff0e8133466688734999701a46704731839606a406a809f0da31bcc3fe86e88d9f1e4406a86d10df91b2639887390d921b3c36e878f199533b637b80d48d9b035437986f70d921b3436e878b1997332c03e4ceb878e33a606a84070dee339e3f6878a99cb16a42914ce38e721f443c74ce1841208d266fc5e719bb0f2c2064cdb80f200140aa47518ffe1d4266cc0530109335e04b84ab01e5334e66980d4999f333c06a4cd58fda1c32669c70d19a31fb437b4ccf8df231740aa4ccd81aa1bdc366870d02b51d5e3678756999700242034cc980b6089a384c7fd0e1132c60338cb0998f019c02080ff02d2331603c8c9781aa325c36e4cc385a601c418d82408e371f7c38d4ca5994a1cc2660c1d302a932fe3fe87308e2f1ffc38b4cbd8ffa1e1a65dc0d50dee1b343c5840499731c5c65bc7ff0de932d639281fc9967325c392419f8126067a658c11f195f035437b86cd0e1a055a656c10b010932ae09081628e1f1c3c3ef87369953055403c8ca78e1232963fe86dc99471c9c650c7ff0e01327e3678738993b0c740b14c9b8e72035436786fa8347024c0d14c99841208ca0d1c1290345325e3fe86f2992b036c06e83a2992701c41698c91842209023f2c64d0dab1b543f24c8f8ce61aec646cc310d1930ce0118037044d200635d86db901e1b6c3aec8010d59160e04981a2873b19cc619439b873a03b41cd43f387e6160c27d46d98db21d72645c2190cd5322630b869e8daf1b5c3fc4c878152124a642c67318fd320e62d80388eeb1b6c3ba4c818cf61af23acc8110eb131fe35386bc98fb10641ed46918cda1a423d7c7f50f5d31ee3e287d90ecd1ef640887bc98f31ef440887ee8da71b4c3ad831498ef0b3c13f4c758af2117424547d58b6a1fcc3fa87d498e70854109836698e3147428a813298df01b4088808498db04940a3452b87ae14aa635c121028d1d3e3fe874e98d30db41b34c6781b6037c2d44c658d021a923b5c7fd0ed5318e1b886b498c300240028001093210140ab8c5f8f1a31763ef870e8be717cc3354c5b842a19aa62cc6810d3d315e25e80f298ab15fc2474c5380da02123e4c7fd0f9131460908148989f15fc2494a3593520db451a4c4d89861e1c3fe87a28b770b2c31e452b812e12cc23345258a56199429245b78b7616dc35a4c4b883a1492624c09707a611f42558466988f1ab41d48803100a1dda622c3750d69310e2c386b49883155461fc6ad0f7a20444004c3d842e09fa61dc28d18731ab43a587e7101130de2bf86b4986b17f46134c338d1e1aec618c7ef185f20444074c2d82620672615c66d0cee1a4226ec4db09ba00e2614c6ab06020de41a64c27842e0b3412444758c4e11d2612c2e70c520a32346c66d0d19) (ReplayFast.packedGroup 6 0x8d2729c08f09461e4a728c01f044d393e2bc85709c9b017405b4e4b879639262068e479b1601f2722c067100a317c0ad4e43835a0272720c2b5074e0e1271fc0430202097403e4e3d856a0e9c37d876d070938ee2c081c69c73010c2068e379b1601ea71ac051016d16962d284df0ad538ce0ef8129033517262b28c2c8b87172435785c29bc702746f181fc9c63077c0b14e2f83b20c440aa4e2d81fa012423980a09c57066c0cf81310ad538a608a82f69c4f0c9c1978e248bf317e43354e258a0e19aa711c5850d69388635f86b49c3f1e442024cb9811a0aec65c4e1d994a08d270dc3110236360438781549c330b241d78e109c2f135c27d4e1580a233c414f80b90b0e07041b982fc9c2708146a48ca50465384608a82fa9c1f0d241d14e0d89361e4a705c06f03ca03ca704c3b50d69381e01e84731c0b01ec701cd31013d38060f381629bff327400f8c52996b1c2465a4df3873e0e841b78df29bfb0b2c1794dfb85960bda6fcc2bd19d937de2f786209beb1b7c39782209be70c0c1b34df1875e0b2417d4def871e03ca6f6c2c903d236426f5c1e918ad37a62a183f389ae0fca6f3c5b3098537961e384049b4b07940378da49bc71bac3934de1897a36fa62bc2d718ad377e38186ec9bbb353c2614ddb8b66020467c81fc9bb31a043354dd788e6027a6eac11318a52d465a285e316a1374e36e8dd18e1236ba6e7c5b303f9122615186b48377043c0dd8489016d3736679875c9b931e4c37e86dd0f2237226e5c3b10d69372603e8dc780121012692c5af03fa349467b4dc58e761e442044dc38f2632d26e0c4eb028131ce63982269b7f0b5c31e4dbd99ee34ec0c24dbb8052089a6dcc349073135366a680809b6f01546294db58bc636ce1e3840c9b6307946554daf83a6047c67b4dad897603ca6d5c2d7073d36a63d184c299831c246604d93821e121c05c473f811a0a0c103873e9b13335467b43d587aa19aa6c1c1d70f2535ce03c8ca7198135a616b83a09aa301e46a6c6dd0e1233da36dc6db0d71352e0298c529a8b201c3eb85b49a671cdc62e815a9a1705a46604d058d120cca19cccd502b50cc619886670671338e671840c99fb047c0ad46f780e21bda670c0651ae51cfe158873e99bb02246a84c9b80d2326a668c06919a11af635386bc99b30b04682473181f21cc2663c08f1a99323e24f8d888d9301ac3644c81839a331a39ac0690e69099e04682669023040c261480d811e360a2ccc4a90b31202e15f8d68901301ac67e480589423372401c0891a650e76353839c8fff01cc6c94157839a055a3fec1cd1a89101e24c84068feb0ae467047ed8d56342a3f3c6a7191d1f863538c8080fb019403e407980ca01e203fc06500fd01ee032807a8103019404045598d5215622aac6a90aa908ce0348232814302240504269811a09a20c2c08b0309061e0458186881301ac204409d81120272228c08f08a110160358404881b01ac206440b80d6102a11bc069046d08ee034823a846b01a411a423980d208e20adc06702b50566033815882ab019c0aa444f811e113a04fc089013d028e04480a288eb130423a44f38cde13ca278c66f09e113be33784ee84db02341364453811e114a347c66d0d1d1ae635386b8869b1aac1a6455b8d52156a2abc6a90aad0d56355835486a71aac1a943518d560d421a7c6ab069d1a4e336869289db19bc27646bb8d4e1aea135c08d04d51f7e0378cd88fb71fd43ed475b8fea1d6a3ecc80510051e76402879c8e9320143a447b78fda1eda381c7ed0e051e4e3fe8d4a8d8f1ff4363477b8ffa1e4a3bcc77b0ef11da63bd87688e471dec39147d78fb21f5a3e2c7d90f891ec63ec87b08f431f643d047218fb21c823eec7e70fb91e7e3f3879e8cc7204433147738ee61f823e9c7730fa51eee3b987ba8f571dcc3d547858ee61e123e7c7df0f9d1ee63ef87b88e571f7c39540198ffe00623bfc7ff0efd1cbe3ff872e8d5b2034356480790161ab2401c8030d591fa640486ac8d97201c35646638fd2198a00cc6cb00311b1e36380189b4f0d2c0ea82bb070936060348d809983047c0338cc08307072c0c14d1d80e2347263bc09518ed31b602f8c6c88cf025c23340bd812202f205cc091017130d60388c34848301c4120424980e20922122c0710489090e0388242848f01c4123427f812a09fa61ec0951879058e0378162816f024405b40b5812202d205dc091017530b60498c2c833b024c0ce419b8126066a0d0c0930341309e0388c269b4b0b5c684473f8e7e09a26d1c51f0cd536860ba81fc9b3f13e41ed8038995701bc6554183811604740d381829ae716cc6b9474b8fce1d2a0dfc6c3186d06f60df86b3037931662a58c588ea30ad408283a705d91d063a887409a8f1b0c1b88c369933037431e47d18b521dc626f85708edb1f443b843c1857e01a40ea8d470782326239ac2bf03aa0d2c64c838907831cd43f6876c87730f0435883b88f331dcc3cc47158ffa1c526cec08901f60a2c023809c9b370aac08682fa9b33024c0f18d908df30b1c17b40d581aa1be43ef87cf0b25365e02a8c6e9b2b1be406a4cad80a201b46564d93822a12b40794d91822a363e25780f2810b00a401080849aa31b44050470d85960bea382c7df0e091bde03280d500ca1bdc3f6870d1aa205526b1c3a703f5)) (q (ReplayFast.packedGroup 6 0x3ff618887fc9ff71a142964ff98b261f4c3894ff786de1ad27fac79508a13fce7dd8e09876e38227f8c7d30b253fbe317837f1df93fb633486670a593fae080825105663fa63c98caf0dba001403c4fe78412326a665c2b91995384e1268e129fcb203c6894fe389ae3ac2568c16b039a0802542c27f0c45198e568846f150908360c9830306c5082e106820b0cc52afe3c68ce718ba33b40068cf695672afc5594fe18ace16a2398c08b0e613f7e15f8d6a9bbf06b46ef4fdd8e1205527edc6851f5d3f6633986b89faf117430e4fd586f632127e9c36f073d3f461e5844e9963074c6584ddf813e377c0a04e49802e001c7244fbd86de3ef27e7c0431aea01ea7e3c06f00da3f1a71cc6dd197a1012350c683067a1a825ecc3c71c712ab6039807100da2ab45decbbd04ae2f6255ec24b049a2af27e5c0eb01ce01cc0378fca9f9b01cc03784d70a513f2e29484df0b513f262a58ee901d6039c039806f0b521a0426f8528951f2b140b58a8e9f8f2d5c544806f00da3f160b28a8e96af05a40b78b569a6734cc11d4a93804e006c0a64a8d80de01b4549816515193f0e31786b89f830dfc3f08fbf87521de440d4abf84962afa75ec3751d793ef62bd819303813eee07480d905f53ee61b583be9eeb3dd44144fb78af61ad27dac07300de01b45c8816915853ece128824d17853ec664d801708193ebe03980710c093eb6629802104813eae371878d080a002403d4fa98c3617fa720c1cf1c813e9e65381588d931b2411a4fa5825e3e8e09281c09f4308147cfc2c104693e760a681470b0a13ea7cdc7810f2d3e662fb8f189f2f18e42ff4f95890a3e4e1e984669f230adc07d8cec8acb15942c14f8f99160902621c36f18853e362a981869aaf07741618d5699fb074c67e4f8b80ce076c37d4f8989c219aa7c3c0d901ae0f4c03080389f0b159c2954f83857208ea7c0c1b102a13dfe0ec815a9efb10047bdc05f0bb13de626685c69eef0dd40e18e3b0246160a760c36b1d813dd6424813b10f100be0388243005e03ca7b9c36b0d693dc626b8f6f8d1219aa631c6c318c53db62c085c69ed7070c0e0805901713da622e84909ecf09bc30f4f658c56026c3f4879f08f515562c685549ec70dd405982a89ec30fac1fd80389ebf017405e4f5d8d8231627adc4150c093d6633f86a18d821a8270ece1d00f93d5e30a85d29eab025c049857b0add3d4e1e58cb69e5f15247974f518c1217527a7c587091d3d3631e86249e9718b435d4f4996ba06a456f4f478a9a13ea426c3730122024c42647758afa1dd27a2c66d07020e7274fce9f0d593d0e3368d1910fb1844347484d8b02070a277c4d509dd20b6426882d027621f27a0c4d90ae13cfe3f486d50c951f963f287e89e7b0aa407180d705f5392e24f8e4a9e771aac3ec4f3988de13c2369c6d310291b6636c87fa9e6f025c04a86229e6b16342ab4f33812e024c3b84f31805a03840b146d78dae13ba797c6810d453cb616c864e9e571b543f44e999d3213b2794c6b307852cf60d48b3c9e4f0b3410b82429e4b350c791cca702a93c861638f189e3f017405c4f1d843619aa78dc08d05621bea78cc21104853c5e74d8375016d35f624f83cb081a35f42294f15822a1342789c4a307963c462f3840c9e1f179c2054f0d811e12843c94f0b84ba2fba784c2bf03ba33b2783c0591e013c160b681589e0716b42cb4f01821a0a5c05c4eff83c20d740cd4efd8cf21aea77dc2c505ed3be616282951def084c13f480f901e1fba774c06f1dd13bd6236846b15c53bce1738c469de31934777c6d50fed38de71b84049ddb2bac0b68ad29dd71afc3408549067e1a8a774c0730a493b9e24c8e479c8e102a772c03d08da027a771c05f02993b862fe82489a6334c404e4dc1809a370276fc095059e03ca76ecc4915cd3b6e27585388e0313ac380807a9db30d6c1cd4ed78236047c56a47018e02050276ac12f0b053b4e00c86de995f019c6574ed180c600e2767c207051234b2766c6870cd53b2e178837101560aa23a0c2b105da1d046964ec98562081c14182689d8f129c2ef840c99a7073466981589d8b07841ae82cf07313b0e1ae8c7685fb043405c42f585fa037417a4ec187160c0c1b04ebf870230ac6188c7e9d7b161c05981c69d733ae41e14ebb897a16ea75ccded0b953ade1178be09d6b11942b94eb38d821ad2758c57d09f50546091819a8297054400f814a9d5f0fd42e94ead8d7e3aae30c8c589d530fdc30c85d29d4f0b3c1d04ea589b213ea751c66f0fd13a8608784d09d3f1c8c0d74e9d8fd21b543284e9b821e02e274cc7b1100d3a5e2bb84d909f91dd626b87749d2b13642804e9386f60d42748c6270d95396e3138e5a9d0f15e4339845d0ad63a1c30e4e8f8d1214b2746c68906693a2e1fb8e8989ae13fa743c62d0b161ae2742c4d709f93a0e1fe85d89d03166c2b64e7f84ea31a273ec37706c539ee2bc845d0ad539e61fb85d29cef16342ac4e758cc20d4a739c6730d2139c61fa84929cdf0b3c1cf44778982189c23b4e6d832639ae26f856c9cd30db435a4e6785ce0a3a732c2750c3d398e3e2855a9cc31ef472b4e5f84ea0d8272dc08f0112396a72ecd190d21396e26084768f831f043f986909cb31b0c35a435586020e041aa4e5789aa156a72ac0690f1e339c64f8ced001e) (ReplayFast.packedGroup 6 0x187c25b912b225a199c04b908b1ec6116c8738def0b7544c68958375032615ec70b83651bd637846f7c6151f5d0e361c68deea25f1604631512d812e0dd463483610316064c1c680f30056119c62183b31ec544ae1ba80a705e20aa2894c5291c02148a698c28b1a61449e06e80db074144961bf83a8991319fc35f854f1911448e40986ba98fb133426380f287db0fb463e46618cc2155a73ec4d50fe21fbc3df8c2f1cfa155a407c673101d448620a8444a23f1d243bb511d89c242f2691cd2309853c6e1588f1aa23702bc80e51198c2e3162352c54b0d49445e11785eaa173131485c4dad80e636b27a0c58503263d0288ac1c1038601640a6511385aa3e3a888c5d300c6089a618c69118621aea887c4e1081e0f6a83cc66d20f13d7630c8f5ca21b0b943264eef85ca3bba885cca10f11442602e81c4a20f3d842e9510586360d82753c3671d4e0d8a881c2e70c994406308895a9eb71a147ad50ffa062358616a82408d8f1b1c6b050fd882a40c23eac7d50d213cd626a8f34a107161c0579082a1f719ec35d50f985ca0a323edc67b0fb543de3628c42a1eb19d450550f385c60ea2012c093004a43aa878d0e706c143be33986770cea28ba876c4c10c9534663368d18a1d70d8c1b2809521cd43a6049809506c9439e184830b0071285e4b782e9142d439617383a8a1c7050465181fca1c3184c3524fbf9f7e1aea86fcef11a254376317860b0c95434e35490d2a1b728a4520837f14a139763368e5ca1b30c0c1ca83609cfb32140bb8e7ca1af0dfc62350d586061a0c3354c878b0e321a869c4d51d3143462988a02a19f15a43354e998cde3a62866c685082a148a833c57b06de419a865c36b06060e2c1b150c998720a4223cc09b100e1e8423c50c780b602da862c2d90549430e181839706c14306634836103c20672058c0b1055142fe044808b161a2c0c851808b0112223479385e715f542f6342866a98f331e42ad4eb386e23aca85dc0350046053285cc4cb01e542de2708038a16b19ec1bf86ba8c0f1a1430350b3987e395a858c3d30ba51f0633985310f824272857c60b1f86421e8438814a15b0fd47ab47e78c5e182c3f350ab83be04a40ce50a98d4e4202851c6132145429e30985d29f8719e47e150a58d02152c29150a38cfe17fa850cc53088d427e1ec80350d0214b47c4830302c5427626a8554a12713542aa86732125426e01c830b2133138c335509782be42562718132a12731e434750918a6213ca847c2f10559203e4078690a11b0fd42ec508b87fe422611285d8a10f1fcc68950858cda19bc4fb4efd8c5e3bf2841c3ff092542063ec87f11a25334e0338cd2991b178c646507f8ce63d0a83ec123029d41ee33c822f0fb541e635386731cb9346668c8692a0ef14c429988f09eef16047bb4ebf8cf63afa6f1c0f91bc534960e88d249973075465c4ddb8206376a70ac10d1c2933860818ce0a04712948114bc5820a2f127d5c1031f553e460448f909e1301a47844da181fe3682781c49b1e053b9e0818ee69c8b076c7224e1b83b2386a647c103191d315e0488c56a00b01a48024f8d83ae3e327b4c5791ed13c3e2538f0e9baf03f46eb4e43808a390a703c0fd1c0d099e15d8266a0eb128c2295073893e20322ccc1dd0b31202615e8808900b01ac4024803807a200a1cec66d07393d1e2be8f46a0d315ec834503b892e40ea7f0c1e31fc141c60f19014a007011480146f982221be2770c2d51dc141be1bf87e0a0db07a46b44f17821e3c5a736c57b1cd938c60948e309bff04446ff456583c61592797c6bf1e5d17260f185c8837701640dd4c3d859a30f2835c5e70d9141a60c9856ea0cf064c70bc56d0cd20d9a5e3c5431c2d2aee25e82d101e52a8e55d8aa304a22f1a55dc24b049a2aea832c4c10b69418e305868ea0c31fcc347505f8422090282ec3030665416e16382469af335e400180111c6d41661088244a0af1e4c0088404a0ab119c3114e499c9208da829c1691fbd3bbe3288eef0d25414608086c8a09f1b7403d504d994e01ea825c3c7081102ee08780baa0930a0c3a846c99c921b22823c4bd03d216a27c1c2091f05411608a85c2a0871a1c2ff504182220bea698c03d1a611596098856498af01b40858c56a07f081415f82329c6b042c71a503d89b215b20a8c1e302a132363398c8d0d7140ee1e4846b089d40e61d183a106d60d9a698c0f71a6201e25dec1310ad2160a2dfcbbd04a216fa7f0c4b51fc140de0948c9ca06b116c30e503382420c640b150318d0a17fa817c1e5074140b613a82a48fb718bc35d88150eb61f6c189865f0bd540ae16382429a7734ec0c3502980ba02d2813c473009203f424c83c71bca1e24673877f0f4e0f7c29984c2a04b022c08f81d3196d408e045806b03ae1b3e3678de4a0430f1c24c8e2d0dda407e6738404907f20fc2988fc910893e7e2f38f9ea03b161c0e34bc5835a2f1280dc4d509d9406635c8c310d21405e09a8774a02b159c0ce500f839a403a78dcd2d0e8e3c6a809c30f1d8940460d681a7160d403e0828caea01b0734805c11b19ed40260ed8cf6978b0a2c04e429d853a36ea2dfc24d178916f62de85be9b77006c6dd5003835a400a803c2990169401604682090031400e07c809ea00311bc04f4ddf808a03e46ef45bf8b7e1ad27ffc30f02b1))) (q (q (ReplayFast.packedGroup 6 0x455e1f885d289c315ec27051558e2e1b7a8a9c3731c7513c626a84f0a2a3162c2e248f586f623d28a7c1e9073d138627085710b4a078c079514d8d0e18128a5ce6f03c2070a8a4c2230ba9451e0e381c302463b8a8a2c039031e43aa8a1c6891f113f162cd8e6a96af2d5c7e28a88a283166c2e2513f8d56275251cc6a90d5628e284cc685213144f6049809506cd44ee35881c6a2730dec8794fb3812e3eca89bc5a91fc244ce0f48362a2630dec1a7512d868e0cca895c379138d44466f790f494a3064452850f589be3dba86dc7d10add0bce07882f2a14f0b14165861ea143420c69a4e698baa39a4849c0630ba50bce06f82f29baf01246eb507b842a444280cd0cb06893fae0f085829ca300cc7284fb387a600e27d7c467096a1492548ca91151605a45ac4fa599ee3e8e0068792952305940b78a9087b30f642334f779f963ba27b1c2d304853d1e0c6856c92cf1a1c6f7866a92cb25cc4b28966956f2adc54f8fb317753d0e19b812d0cd53b360f485249d03037406d839e9ce31a2484c4e698c4634d42ea4def860a37ba6c9c05d1b25389618c866a9c2f144c7124c1589be138255bcc15156d1226244861e9bdf0c1c01c497386fe0e044b94ddb85aa090a618c673186135e6339901899cb01a47f54c3f82ea376a60ac25704962aaa604cac7180e09445f74c019ec22fee34484e3060e19aa27ec58509ba00e40a184fc97eb0dec1a6490186f2240255bcbd71f662ada526c06b1af128c6030814c942728c41c08a12948f1d6c40a4a458b023882514c125024e19aa50bc5871ce119365228bd704aa2ada325c587092113862bd856a87b713841ed44898912175411185d300c6188c1e9864b096e025c1ba864d0af628a435a86c5142e18f4074803903221a047d1866a942f15ec33f8faf0cd63e9401c498985d23f02326c3d3096e025c1ba84671f2a161c7b182cb05f6036401c8ebd0246070a244ca170ba23d5c31184b70c7a192c31184b70c5a0dd406e82cb05ae12242bd86b50c321b12244cf6309a2188c7b1837505521824226826b0c321222291c37b1df9122636284890b0a193429189d3149e27844f68a0506f61304604464d9742262432687f105d21efc4ae895b12c642744ac498993ba278c4ed909313b1192e31184b7012e09ac50b8223044a291c3258a4d0ba60f4c23389890d0e18ec7d78bf49313174c1e984b708ce28a42c08988949b188c25b8a170ba229347ab863c97eb16041ba803917ea064405381c297eb1604079818d0b3e00e4528c4e70ad919363fb87fb0daa1de43268627075227bc1bd89c8949b188c25b8375142e17441358a47044a088c07480ed17ea2932291ca510d52148a526c467006a0f642c18f4714992fd62c0809708ca00e40c884e71d012e863478d1321e929362c09114948f02cc7b1845d05960bec06d8f76942f0dd415582a5014e1c32325c26b06ea16047108623096e088c112864b0ba60f4c2338a17145312dc04b866509ce00e40748faf0c79285e50b868514512916129825d155528a62c08a288c9712dc04b864b08ca2914273803901d244b2522c4650b02285c2f68a298cd63e941864a178b0212dc4c4c0970c7a03a401c81911d01192e2e8860906820e6c25b862d0a56119c01a83d9061a19ac33885ed20b218f42dd854701ba03b42c1864b17ea2f5c5ff8ba1069627444a98697845e26da325d0a1097e293c34787f70fde1b54617864b0c4e27bc4dd90b513ad156631389e68a77189c7a1426b86ea09d430f8def04d6064c2bd8e1706ca0b5c0f48df284d709d430f8623096e44dc23383d30ba600ac04b826b0c2a0dd431e8dbf01ba44ac1b2426b84d637bc13a861f0c4612dc89b846707b20f4c2e98ecd0a560dd435a8c150d8a199c85386970c7a03b4672426b84ea187c31184b7226e119c1ec83d30ba63b3430485d9006a39a46f7844d0c5a0dd42c08e2104d60a7c16582fb1c76070c0bb913113fe1aa427d90450b16148c2ac87c510321ae433d89c484d737bc89b8e6904ea188c30f84b708ce0f4c1ec85d31d9a0dd42c08e21182a199c015852b012e113414082a9014e151c1354523949a291c52289930cde189c17487e484d70d042c085ab0c1218b427d913306ca05dc0c580f3055e18ec4c48a290a460d940d8834917f630045fa8b6f04d613ac0b887430f6e14ea291ca170cf6148c2c586b91a221562527c9e105d22582514c6a9149a291c3378e570c4e30fa4c4d0db149e2624514907b14a144de6f782750c46025c30f83750166161c8458f6308b60aac165822305f6036401c818f038544c62a08ee2a10f421c7ec4e6984ea187c31184b708ce0f641e985d31d9a0dd473480350a56151c8984c1586ea31a41b0818b1ad12fee1a48c0517f6305413591359a021c92899c6151b7d44c630a8dbf06c2199c8944c15834a30541d38105039e07fa766c27506ea0c0c7668dbf06c139a613a86230c3e12dc23383d30ba60f64015852b1cd20374896c6150c7939a63458def04ea187c31184b7012e1b14734912b18d2199c34583750d8a39a4895836505ae37ac817852ca2570dd40c581b701e60b2c1544def84ea187c31184b7012e44ac8968667226237bc13a86230c3e12dc89583751d82025c233802b071a0d940c580f305de0aa40db8eb3068a0ee26f7c2750c46) (ReplayFast.packedGroup 6 0x157631582908907120c2ae91bea3c30dec8f051cb883a174a808d011239547e63398800a27b0fdc5e350db81ca038404b809321b53d4e04880950d620aaa779c36b227932de63d855a977318a4779447b813611ea53ec25504ba096c5dc4a7b893e3d4a0bdcce722fd05e60bc817b196d29e653d91f914f20a0c53e51f9850a0a2454e4f4d81ca038c04b80951e9946b626b85410a51361e0d481fc956b339c2064a9b8f22301a402c8051b0e3e3253dca7b15360a2c55a4e4f806a139472791ad0ad5167622a859d0ad5066601a8275061639943118c69096e0664233508988024222816c27506da40b48fbc2ab021a02da3f2c66d0c161f928fac2d70c3d47ce25b8dbe9cf7162c73d4237840a093411b51f18a3a111a8d9d1b300f547be65e87b29b17362c8bf51ed84ea3b028f5cd8b00fd47a62d584d0a3cf32f43be51e5890e3932525c1031a85242652585371211478e08681c69f6b01347da51178cf61a9c1c088008cfb19f488b45c986be172433550c586f230a41d48263218947863558c4684e309c463451df80b202f28eec6a90d9544ce7388038a0d311748344e6d870219dc3078ab30db2344a5efc4bd096a18725e5c1e322652f0626f83d8956708bc7364aa797822acc5534bc1978209441268bca97832f0412b8bdea3b716c40ff51d980ca04041588d94a3af141c7c74753a36e095c3a94fd98b1a3f62871c11b039a438a8c8c5750b0206728acc6b305513e6e2c291909d0b0f242288f9b07c131ae028915889f7135c74284fb00c231aa8eac7750afa150403084faa3a70e04180834ca19f433c1b351d18cee21f257fc123024e15b2521c5850a0128ce0d68afe942b290c5198381142941ae253906a9aeb010c1e4846f1aea473e07b807c980f073c08386fc8ebf30a41bc875e97872f0c5e88c0704962fba5e1cbc304b2093c5eb4bc39786094c5dd51cd8cde1f628e5caeb03522d82671cae315b22b942538205078e338a57fc1a715fd46de02091b6a39309740404b93808201ea3aac72b0ea92a3e547817502d22e4a8b4c25122d1471e12382430646322a8e2c03d0139470e1b981c29e3b3c7413f51c1896a159c7c951bf896a3e4a8dec2170be2090a8ddc28505620bb23a9c75305d946e615a8cb29707073c5c151b784ae01e28dac72b040146ce37187b90a7146c601e807aa35f0c041a751ad83c6066a8d5c08d01162bf23a0c20705061d0239fcadd15ae1cfc56d4d85839a36128d4c1cd234e36166c28154a34f059456f51a5840a08d28d1c7850de146861ba8a44a33f1afc2e54dcf820e373a8cec217059a090268bc1211a2e058a8cdd05f00aa03746295199822234828cbc0530299465672a840d0022005c64d51658596357c2dd45b5895212742da49b585aa091a4d9c6bf22c91a9634086a49363106430248e1896a119a46fc6690cce149a46ec9b111be14c446e4533936626d429988e0936314dc29a89b08f97164c0c287170f95464e317860b1e89464626e84faa31f1f7440b518d88ca15aa8c5c4e30a5142a633690a8a313018c7d94ea189023a82828c2b320a11b4e33d86d30fc1461e0d8819c9ab301946ac5155807e04740d380ff030a455403d518583b6402a8c1c4a51bc9460624c8de49b1f044c03681e91b1d45fe24f917d87961012702c46f1c0945ee2d781d11b4145e609490708e0300fc380503d83b6056a7dac3c71d6f13ac1ef4c8d821e12ac24080b70046119a5adc57720792a36080807c91631b8c03d48af8f020f82456c06f151a05bc0b48b5a90d70afc1c248378d02221c41b886b0a6e20a2435c86b110e22b40fc8844906f20dc7e48890915b1a04457483790d6009c00d868b115a162c45888370d123ba42a18343029a3f1a458c88703f220a2456c689110e22c44358eb70d1601c4013801b06863ed47e3814d0d0a07e44568543191a2faa75bc8b110d620dc407837f0d1220ba458c88710d622c273ec36f06c522c645881f9108d39b61808312991b179c6464a9399f201ea45cc0e7004e3dcc35a8373033521ae435888b81d6039c2a18ee90b520fdc752486b90d61a14443888b1172210c774858b1072211c298862f1af122e6443888b10d601bc0368027003614dc0a68a90911721ac340888700de01b445c8a93108a14cc548486b8d022244285852f0d0a1a2434086710cce221c07480e700e221ac43c889911161a448bb83731cda0e8c437838110a20d1475b4e6d9cda21fc2c68e7ca2ef20a444381f310913f362a18fcc95872aac2f38ac29da73b4c03e46d78dae1a328bac30106f20c4a8b9c07300e2453272fc36d1cbd45c61fb85d8a2df1844172862921bd45b61fb8f56a2d717f46ed4bc5808a2f127d5c4991f5540360b2900ca2cb1a048b2464b8166192a7b6c6c31ed9315e0f48c56a05b0db48164e4381f2390a7e2c5751f8929462bd8a5094731a9c51c4ea58aee3a926c4c1671b1132a61618ca89a1f19b46874ccf80ce333a71ec1cf1c792afe0338abe99c7179c6718f9ea2d31cdc3718079000e08d271bc1691f5631740ab8015000a38da8b3c2f105de03ca8b2c5490d3d15362a685c4a2c70ba462351618b1a1f82847c0a7211d457e85382f6a2bb024c04b85709ce337bc738515b8cd23a32332c6650cce04ca012c36f0126025407080e31be600928acc10b0171)) (q (ReplayFast.packedGroup 6 0x1c2466dcd0b15a91cfe0f58af114ee03fc57081c901de03b456e83a704ba32a41878cdb0eda1d5c720875106920a0461e863d15b617f41a58ae50e7e2b5473881e315d932a653b825d15c20e9c15a80ff20be2b5c020875305062b6c61a8c2715ca177430d8e4b15cd07ae9378a7701fe07ac56a81e315da12a494581c901da039c07080651952096c56b8adf0422417c1878323062e19ac0988ed115c6350c7928fa30db932a657684a919520c3c6488ad719024a368ce808d15b532a65708aed01fe072466d876d19514a2607685fd1e3139c607f81c901b603b42528a4d056a0aec56e8adb0def0a5417b41eba516072453b808b03d62b942ef84a70d9a1bdc12d821115ad07ae0a9817703d6240408f928b01da29dc37b84a315ce4a241eb81c901da039c79b8a7720be0c3c7928ae300c639c47d946f7823e022c0e480ed0ded4a2e0768a7701860af416182b715b62b8456e821703ca07845698ad502d24a14944cad70082096c6b99287861e0902942cc91072e3be2941c0731e6e03cc164926ea503177c8f5840aa4bb040c6ac4a9d83d22a745764221857a2bc41588add0442497291cd2390bba26d291cc0c325022b74648923915ad4a06158927aa4ff0ad41618add15e204542588d769c9309542f18e48a4fb17746ad527ba33a2b6a915c4b515d93b1e08882c70486314c3438ad3065600ec02b8adf06362b8493d8ae315de2ba40838067022248ac2168ae509320f1c763878919ce1dfc92583e115b63ea45bf522b95d22bbc22285fd245549ee02b8ae30bba0c3c21f8aeb02d610a45728bd118be412a93cc2c71e42091c9248ad6a4ef48b412d8ad715be0c84648527589321e9c6738de4a4e7186c56d52718c822ba2937c64315b949b639d8791209549ae2148ae8a4d310a4933c64915d149960ec8067062234cc6768ccd19f6004c11d4d33801a003c6995261855e0b1c1648ad915c20824188823b0e1e33f2906c2630c76187a8d2c24d23493b9e92c8200865707340e78ad306562b82110c5f115de037c06d80dd01ae088453b811324aa1cbe9178ae88443081c2f88aef01ea010412d807d0dba1b7c773872f15ba0a0c1104ee7822a2ba47738499093a2b942fe8af09dcf045457480410bba48347738ae4a41b03d4032808d0bfa2bc415e8c810f262b4c0e8920ca4bf04545748499093648345724ca5994a01f292ec11114ee045457480f501ba497456c926124be090a931cca71a81498607a811114ee0454574925d15b203749318ae524c2090a931c11114ee045457480f51c6d498607a811114ee0454574925d15b208640b481cd00ca14145758b930b661b7437186e10e121cac925815915a22b8418783a5224d497e24c849b15ca2404576525d811a05a40e682b9049a384c6408fdf061e126c24e8adf15c22bb4578925b875e41b292cc16902c62b4a92bc50915d53e963d387a319aa3e9292ac06d022203ca929c34924a306940cd524f839e0ad43c9524d95aa0d240cd524b811a0aec6764d7f85660ae456e8d7f15b54926126924795be0c8456c4ed187aa3b42922cadf06422b4a763c40d1d8e17742f18af115b202146ed52438c922bba920c43b1dea041c24b844315d6379c0bd87a6a37b0abc15882b3056e2b6c56c91bd15e148fe3228adca47b0a0c56d523b808248b291cc25b0082392a8ccc2170422466491bc371055548d61d78adea333085c1089199054d48ce24e8af0a463084421784230bad363e2528d8f15d948be3248adca45b040c03e522b8c822bc2914c32115bd489e253840aa44b0c6c56f522387960f24572842315c53f9e0468fe6a4430c3c762cadb1d8a2b5290fc50d15a548760948efea43711043218aeea433094c1288aef14ee191490bc44115d148562f384a719ce33ec909c40d002e3e7a908c109058209448354d8f893e12645738ae9012e363a553c5e11c3a2a9a907cad3241b1474576520ba06e2b7a904c117039e37ac5704e1d8006003c70e4d6b95a63bb46b55207839207340e58ad315aa04a42b391790b0648161b7901ca407095c56b5201874e2b827a4cce7081537fe3228af099eb072c7188ad495ef2bdc5778b89849e365c56b4af7885e2b9421d8ae3011a0b0403485e7094e0f1c56f8dff15c211042068a9b15d128ce79b86410c862ba456e82c90ffd28be2f383c7094e103250ac29f1b2517b62f6866a919f0dd405381c69197232c4668531119d28465198f48920b285451d8379145d143e50a837f06f62842282c50f0a0a19aa480c5150a36322a47cc8d51202241246ac8d511f12bce07f8cf491ef0db447b48dd91ba0a241418af691bb2bcc1428b888a67237429951ff8a4219aa8fecdef1d1947ee34485269e8f15ec7a34ff58b0e122a5bfcff516fe11bc5744ff588e611ac5734c69869609b2604c3c71d8d2f460e68158958f01640a74aa99fea1e92553c2c104aa1bca54fcf271e420aaa54ec4a9190125ee6578abf123300542024915922a2f445f7824d158d245648a8255049e2a7a48acbbb04b62aaa47bcc6903c20d8247ac64d1811235647a88f6918b231446a81f903e6245246ac97b03e22462462c8d911aa07dc4624a998b52436c0794a7d825e066a51fcaa7155229f454c8aa7155229f454e4a37944628dc1bc8a3e95532a9c12c825b049e2aa254cc2531531) (ReplayFast.packedGroup 6 0x8246344161839207940f0916b15a505760f281e119b62b4a042c08502ba29dc91485f482bb0214076815d19024a3c5788adf0642091c2fd91d682bb057404280ff03be2b540f28ae1076a036c07680790dba1b94680875702c209048ce820304222b6c56b904904ce355456e4161a45202120aec08501da039c070804100862b5c571821104860904343832902ba3b42042c3b515a60584578808514ee07ac6408a9c810b2b4c04292a119a502162fa8fad15ca02146a88f249f5b2bbc2fa816115e248c47d64f2599a617d4187816115e22b4c0428ec715ba0414792922515c1021606d808499a717d41878cd315a539c62fb824283d705845788ad3076a072453b8c8101fe07ac5758f050df33174371808082c32b4c07686f9048609040b085f11aa205a453b4d5195de2b4c7638add02d62bac21f92668df3036c0108c5314ee2b4c0b481eb1aa22baa0f5ca77076a03fc0b48e7115e20584108821715ae2b6c02080790dba1b9438487570df22b840f5904925351be60e486f8a2d73b5c67b4e7194ee05a407f83b503924a2c54e916b000600140208ccf15ae0adc15e8e7115ba4a1456d516b82d20ed454e80ff039245ac03c800d1e4545ae6408065076a072407f8a9d1ae6331456a82c303c22b827d6cec724dd17d606d80ed1f590ed606d80ed22d617d47d683b5248945ae1da8ad301b603b48b58a7718a600849148240a2d70ed456980ed19022bc456f929d0642417a1dac3b522d629dc0b485f4876b036c0768241004208441da8c5314ee320494e8af0876b03b412385f5076a10bc2fe842915de49c457843b581da09042fa919d15b602341088ad7048e17740e48ae5249217c4577825915be2b741da8ae9020e1264205897b0f1a0aec62e8ae10df333dc0f08ed6876b03b4120919d0422384437c83b50555492657280ed0bea467456d808d048e072457884a7057a4a228b5d16b0bba49242f885f715e22b9494b92a182d64a7e2218aeaa52f10ec571830f242e129c1e381071e4a1034570878d03c207a462e8ed7207a2bb2924c23f02a62bbc7638add0ba610d4933516b81b603b404282429f47129c5784cd3887610bc2208ae315ca2ba45e88c5f230117d60768a770bea3c641238ad724922b4c56f831b19a517d67d18aef14ee01940e480db01da17742f885f70bea2bc457284a722d62b4c0f281df15c22b54161808b01fe2f6437a8ae319de4a5c120919d04062b6c133828105ca4a6617b8adca52f039c070823f24920ca40ae8ed115ad45ae7d18aef0be22bc42fb8ae5094e45ac53b80db01da09041088ad704ae2b7417d8a7715be095c56e83af19a545ae57285dd03920c3c94b4fa394ee03b412d8ad715be417c190831b2541058607682430be22bbc8b58ae504820c3c2ee81c901b605847d1929915da1294914929715a54a660f381e925413e8e629843900aa175a0b0d16b15ca03b412185f115de090418785dd01b63b340b08aed03ce2b4c0f58bd118a61c4c02b879120962b8a0b0d16b15ca03b412084a5253205845694ecd83ca3b326a8ca770392084456b8041253a3e8c57081e503c22b4c76b80ff1aa13e8e10b8adb05760ddc53b8211253a023456b804100ca072407f8079198a1b8c372872b0eae412456e929f1f462bb457781e7254307ac569529f839216bc2528ae5040217f41d29164a53b2b5c12d825725372bbc7d18adca53307240768243048245ac2ee830f15ca4a5e0ac87130f22102a948caeb01b603b49478a7718a605ac0108ad315be4a4456c832104814a46575928f14ee05ac56981df15aa036c629805500ae0afc94885d6a52b460c2cb92938f9e1e32948c17514ee10ec571842f08822b94574810720453206640928f82ea2baa640cc8115de03b40b48ad315be4a3c56c8321048e09042fa850719154a3e947816915a6144457280ff039201940f28ae10586077c56a808b19da339c7874c8182ea2b7c6408aeaa51f12a49458aed03ce3bb2640d28b0c1218b40768c8115b205a45698321048e1444818528b894e12a4572850915d9320612a82c1039203fc5534a9d861e036c0768241233a084456d8ad7011a0af46408a9d010a29da640c30f233a2b6c15e808d01da09041088ad7048e18b40e48c8124622b94253928992f6041c57484412061320653b81eb19022bbc25385f715c9334e0f58aef14ee03fc57081c901da0194669830f20be46741238ad715b617dc2f88ae515e2129c92586e11725334e0f58aef14ee03fc57080ed1ce22b5c12b8add1f462bc41618f2515ca17dc1218f2715b624040468aed0952334a7d1c0db01da17c46fd82fb1e4e48da792c1c90586129c55f8cd3011a3b760088adb081a17747934e7183d62bbc53b80ff01da3e6478c8ae50bba17c457884a717b21cfe2e88ae283d729dc07f8ae1039203b407380e103d62bc439f8fa304b62b5c56f821120be3c849448323062e0c3c2ee8ae50cd639c457681e315aa3b5c6858f250e26317457187910dc63b4403d84e70012101c2068ae9093e3b727d1c73f03d62bc453b80ff15c2072407680651f460c3c6488ad7008226d4120919d00f217f41018adb0dba1b8457282bb249634042528aed03c631a456a4fa394ee03fc0e48fa315ae010493180789f4707ac5788a7701fe2b849448ae51ce2020457686dd03c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c5bf84970985377625d808505963cdc92a4db58aa2164a6a8c2d71a13044469c4ceb8596342266cc25308822bba669c0ff02ea01ea3c5c1d1020e129c03582bd011a36543c986fd18ba1b743c88cd30f16179c56c8f2120b62b5c187804100fa49e4569891920791e2e04682bd094e01ac083878a99a701ac08386fd0f2249f2640c10700d610ec57181d119d52f4615e8268953b177454e8ad9058e0bec17b8abf86e22a7a54ec5dd0bce3aec57846f38c862bc20f5cabf0809072604282af056e495456e4161993e3e0a0aecd4315c502160f58ae902ba126c576816115ca495c0428ad903d62ba40ae849b15da07a457081e715a60c440f18ed7020e16cc0b58c811b0905760f58ae9020e021456c81c914ae05743798a77153a2f4457081e503c207a45698ed715da16c46698cd915d632bc67b82c10e261eac3dd87d3098614fc29c8f030c4e4734339912299b31bcc53b8161085a2b92669c16115ca31a60b5842d15d52f460f58ae9020e057454e816115ca021456c806903920afc6ca872b17a22b4c0f38aed0b623204100851118d1320606d80ed074a0e9c17d8adc98d3079c9488aec97a3021456c81eb15d2041c5c4c2bf24c92a760f58ae9020e021456c808b01962b540ef81e115a6499457046f383d62ba4083808515b21bcc0458003001a2b540ef81e115a62b840b4904d1c5d1bce0f58ae9020e05740428ad903922a74577825522d61bca54ec1eb15d2041c0b08ae5010a2b6454e8af108422b8c5c482bf05722b8456d81e920a6186c5768d4316fe16c46ee4b8982c22b942108ae303d62ba4083808515b201a40e48ced0dc2350c215928e953b07ac574810702ba021456c8069039232041608ced0de61b841268d430e7e2b5a0aec16115ca07ac574808515b2057453b842f084610b45778ae315d617842d98af10fca058457281eb15d2021456c806903922a745c48d950f261f3c3d184c308d214ac2a885a70b262bb25c4c0851e4a2b6254ec1eb15d22b9c5bf83c90df32aa4261415d953a021456c82bf046208b457090530df2057254ec16115ca021456c8a9d251e2e24571842115de09546a8800319a52e26947808515b201a40e480431a86334c36e822f0e121e4c045800d15aa05540ef8ad2953b0584572808515b20724215841f15de2b8c12a8d5500862bc46ac87e5811a023c2fa8ada876b010c571416183d62ba424c816115a6077c56a808b0392021456c8069020e079457082bf19da339c07780ed08163c3c2ee863d15e10e1e221843915de36d4571416183d62ba40838499010a2b6403481c9076a2b840f08ad501160e1c0b08f4919d905861c381eb15d20ed457081e915da16c424c81071c6e29dc0b08aeb010a2b6416082b915e22b6c21c840b15c6339c3d384c30c362dfa1c3c1eb15d212640838e3714ee05845758085070e2b621dac1eb15d212640838e3714ee0584575808515b20afc93283878bc6110c577416183d62ba424c808515b201a40e48a57020e16cc0b581610e2633543c887ab0f7610142058f0f098614fc008862719da0acc3f241eb810a2b640f58a77070e2bbc6348add171248c45758cd90e260ed4569816182d6021456c8bd102c22a721dacc6915ba07ac53b904b070e2bbc0428ad903ca365c5708ad7057e08141da8234a46307ac21f8a76a0971cec66cc791070e2bbc0f58a77010a2b64214843515ca2b8c2f1904a98d30e1c57781eb14ee021456c81c904a60acc0828429086a2b9457185e3078e46546e28c68876b178c2148ae4870f07ac2208a7683d70ed457781eb15c207a4576905303ca2b4c0f08ed701fe10cc5718043209a40220f5c3b515de021456c81c901da0afc1c38ad303be079c56a8aed011603fc66c81eb15ba4924944872524614a260428ad900d207243c99285894a499e2138ae4a4930e9470841eb99b20e1c56980ff03ce2bb41da8aef010a2b640e48251074e07ac918c2010b5e336e21e8aea83d70e1c56980ff03be2b5404581e715da021456c82bf00d20724393872519de1e4c66d84a515e207ac5724cd9876a3364577503f8c523cfa1c3c3b515de0e1c66cc43d251d0e1e0428ad9062207240ac808515b20c4415f81c901de03b43888c5d0eda327c81f824d04a22b5c56e8e291c220a541d28adb070e03fc04682091f0633642ee91d78b762bc281fc08515b20c440e480ed1fbe40fc6c0810115ae2b6c56e8fad852a38a21dac0ff076a021456c825503923eb457285e3232a45ae15f8ae120a61be40b0505383ca41260b48ad29aa3021456c82551aa241245764fad9f5a2b9c047808515b209546a88aed076a1094947904981021b7437087091e1205845704fad810a2b6412a83b50392109420e8ae3008635545788cd31e4b0ae49394cd3a51e021456c8069039233140458ad503be07846694d5584aa0b0455343b5810a2b6412a8cdb15e203146a88aed094a2b941da86dd010210949474d51810a2b640e481e703d22b4c8298ae099b70314069808515b20724254928b15da079c0f48cd39ad62b82634c0d3010a2b642f184a504722bb40f381e915a62a761888ae08beb186c57343b58e123404062808515b207241da8ae103d62bb40f3905315a50ed60f281e115a63b5c0ab41eb818a034c0428ad90392128457384251ad6077c56a861b15b6) (ReplayFast.packedGroup 6 0x4ac1b48399011604cc7a186f514762b942f38f9f15ee29dc03b88fe94770cbc2b98add058e2b64034839902522b5404581331e063d0c37a810715d20b2457082c515b60d2c095836918e2109c5768aef0d6e178451d4f0382522b54197857315ba0b2457082c515b60d2c163898795b2082409990368ae715cc56c8adf025604b40198321217a09122b9d219020a15cc57684a9130e0e64034812915aa022c0998ced19ce1bec64f8f0315ca179c9094f03873204a456a808b026635646aa80431cab2bbc2108ae28ae73d0c0828572930f29dc2fcc6430c8a485c5774573873201a40948ad5011604cc676851d242a2b921ccc12903962b52197c32f15ca04b409591fe865f0cbc5788987005a009c042857301e603d41cc8ad902522b5404581330bce129c0e58e551f610cbe2b9863d010a04a4095812d1e062b841978ae70bba17e47f88ae4865f186c197866a9fe3261c0168027010a15cc07980f507322b640948ad50266127c0e59194930f00b401380850ae603cc7818ae107322b644c38af124322b7456f831d075e449a4c3c02d07322b642b9902f15de04b409585ed0c791e6618e8ade865f0cbc81c45738f323c0c570839915b204a409681071f1a2ba457884af095615cc7f88987217303fc53b498795aa041c57484ab15ce12bc5768553095a2bc44c384410c05261e56c810715d212b457285e7130d3fc690c8add101b386456f47999e062b843cc8adf063a33d23ccc49501be3c0c570839915b201a40948ad5011604cc37d8ced0dfa327c6738799101a2bc47f884b315ca179c85c80171f3e486456e923505f542e624a840c9fe304a456a808b026612541cc8ad900d21bf43cc861d101b125425d84bd096e2b94576880d15cd3c0e1cc8ad900d204a456a808b026607547818f8d1fe2125425d84bd096e1bf45728aed15ce1e64406c55310193fc6096812b217a3fc281bccef04d940be042825304aa2b7492a8a769fe318f47814f8d804e00b404280f5020e03cc2588ae89e0704a456a839915b2009c016808515e23c0c07a810701e62ba425684af09562b945768ae70aa63c4c94985989e072bc40948ad503aa0e6456c8069011604cc7a18d9519da1f3c6738f031e1e2b92781c12915aa0754013802d010a14742888aed15d61adc2cc8f030aa2154c5748ae7217214aa7a1c12b025212a42538aed18e22b921ccd22907313b86574811502262b7453b816923911c7e0198bfb1dc104ce5fd8133055e0e66019824085e33914569413395b20ae456d82bf15c20bc41ae8035005a009c00f90e700660e6457684e32136147c099439995b20ae456d82c115e2186c57382bf15c20bc41ae8ad50692009c6bf8ae901a6033c08c85b10aa63e347f8871e85e32b641598add010a00b41578f43057e2b8401380f305722b6c0198c7705e22fec1cc4f43804e2b646bf8ae905662b7415f8ae105822bc406182af0232021425e8aed205e0e8c1cf830f060e0e941d785b11e860cbc8d48ad2a05f0b0457884b715ce12ec57283cb097a2bb415c8adb057e2b84069811906920d7456a85531f1a1c7c3cc84529aff0b045788085096235fa707c2af010a40dc18e8c9d15aa04642888ae5205e2b9c8bf87890e2e383c7c6502f863a0abc9188add075e40ba918c2b7056248c28ebc1dd19ea0c745704dbf94ee16b424d81071b7e2b748eb8aef08422b8c6a1920b0dba1b9c3e487ab0b2620442a884690a55475e259864123ad36fe6df8ae3249310849214dbf94ee019424d81071a8636fc3708ae1241619149259231a4e62bc2905c1db03ae07745698ad524162b826dfc4b30c8a36fc578520980ca16b424d81070f261e8c4088ebb08d214ac2a880d496ff085c30f4aa9893a12fc5738b7f1d760f245545201893a129c2518ae915ca2b9c04b87fe9d8f07643708067020e492c56d86dd197a054c00680150f260afc15a8ad915ba3b1c53b8f270bba17f42038ae49d8f085c793919d0be23b1a8b5c1d902d2414c9319123820e01ea829c1d900ce041c0018009000a01040aa8ad70e26335479087910bba101c57285fd15e2408e24e82c319d940160348adb011a1b743c98fad839e2b82788c6dd197a1b7c70c8427086610f45708ae515c62bac15f83c71f5a2b6c10490050232408c1658af1094e3c42811cfad15b6386457086e30e561b7468080851c2238a41d282811a5a099c0ba81cf06922b5492881fa9f5b0b147d64a8d84a22a32640c5b103a22b9424c8c810c5e4a52640c5b103a2162c57283c70932041c042840d0f1a1f3c3208aef08864a542c986330d6e1544640902315c2023456a8adb0a4a0d740d14ab595c62b941e3849900d6025c0838085096a448c578905300da044492a8d771af60b2456c8adb15c2179c0e78ab52495414e04b912315e22b9457184bf14ee111c82985dd0bce2b64793861ea0a712640839052a24712d45728ae3097e02141659255088e021425a82cb24aa29dc24c810722461774829d05317b1448e24c806b020e186c6f08adb15c202340e782bb19da1b846a1905382d2487a826c7d30f222b8c792918115c93c962d981071e4a2bb424d81d12097130c2348db50a553c969218dff0b66041c25f807305b210bc2108a77022e2b8c0ba8d430dc61b9c39587ab1d76025c9048deb2402080275dc107097e)) (q (ReplayFast.packedGroup 6 0x1c572806702660464082818714ee0ce457887e5195e1bf40b58791070f0e1c5754339820a01dc56981db000e2b94099832f8bce48648ca4187820a01dc56981db000e2b940998251232a179c57887e500ee2b4c09981db023205a4657412d830e2b8401684e315ba04b4013808506722bc41978ad900ee05dc0038ae515a600d400f8665093e363c5738a770ffa0c3c30d83b48ccb061c570802d09c62b740968027010a01dc0bb8035003e199418783a321ce4252332c08b00ee2b4c0e984e315ba0414458418789c6061c56e44e386722bc403b8ad30116001c5728133004e00b404282cb1f1a138c0799255022a29dc5748169093232c2271c33915e201dc56981d30116001c57280670266125425b86fd15ce1e448be43b58746439c81c4187825a04141978ad900ee2b4c405800715ca01dc5698027005a021424a849901e62ba40898ffd14ed04b6082833915e20cbc56c807702ee199456981d3000e2b940998119010a0b5c1688ae115b60c441a5812d1182061c25284990aa22bb45748d0709c633fa19cc32f15b201dc56981d3000e2b9409985e7094e0ed44028add020a17e44c38a7706220ce45704805876a001c572832f15b2179c03b8ad3058a498456d43b5800e2b941978ad90bce01dc5698119004e00b404283b518e203d4083810506d203cc5748add062212bc2558ae115be2bb457383af1b722012638c00715ca129c1978ad90bce01dc56981d30116019c09986fb0dfa327c3c88c7115ba48649094c7180ee2b4c1978ad9130e2b7c1888ae1076a02142b94c699aba2b9a4c3c007130e2b921dac00715ca129c1978ad90bce01dc56981d3011604cc08c830f199a0da60038ae500ee2b4c08c8027005a021407a810701e62ba425784ab15da3914573432f80660ed4197810520562b72197c177076a0cbc019836911810cbe0038ae500ee00cc2538af105aa0cbc12443b580660ed416985ffa44a09021dac3b515de17fc0838ae9088242e22ffc3b515de17c42ff800715ca2bc44c3c4a7118301dc569808b03a622c608c8133199917fe1878266876b05dc0038ae500ee2b4c013802d010a18242ff82d51f1a0ed424a849901e62ba4770811502261b7456e8a770e12342c0b4830f19510ed603b800702ee18242ff82d51f1a2b4c0e9808b00ce04cc6ca8c5d076a33f22ffc6650bfd1c7e2568ae88ae70ebc1d0433985920b3c56e8adb020a09447f34007882a001a133d19d0c3d057603b8ad3004e00b404288b0800f01dc56981190ae62ba4212842914ee3bb400380d1018a33dc653815c800f099c2b98ae9085229dc20e8ae30086109403b8eed084e2bbc5698119004e00b4042800715da076c67b833918ba03d408086e301e62b7403f82c704aa2b62003c57315d2099c003807715a6009c01680850e3e2b74458cded022a2b846bb831115b11c7e2b98ae9085229dc03b8ad3020a073419c457380ee2b4c0e685728be719146f08af08ae717cc576850900ee22c453b8eed020e2b4c08c8cf70672317437185731a86020456c8ae304aa1c7a458c5f315da1424575807715a60464217842318d22bbc57181cd0b66190467b8af10e2637743d587d315ba3c9475d45f3820e12fc271807715a604cc08c858b03b6126c19c8a77085e10b46348aef15d6149c2e18caf0b5e1a04446860b11810ce603b8ad30266046419c8cf70be632ba19cc0772091099e003830f00ee2b4c0998119006603c424a84b9096612b425d824915da2b9c5748af115b2076c0478107195e2b4c6348a771dda35542158aee800f01dc56981330232001c24a84b9096612b45768ae715d2076c04781071999001e03b88b118ba1b8c4c38a77000e2b6419c8add14763bb420f842b04ce2b8a51dc1051a86472472a471f88422bba0aec425083a05722b9c49d0e3e2bc219cc033010a0ce41638572800f261c53b88b118ba1b8c3888c9f026623fc0038add018a0ce24c3c8b10e261eac2148423085a2ba45718aeb0b663aec8268add06723774919400780ee04cc003825515de10ac210815d9dda0572003c00700f923fe1288a8d000f001c11948b180ee2b4c0e6807715a604640ad471d84aa3874668433980ee2b4c033813302321c7416582c705920b145788ad915c22b6c0ec808d067233b40838ae9084a109c57785e11f06327c214871114ee3bb4717476d8e1e3e0a38ec07715a604cc08c8027005a0214079925501ea29dc0b481cd02aa333c2f9cc5d000622c22b9d20115e217f412143b580664a1a1ccc133023200cc6668369861e0912197c3072129099e71f8aee825b1c743b687470e3233ec104831104ce08cc1718da680ef04ac096807723fe2b9203bc32f00ee2bc416a8ad905a22b6c09982cb15ba01a40948ad505ae2b841a5810502560e64045812d02320da40c3871b1b2a12946d18aec86d3007c19780dd00ee2bc416a8ad905962b740998c5314ee01a4082839902522b54045855106d21b7c37a849f09322b9c5748a8d18920ed21b4c32f00ee2bc416b812905a22b545708adb06960b544c3407787320cbc0948ad5011604b409581330ae62b7416282c715b62b64781873300ee17746658af714ee095457783690be62b921b4cad900d2129c07f86f480ef3c0c399832f0ae62b741638ad900d204a456a82c915c20b1456d834b0412) (ReplayFast.packedGroup 6 0x41c57585b310432b7c0358007010a058c64e830f15c210141d3878d19ce1cac3b78ced03fe390404581a5249920360e681ea901712646d947fd95ca2b64159806b020e12543228af1096e12f45738aed011e0f2c3fe480595e212dc57384bd15da0f2c047806b020e125410b8adb05621ff60e88cba8ea71d4c25d8af10eda1f963208aee8edb2dfc73847538b3202140174751810a12e43a882c70b3200ba3a8c50915ba14744808ad31dda28ec36e8709048a090c18782d302b207645704711810a16646bb466582d249122ccc59920b517fe7008aec8b330454574857395be0c3c190831b15a645ac57044e38082334a23fc52f251d0ed612882b3020a001c04286e119f6020447f8eed061e058a1c3cad303b235aa1b4c4ab0c390cb60b185070a263892143c287022629dc1968add15de12c41b48ad904a20acc08283b50bba17bc572838715d61b249428aed005a487a1c3caef0bde2b942ee8287022629dc1968add09620da456c82510566041431684bf14aa295c0ba808120a21b743729285197e1d5c1c38aed04720e941d3830f20da2b821dac287096232621b4c0dd0be218f2143caef19b62bbc1968add06d2110453b8105097e05d404086e50eae0a1c41084b1010a0e6679b80f2870f40fc17642878c5a295452b82d705a22b8456d8751050e3cfa1b4c4b1010a0ce456c825119b229da19cc2d50be200ba196caef065a17c456c844114ee177421e843315d62b8c0218adf1c322b8407f8cd3057e1b747888cbf234a2b5a196c4b10b750a7603a90b882b7001c04281630a3a0c3c57686b71aae166439a83490aa2056a0c3c2c70bfd057665e917e82b7160c56a413383a23c32096c42715de3cdc04287ff24dd03060168aed094a2b942128a7702d22bac2d788d880ef0454675402d94ee05a403b802d15ba0ed40398ae5093e2b9c06280d300e22b6456f80d9092a0c447098ad7053a3fcc2db847f09a101de79b808501820b2c6c8402d805a05a406280d1000e0214038807315b22b943fe8ffd04a2127c1878ae115ce020483686e3074a01dc1d1872b1dae2b541a48ee70b5604b2060ca7715ba05a406280d101822b640998ae1074e056c187815d0b5616e46c2820115d600140b0c7290dc2334a0aec495010a16a487a831715bd056e57083a714ee00b40b480c501a632a482f8aef15ae17c43a98c27247904ce53b80c115b200b4099815b1fc22b9c24f8ae50bfa2404121415b810a00b476b8ad5025a0d2491283a28267054c24a80850b7231f46f085fd0bf62b9424f8ae7178214a2060c02d02d2031406880d3000e02143fe8ffd061e2b8483683a3074a0d240608ed715aa04b42d58ee71bc21cac2ee9168825b034482385511a76055a060c00706b601dc573849f15ca145428d866a80ef3f848a99070805b0b5416b8ad91ffa2b82003c035000e2b940968ad5005a1254252849f09322bb45738ae90ace119c2648fe0805b04b456a807715a604cc08c8027005a02140c38aed0182056c57887e5097a03cc0ae8ae91b32044c56e8a7702d2403a0aec0c102b62bc43f2818715da0cb419c8ad9000e2b9403b8ad300ce04cc08c81cd1c6e32bc6768a7702d6339c1c3415b830e2bb4060832d025a2b540038ae500ee2b4c00f802702b62b746cc8ae91c6e31bc53b415b800e2b9419c8ad90bce061c57680c1065a01dc5698133243207348ca40c186722b640038ae500ee2b4c099836901820e6457885e724ca2b8416482cf15ba2b6c90c864519962ba439d87911e2628bc5738c4915c50306078833915b2061c576800715ca01dc56981190182041c0828ae915ba057416582c502b62bc456d87110bce05821ccc33915b201dc569813302320b5c1688ae115b607641888d8c86d30ce456c818715da04b456a807715a604cc08c856715ce023c1b4839915e20b5c57081d91acd0e660968ad5030e2bb42b38ae70aa20ce456c800715ca179c6be436981e2061c576807715a604640608107020a2ba456e815d02b61c2c3ca836886730ce40968ad5026204bc85e4369825a2b540038ae50aa2159c8398ae686730ce41638add020a01dc56982d315c207641668adb011a0e6219cc12d15aa04c401a801f004e00b4019824112ce090a196c027005a021407a810701e612bc57441878066061c56c833905a64a1c0c38ad906720b4c03b8ad303b6001c572812d15aa04c40978133023200cc81e87130f220da46668011081a1774124832d0cd50da601983688673061c56c80330672138c0828add058e0da61b485dd0485138e57084e3000e2b9408c807715a60ce481e87130f2233540c38ad903b604b456a812f00ce04cc0198ccd2496004456d840d059a1774746824889c7001c572811900ee2b4c19c903d0e261e4466a818715b2076c033813309c633349258edc89c704b456a8131020a2b7416391c70bba0da219cc18715b20c3c03b80070b1604b456a813100663fec122418780ee2b4c0c383110ae62b820c3c18715ba001c572833915e2179c271807715a6076c099811906d234cc6664573830e2b740038ae506722bc42f384e3010a0c3c2b98ade89c701dc5698119058a0b2456d8ae106221db481e43b5901a2b8219cc7e5030e2b741658f8d00ee2b4c0ed8133023232bc6668169234e0c4453b8d5115c1061e03b8ad303b6))) (q (q (ReplayFast.packedGroup 6 0x2140398d7b00d229dc0218ae9020e2bac0ae8ad9093a0bbc04b80f30a3a0b24776900500f50bbe57485b315510b1625c84b315da2b9c04784128473057456c815b15de01a453b82391bf60bdc57882af05920b142f38ae508422b8c021815b15de01a453b842708562ba45758107093a4014669423982ba2b640ad8aef00d229dc032808505de08e4574810705e22b94039842115c6010c1e08adb011a0ae4104841315da12e40798093012e2b54573851d092e0f248128ad288271084571842b15d601a453b920b24110f060398085082235ea178c15b02ba2b6411c8ae9020e0a040348a770bce126454e8af105e22b6c30d829515ce2b5c12680411b1601f2178caed020e01a453b8065011a0ae4104923515c20774681429d896e188a12cc24d040a01046fa922c849f18b430e423995de0a1c57885e724cd05762ee82c71e423c9c0ae8ae91c2248dc17b415d8bba3c9c56d808502ba2bc4163802f053a2b940348a770f162a74576415d858e37ec55f82fa82b701a453b8f3702b61774127825915b21c44790823915ae010414e8ae50bbe2bc403e84b70dba0574573429d858e01a453b87530e3d09660ad8f37010a17842f18af115ca07261658dac82b701a453b815b00e22b6412a81c910bd08de11b80411949072656f815b039203a469c41c980d229dc0388ad904aa01bc14e8ad30c12001c0428ae122e6076492c8fde82b73cdc0348a77000e02140ad825504b6093c56c8ad715be35dc64882110646125418b829d1da22b8c2098ae50cca2f620adc1c915e23cdc304806914ee021417883c115b2180c16082591af603cc56d90b90592332c5708737197e1dbc3e786dd0102056c5698eed03b20c44945871c87830bc40e48f370c1202146bb841b20610bc679b806914ee02141788ad90e220b1c7908ad704720f0457287ff0ea62ba22fccc8b04850f060348a770082125472342f183922bc479b806914ee021416082591af603cc56d90b90592332c5708737197e1dbc3e786dd05e22b9425386c885e301a453b808100fa010c0ad8ae3083e3bb212cc2c11e6e01a453b808501e2125411c86c915ca1ffc938423980d242e20e4cf3700d229dc042807705962ba40798107092a12ec25b8ae515ce35743c78791193e1b9c11c824f1c96010456b8f2103922b62127c06914ee095412d8ad91e422b5a11cc0851e6e01dc574806914ee12dc57384bb15ca35743c886e70f1e327c25e8aed092a041c0e48ad90bf608e493b904900f508e60348a77000e0014021804115c62b5c64882111da20c3c19482f0839301a453b8007010a09547248081061e4962034c2390bba093c03483c115b901a612782390bba0724572806915e220845778f3700da021412c8ae9096210d40798ae305aa0b441e38ad915b6094c6e28cca84b32084921423990422bbc11c81c915ca2084577825915b2178c0348af11e6e01b404283c115ba19241298ae9096210d40798ae305a22b6c9368cca87830724572806915e23cdc036808500ee0b2c4608ae901e62b9c0838499097a0f2c576840d0b62339c3d384c31dea0cae02b8c5284b301a4578882115de3cdc036808505aa376c12780f309622ba48cc86492531093e4108aef04730444089872e839301a45788ddd15ba20849348aee80d3208457780690bbe2b94214927080d32084577806903922ba421a825915b208e456b824f19c508e60e48ae900d22b94253843515c60f1c206878f193e096456c82c10472044c90d8add05062b6c6658af715be2b4c1888ae10592342211cc11310422bbc11c8f8304a6093c56d82a795ba2b5c141c2c50ded09661e0888d00d22b94253882103922ba421a8ae3078e10343c8811300d63c9c56d82bd04b20cac37e810515ba0b1c121914905ed09667938adb10422bbc82d905915ba0a9c56b82590506252a1e0c069104218b48184389886a175a1c2c2f705022f4211dd22b15cd01a603484ad15d2072641087e480d320845778f3700da001c1c2806915ba094c12c8ad915ae0154108803907a2174a034c3851e6e07240368085022235ec92a8d7715b60b2456c808d04122bdc570806915a6073c214831115d208ec0838cfb20450e1679b8085070a2b642fc8add022235da1c2c82115de49bc1c28aed03a212a479b81c900da02140888d7b15b63f9c083926a870b20845778085070a073c5198ae0870b2084577926f1e6e07240368085022235ec92a8adb0592332c57087370ede1f3c1c2831102b62b4a1c2cccb0e6e1dbc3998795000e02141c283c10e6a22c41c443c1874a332c3998cef04120dec696828105e90e16003808507820e14458cad50692160c2a8856715ce128c9118452904322c447f8add237a1104574810710422b4c94f880d893207340b5880d002225ea406c16b101923fe79b890111fe2bc2480c44115d202146ee88c115ca490457348ff88762b8c2208ae9085e2b94640924115da2ad45734821a42e001c042882103a2073c0e58aed15c22b5428e851f15ca490457384b5240e159c233858306b63e22410c82115ba10ec48088ff15da147455a490195ce490445848ff90422b7479b808511822bc4217843b19022b8a460c4b705964952410c821116310bc5724821904210ec5714821893246f408383c71162143457685b1104122c61e38499237a) (ReplayFast.packedGroup 6 0x2341628ced0dc20602162c26d02ba2b9403984ad010a3cdc07982d715c20a9e0ec81dd241d09b6578823902ba2b940ad802f15b20acc0348a7704a204141368ae1084e10945778387154e14740ee8aec8507001c042816306322b7a136c15d15ca12b40429283084e2bba11cc08502ba2b940398283092a056c0178ad9056604140348a7704a208e4136838715c23b7c30f428385062bb40ad802f15b20acc082806914ee094411c826d070e2b840ae8ae500e63cdc6f5428382b600bc56c82b3020a01a453b8251047209b41c38ae102ba2b940398085093612a42508ae915e22b9c16b8cd684db0574572826d15da126c2128ae884db05742848ae484730574572807300d229dc0ad802f15b20944003808502c60c3c28e8aed093612a42508ae915e22b9c1438cd705a22b6c6c08cbf0dba060671f841d15c505760ae80d1030105760ae8ae900d229dc0ad8105005e2b6415982510d9208162f3823883030604037826d093e0814573426d82ba2ba40ad802f15b20acc0348a7704a204148ca832f0473178c1438af0840b0574574808519ae0574574815b005e2b64159806914ee0944082906b15e20a1c16885e315b6332c39d8cbf0f221b742048009151906060ad802f15b20acc082818115e2129c197418182ba2ba40ad802f15b20acc0348a7704a2041414385e3198e2b9c30d8adb199632fc36e80811c7e3bb42188ae282bb100c0ad802f15b20acc0348a7704a2041404292110ffa126457886c90bba057456d809505a203cc0378ad30302207c102418183b20a0c570415d805e2b640348a7702b609441598499020a1b242ee921115e2100c3fe820902ba2b8416b823905062b4c7058093012e2b5457381d707962bb428683b50e861e5c136818108a50a0e0ed8de115d908e60178ad9011a12640348a7702b60acc1288105040b01946e4415d805e2b64104808d093201a453b815b0566094408280651b9212640348a7702b600bc56c82b304a20574119873b197e1b7454680091c3d05760ec8368805f00bc16682d50c3d00be038815b020a01a453b8065010a00bc5748cd715ce023c1028ae502ba127c1e5825d04ae0a1c56b8adf15e23c64661905f06420adc2ee8ae115a607646744205805e2ba40388085095a0e620aec02f15d201c4042815d15da12bc1cc415d893e023c0178ae900e2056c082806914ee05741438af1056e07443668d590bba010478c8ad682bb056c0348a77010a3cdc07984b115e2177c15b920b198d00be0ad82d9005e48bc577402f82b600bc2f88dfe805f0574572815b05b2021491f8243100a00ba0aec76d0bee021425d802e82b701a453b8add02b62bbc11c82c515d2057456c82c70bee1d4a0aec2c515d22b7411c8073010a0a9c0ae849d092e2bc457382cb012e03ca0aec2a715ba08e4039808502ba2bc4165839882bb2b740ae820515b60ae41628ae9020e01a453b806505de02346768cfb1f061bec3a386fd0ee6082414182c90c6e09b41c08ae085df2b7c56e8df11f590a9e1028adb04120ae40348a7715be0b14574810715ba08e403280f1092a12e425d8aed15e20a0c8eb81db15a50a0e04686fb0e8e0e12102c06914ee081412682a6840b0b14574810715ba08e4039815d010a2b7c1778d7b0506125425c84b309762b5c5768ae715e208140478fa10582327c19c8c9a85df2b7c1628ae9020e2b7411c807302ba056c577806914ee01940428adb011a0ae46658cfb193e0bbc17880f3092a12e437d8aed0673475c7c58ad285e3025c6fb886085df2b6c046810700d229dc03282cb05922bc45708fad20450a0e1418adc858b2b74042815b047212b40398d7b050e187a11cc15d02b62bbc5728239050e2bc42198ae3078e01a453b843315c6010c21e8aeb094e103411dc7910dce334a11cc23915ca05740428ae904762b9c1628adb012a35ec6bb8ad905de01bc569806914ee073464782bf07810b16572815d00d229dc574823b15ce35743c78c9f05e20ce456c82b91f060b146478369861e33d4569433984c608ec11c815b15de021419c862485e308ec5738ae515d20bc46908ad885e305740348a771aba1e2467782090572323c3868af11f5a2f441648d3c84772b94574849900d229dc083823902ba019411d82ef15b60bec1648ae11f5a3d2492542ef810a3eec6bd423b8472021404b8d7715b22b940ae823b15e20b2c079806f15a649cc162c49900d229dc083806515be0ebc5708fad0622492c67d8f82847712640348a77020e05740328007010a0b04178824d15ae2b7c1d78ae1039e0a0c56d90052496339c67d840d10120024187925900f508e657280f104720bec6b6849502ba056c0348a77058a2b6407f836915d208ec57884bd096e0bbc5768ae719ce023c78483c1a46a2b8211dc06914ee0b04178824d15ae2b7c14a83af15b63eb43c58c8f04750da60348a7701fe125407880eb01ca019404282871b2212ac6bf8af115da2b9c0e8808f19bd0bc60348a77020e41aa177c06914ee0a1c25b8c6915d10b166b686b302b62bbc54f85f115e20b141b48ae8858b01a453b8bdf15da1e2c56d8573233908e607882fb1c122b7a0aec15d15b208e43868af10bce2b940ae8ad902b62bbc11c870d15e20b040428073084e10ac2108ae915c60b146bd82ef15b62bb4046841285df)) (q (ReplayFast.packedGroup 6 0x160c2b088ce82ab04cc569806914ee05a40aa813315a600bc07a806914ee019452a8a5702b62b740ae83a5040a1b7437186e50e561d5c17681cd15e618a43c9808b1d3d08160aa822c82bb0554007813315a605740e68204845b00bc07a8069010229da102c15b15ba04cc569806919ca29da0aec13315a600bc07a806914ee023404580c915b62b54809873882b70554007813315a600bc07a806914ee073439c8adf061e0ebc0ad808d01163b120adc13315a600bc0e680f500d229dc0328fe882ab003c0998ad3005e03d406f80dd01ae01a453b806504a240bc1268add15de2b5c56f83af02d207340aa87930dba056a0aac13315a607340348a7702d20234045922102a9056e01780f500d2081453b400f82662b4c01780f500d229dc0328ae103b205a40078ad906220572007c00f15ba056c570818180d229dc6488ad7008200bc0998ad302d2045457481d901ea01948ce8adb24961b84891400f82b601a453b800f04ae094411c8ad704222b62007c02f01ea01a453b806502662b4c57081d9001e33b467d8cd503022b64188823300263dfa0c0c15b00d229dc0c0804115ae08ae108802f01ba09020c0c15b02662b4c57081d900d229dc032802f01ea003c3c986dd01ba417c1158ad6801f056c570813315a600bc06e808d0006003c56d818115ae084c11c822d0dba32fc119905f15b108ce1888232847300bc06e806914ee09441208ad8845b00bc07a806914ee001c042925900f106060ad813315a62b840348a7704ae060456c831110ad0606946815b95c2056c0c08ad8845701a453b8257005e03d403e418183020034001830f02662b4c0ec802f01ea01a453b81691e4601ea0c0c30f02662b4c0ec802f01ea03740348a7700ca1e4c67686dd0e4a339c66a822d030208ac56e8ae304da38fc12b8aef15ae3e6478c8ae50bba202a116c13315a6076401780f500d229dc0328007010a2ba408a8add1a160e9c71e8ad524a62bca115c13315a607640348a77005e03d406c80d7000e060456e8adf062e0c8c1158ad70082095c6ac422b84223b420c0c0690ae629da0adc30f02662b4c57081d9005e03d40348a7700ca056c0aecfdf1c26095456b8aef02aa1e4c66786dd000a01ea0aac02f02662b4c07a806914ee00340aa85d118ba2b8c3718d4282b701a453b9049026700bc07a806914ee01940038085030232f4141813324b205d43328adf15d62b6418e851115c22b940e782bf20ad04ce1158ad902660a0c0c0802f02ba03d40348a7700ca056c1268ad715be0c7457081cf057e1e4c0468adb1df208e41d2822c850700bc92f815c847308ac56c806914ee056c1268ad702ba08d614a82f482b708ac56c8133061e060465f802f02ba045457480f500d229dc032815b104636043708adb0f322b840e782bf20461e4c57884970be908c62d88596845b08ac56c8133061e06043b5834907162b840e7886a845748a4099c15d005e01a453b813315b216643428234826700bc0ae823915ca147457681d1022a2ba424d851115d616cc0348a77208a060407a8065026610544c68a2b111a08ac3c94133805e057408a8ae904722b942888aeb0b6614748228aed030203d40348a7700ca17746df8ae7026608b4118896a8473060465e802f02ba045457480f500d229dc00384991e1e45fc5788ae70c362b6c15c8a4d03a217fa11ac181197a00bc0ae80dd00d229dc2cc85dd1f1e1464572925f1ab50606017815d00d229dc0c08ad90b321a1411a8aeb0a0e322c68e8181248d08d6017806914ee05740c08ad90b321a1436e80f501b2035c003817509c6350c56b8ae3192208441948ed083031b7401780f500d229dc0ad8255049a2bbc56b8adf03022bac0ba82059a861cfa0c0c007010a0cb20adc02f02ba045457480f500d229dc0c08aeb0a2214345728aed093207440ad82bf15be383c570418182ea02020aec18115ca14440348a7715ba057456c83b50e520604572851d15da14445758add00d229dc01780f502ea07442d7820115be0e941d38ae1063a449a0c0cadd02ba2b64159806914ee09440c086dd197a32fc11c8205046a005c204423980d2045c0174181800e02140b1806914ee2b740ae8ad904a200bc07a80d901ae001c344818115da145c2868aeb09c601f456b80430506316c7688ae283030acc0348a7704a212940e8815b805e03d40348a7700ca4654102815b15d1057600380852452058a0adcdc9000648b2017c15d15ca0b1401784b924162bb2017c15d15ca01cc0348a7702b600bc56c8251020a02141538ae11dbe2b6c0c085dd199632fc36e82390a222bac23f8080847302140ae8ae500e60a9c5708edf15b606041628ad303a62b54049920d01e506061538ae1058a0604574815b04722b4c0ed85f315d908e60c08ae904720574572802f15b2056c082806914ee144428e8aeb15da11fc2d68dbf076a2b9c3d384c324923bd2153c2c502ba0a9c57242c5858a2b6c04a818115d20574572807302b6021416680f305a237fa166c15b02ba2b940c08ae9097637fa162c23902b600bc56c82b300d229dc0828065011a33b40348a7702b600bc56c825103022ba4370826d15c60574572841f076909b6021922c830308e40ae8ae500e6056c0178ad9056601a453b810500ca0214256826d050e3cdc07982d115b6) (q (ReplayFast.packedGroup 6 0x11347fa47478aee44f22e7c5cf0d8d1d063178f3e8e7f0e043f340b186be02c4873473b8b0a2f1a39cc67f2146181439bc5d505aa417a39ac62d210d1cce79383608e5f189c87642358d8616041b98eb904691c7e778868e8e3b18bc1ce46f78ce621f437b87fa8e23451c15646d782761b5a37ec62921511bee2c085c48def1de4892463f8c7e0ea2379c6290d951b362a385c28d43184c35046c98c5243e2332cb9502d22b22330c4e108c603cc2d3c5a71e8d0a4e04d8c39052518de3408bc10cd5189631186038c3a17fe168863c8bf7023468143c18782237457a45f38a52048489445eb8c5e3bf48c785ea8bdb09f410e4335866a0cdc16985f88ae72e2c0b48aaa86972f541a58be089c719b468d44bb8d560c043f544ad80920f7c8d1809e87473d2c30f432598162f4c1258bf2822f0b5c0f484bb09c615cc08b83a303260ef4823411785ae07a425d84e30ae60dcc0e3812307163fac2f980930d12045c6f090f5064a26c4888805f0ba9045e34482d703d212ec271857306e6071c091838b1fd6159c2b285f3095a024c6f085ef0bda0c9c18285290bea465c21e81170bef0ecc35a45f5828a367a2f9c2d703d212ec271857306e6071c091801b0be6341c0c983a30d123f2c2a1814c8be70b5c0f484bb09c615cc36188b88ae70b5c0f484bb09c641b41cf836f0326063c0e390470d1215cc00d806f00e646b40a6457385ae07a425d84e3073e064c823906d097a0dbc0e3835d031e0c0c0498f710c4615cc63e8a310925166624c8e368b2f07340fe4573a176119a271c1c323863f4a25dc57b0b02411a256c1e905ae12f46f58edf012637cc8e1884d0af6341a23fc1711b9d11e60b88dc088a705bc8aa415b82ba17647b4805b0532056a20dc5f113690d3e64288130ec21efc330834e88272de45b88b5915163ff45b441a1833606840f1856a88132b3c2368acc8783026446e8b8705162e3a1dec6c31ee5031629c87b30f6e32f4394840501a203140fe43b5894a16bc20291ef0a710ebe2958387088d0e6608283a706961d021c3c4ab08cd05860b0917a870b05c46e78ca31b810da608e87008673070c02c81c0838b017c02d81c4865f023c53d432d824e42da191c36d04ea066413590c08623048c0ce42f180b202da177c62305560b3625b8f94858b167c7a342b3806e09fc1689034854f09d41b682aa853b189c8544287a1963b041c581291e4e0cea130c61110fa34a4130428386ea0702136c0350046051a12ec9f10276249a12ad0d11211091e2648c4e84830dac1de42399bb6187a11ac6c306e60ef2119c62b08f108b6315809b219108ae316861e844309f48834205823e36f20c3c2750c45060618f83b10741057622e862282b702d40878c7482ab0dbc7114133906e3dda096c123230d034e46a88f906fe0e0447d40c186e60efa042c6af227501a60838e0c807701747d9402f853a18f2016c10d052e3bea007c4851e3d001e003830f025a2b640998ad3001e00bc0168c9115ae088493d402d800e0c3c0968ad900d229dc007802f15ba045c15b82b1005a2bc456d8ae5050e309c91c86090bf63ea45734007825a2b640998ad300d229dc0b4800f005e03d4003808500762b7408b82b705620ad45788adb15c20a1c10b91c902aa1b746608ad4807704b456c800f02662b4c01780d315c200ec56d822115ae08440c3403b81a62b840968ad9018204cc569806914ee05a401780f5000e021410b815515aa35cc01d804115ae0a5411340d3805e0454574812d15b203040998ad300d229dc0b4800f01a6033c07a82c320a62bc403c86dd1d8e3f720aac35d1dfe3b0c2c1857b119d04b656f802f001e0acc56e82bf15c20ebc893813315a601a453b8169005e03d40968ad71a921b74384800f019e3ffa096c00f057e2b841598add075e0ae411a8ada8183003c0348a7701822b6415982bf0572093456e8ae115b62b5c56f83af0469030600780d3005e035c0348a77010a030457082b524fe2b7457485730301030600780d302b900b600782b515c20ac456d82b715e20acc56c92251869003e007815515ba01a453b825102b62b62007c00f00d205540178117005a2b940998ad301ba133c09680c115e1056e0aa8add001e01a453b815b240505560aa800f005a2b94068813315a600bc07a80df01ba035c0348a77010a04549008ae915e2126c102816915da2b6456f925b15c23f7c8178aef0bde16ea0aac00f005a2b94068813315a600bc07a80df01ba035c0348a77061e055456c81690e7240bc577842115c6498c6a14155861e03440998ad3005e03d40348a7702aa2b5c1028ae9022a2b740b48fa7236d08160168ae500d229dc24d849d15da2bc42fe875082ab00bc06e802d15ca3e6457782110486055456e85fd0de500b60998ad300d2126425384a515d22bc40168aec82b7084401780dd00d229dc121815515ba09745778f990be23e8c5724155805e0374042811524022ba457884990bfa2b92007c00f02aa2b640ad815da44a04cc569802f01ea03740348a77048e324c56b825704b62b7457781150bee2ba471b8ae482b704cc569806914ee05a40998ad3039a003c0aa8ad902b604cc569802f01ea01a453b8065198a00140208ccf15ae0c3c115415b805e001c042808d011e022c56d8ae715aa085c1ae8eff1d86) (ReplayFast.packedGroup 6 0x146e29884ee89f737bc7b8447184c6188a209c6750c1e1a3a197c6150ba90afe07e84128547087c2ec42a1989218720fac2b9041209a20bec4b708cd012e151832f02fa1ac4359804b0a5e0a842e0837503ea28344ff892d02fe1fb43b4881b22a241ba0fac2a3065e05f42e0836d0d621acc025852f14720dd43368471057e19dc1bc83010a5e17142c58fd50da6205440d816b0fe61d6c3bc8d0f0c1607d215fc379125e28040bf91af0ed21d843568777057d11c633b83790d1e1fc43f785c50ec230bc2c591af1faa24bc0bf8a0083eb0c0440988150ec21d6c189870f062905f6359913d065e0a8c1b6837502fa11c40a581f488e30dfc54641f585420db40fa837102fa0e6c1a08b7283eb0db4197804b05420a8c2e08a39026a1dd44ea908506fe19ec4e981f50d760e74409881b0fb21de4323912483eb0dfc0fa858b1f82190c7f242a3865e05f41b683750b82012c15082a3136d0afe32383a88547271c1bd81f50b1626fc48e82bf13890a860be83711dd50a6e0b58a8682fb0cbc025837514762b3c0be8a2f11a224e429a893a83eb14bc545417d82fa0cbc1ba85c1009628ec567852f0d661ac48a8837b053607d429a81f112490a6e49681f111e107d646382bf11d505f651d84fb009614bc35986b102fa168c2e2417d86ea2b3c35886b306ea012c297836d0b82067c197814b08e204ec5ae851b1512172c032808b06da0dd4238813b029607d40f881a911fa001c0be8c8d05360a8c150880916ee2dac5b18b6f16ea0f24103804f04ae3b4a28dc37502960db42e0819f02762d7428d80510352001a28dc04b0a5e1acc3588dd50b9511c646489310a6a24ca197c6b3227a012c297832f15150e6631d861c869f45248834343884e472a197c04b0b820dd41b683710d620a042c5832f120628f429a8eab14810cbe4ec89210d62278c19788fb0a6a3aac51a432f89aa05fc2ab87c510320cbc4f0853511c90cbe88c8fc313bd04de09b8728857f05fc1a741ed8a560f642944179820a0bb43aa8200826f33546d7404b8b5617041ba836d0d661ac41408547136a012c40f87751fc6051c08c8121024604dc5348b850b962afc62484351012162c5d98a97160e05a407f803d02ae07343858cd50dd61ca453d820108e21af4471413780960dd42a3891f06e21dd440f81470d661ac42e281370a3628a209bcfe30b9620243ba881f028e048426b82bf235a1a241a18b3c8097247c2a385c106ea0db435986b10502052c56685a30b42067c1cc806f0a3a012c5b08b7d011601ac2e59011191a0a6c15182a11012072c5c08b6d16ca2dc45bd849f07960ac4103804f020a05e478d404b86da0dd40cf813b04ba05fc5d7806b06da0dd409d825d02fe20b40cf814b06e21acc35885cb2022323414d82a30542043c07982af17662e945cf8b97020a012c103862103da04dc197462180d6239447481ef02720cba12ec25d11d50e661b685c106ea2b342d1819f0296247c2a383710d661ac41cc839f1cde0b5c2e59011191a18821cccacd0b46168448f85470d661ac41cc85ca827704ec471441388da2a9a1ccc36d0b820dd40cf814b20220244646829b05460a84087841301e60e6416a862087330e640d38b8517562e7c5cb8ba5173605941258e1a87332d845bc8b6516da2dc45b4824b0731104e0a5806d00e23dd4209413b8276272a553c49719b926d648f8371145e278a48fc54706ea0db41b8892f0d62247c49086b3154e24b44d989b50296135c55a8eb0936b172c56589b4954f1acc3588aa69597247c490837b118e26cc797833f063a2de40b78aca936b247c49088c70b8a2a442c589b5125a2b4e22089b2959f207c3ba8bfb028d2b2e2208aca959b1ac435985470b892afe26b8c4b1d612ad621082be9553098c2268622954f45444da4a8b8d661ac42e245c19516151c2e04a9d91e224b409d89f68b831ac4359836d15160dd47e28e330b36137c2e085251896109c2e94a8da256275235ec37b0d4e1d7435e8cf30cb644c2545c375149b0dc45264a7b81f2028253bcdcd0fd9295e1bc91ae94ab18bc3974a4d949a29544ee81f111d929560f981f711c92936463892903f2248251dc6b11d5528ce3179116945f07c44794a2b83ee248a0d0c6850cd604bc0d044fb86e20d1a15fc68109f614a215dc2bf05762f524dac37b101d26c67198e6a8ee72bfc3b9470fa35e0d346d7870f199506860d08570930f0e043f0478b83961e2a4b5c62922050a1e183828688a7072c229494b80860582406c107101924260e68d4088b31164727490181f646ea47fc08d23b123e608091c891bb0dcc84747eb8b021faa46ac2511e15230624f8fd08df71b0c37d48b1812e2302435c1151bf916762ba859c90c303dc8d8485f807a473a42bc4ab1d41059e0b391849047150c745401d806200723f2c57f0fc9208604491aa903f135c8ea41a383be068a404c10f23c9046e08d8d88900b12d489b47ff86de4512270c4df09c11ff61eb909e8fd71ac48a0402582ea338200ec01d00491f9e2bd8ff68fcb1b0c7bc47999ff2402a3cbc66d13fd1e3e02f8c828f1703e46c34773828e052c0308ea48edf0a148e2476d80de0254109812100be00e463b81e506b2450c655425b8082096c91645f783c23b7a1d6c3ad0bed1dae0b58d248ea70fd42454751897e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187a399c6b10e65259e0f08daa9277431c1544931880213ea472c2d5089113f61f484fc91c715d435a48d18a6226122fcd15b0bf1169e26f85a689ff00dc13f439789ae150c27f4395872a0e5c07947d58ce616343ea42938c560a4a120c38b048122e631391dc915b08fc8a6433782420cda1c9c39301e5226632c884691230e3441446d78a6a1b5a445c16521c5221e2a08fe290ff15fc2e5487986ea2136059858703851bee0bf8a76846b213411a86fa90eb18e431d80f290df18e47cb84b30c39198e437866308da11ac59b4663983211cc59c402b8056198c2358473150521be59d8c2108de306a125c3750495218e6cd82a48037006c53d485180362342427c01b1261212600d88e2908f006c49d44fb803613ea3c7c01b0f1d1fb600d87ec869f006c1a74661803619822fbc01b0bed08d600d82348163006c05845f5803617d2110c01b04410cb600d832c908b006c66b403b803600ea421c01b1da120fe00d918880ef006c03b483b803647f241cc01b12cd20de00d8a989063006c84d482f80363e6a414c01b21e11ffe00d91668fb7006c3ff44e1803613823e8c01b22210e3600d838c89fb006c27e4753803631f232cc01b1bdd181e00d90e68b9f006c87545bf80363d82280c01b1af5137600d8ede8813006c6f543b7803637b2079c01b01e500e600d80388767006c26e43b19c5615ba192ce990cb23972125c0b3055506be0bf809b035d04ce33a84e282130db452040eb80360dbc0c98f4108ca43aa074c4011efa140205ec0bd1ebe039e02d85d881b312f43e840c18036238c8c6803880e70c2c0a340718d523102037c35d033d00ae2048a808037006c7ae8a8680530f1c1ef401b80362142013c6090e5d006e414802b106e009c00d8fcd029a00a443f888701d6039c44c85a90b1a22b2014c029005615ec8bb4029805200ac4454029805200ac8bb406d845e18343ed40298056221c013801b005205341a28fc7108a20e4417883f108e30ac3f887bf150e0dcc039806f038205dc79a883b1f7a137c4188e6d1d7e210c2c58ffa805300ac013801b029a0304099843d01d603a406c807100da006c01484d11d7a0bdc55840c1950e0dcc00d8027029a071c0159115106e039c039806f0182042414c8ec10b06137c7478fe10c45042654383730d6a2a1c038806f02120edc1d9833082132a1c07580e700e601c4037806d0b9e092c1d8833b0cd20c0c76a8e8f0aa23f8431285dd1afa2a8c1928b8d17b62abc084859881832a1c1b9801b004e05340e39115106e03a406c807300e201bc036802905ee089c05c8a3f01820cec3348e8f0a523f8421b8ff481832a1c073807300de009c1c5858309be3a3c7f08752805716fc015884f0c0e006c07480d905ee2a1c013884906e60304437814d10c521be039806f2359218e54383730d8622e40e0484f8b022122303cc63150d16fe303802b109e2a1c1e0c58106e63962015c3c1068a006c5438027034a051c01580e70eea318c8c8857f219620a443786ab112221e443a86110a6a189c68c43c1834a01b403780270036051c5ab8828805703a406c807100da0bdc6dd8ab701d2036417b8dbb0036069405a8607150e1b0c2d5806f005200ac35a8f7311720eac13f88e510c62a1c1d2806f00da29e41e08abf01fe36141008005152500ae0748a8701d6039c0158027005215d48c8857f08ce0d148658a84849701cc038806d0b7e2ab455c824b1541181e303830f0689181e2a38acf159a3ba4423858b215e181c4214acf908a2b36037806d151d2b2e2bb8e94957f01bc03683c102d229e2558c227147d2a1e5588a871f920d1a558cead156108361b7820c957712642024ab58aa2119a559c5510309181e774858b0c0d2ac61a38a86954f0dd405982ac952f374c4304a8b8afa44f2543ca8710512a260e881fc950f01bc0368a870a862a3a543c06f00da009c00d814d16ad29f627c8a308b9f01c40368ab68b9b17342e7473584ae2ac2303c07300e23f6c30386090e6929ee33488e314d309f41b34a4d80c24422520c2751cfe0d9418181e91ad2399251ec66b06be3c7251dc6750cee25b251ac6670cd218148899030945f0c044e043fd87fa174a4dacc3307e217624bdc2110ba91b661bc8ab30db2104a3c3c47300920f1c3c3880a83d725ec00881ea92fb02240478b048ac7158c25a83d8929b0234044808f164d24ee8a19132927313ac1da43e389d601341f14933834a41c2498c66b11c7139c272803885ab015462980dd1e320b5447185f10ba5238e471842f1261238e8cd805518a603744718f189263174c16ac43b05a924864a682e712f90b5616a805501ae314a16ac92105aa417c108806d18012486108806d1262248412180e3180124c682c8423206124862119042923f1864757491d87321892481c187096e399247ec2730c3d23ee0b68d4c91cb07340e58b828d4b186435248e38c2a410a468c095157523260458d82905b07841ad8a7c903f137c29347ed8736439c753475598be36ba387c03f01fe05bc03c448f811a0ac467643c39bca010c8f5431f811a022459240c18d860f0c18f80c08917123c814848a8e1712dc7c946d38c4e1d7210ec2730439012e1ba804b1499188633c858d18fd1716131822a8b8331ec73b45a3898219422abce571e7206ba151c3f50545) (ReplayFast.packedGroup 6 0x34c2c08a6b0a5e2a841ba8489065e10cc21d8ab722ca00b430e85c32382070a550c68b136d29ae52d89b78682175455e8b768e7f17641ee867701a63d441e0873f07ee218e4f289f308ea21f239fc0d3078217641ee86771ea21cfc43e87f10f5a218a23ac7f70daa1fc43ce84748e7f034c27483c10bb20f747a88a6b0a62265c46e89970cee1a3c3f887ad04d63cdc313873f158a0da431d8f66934b18a431389a481a745c406985d90baa18541ee8f510cda26f44a889bb1386189c33a84130fe21eb479d89b7054e2afc43140d3a2e22ab47a886770d1e1fc43d687610bb2175421b861508760fec1ee8abd01a619b45508371054e284c58e886317292c761318a6b0c4e27944ab892313d6272429890910e6a08bc1808353005a06ac58e4aa1a2e22ab47a886770d1e1fc43d6879d0bb20f744cb8b9710c742a44318aa0972f26644f989e5124a130423d4aad9ea219dc34787f10ec217641fd80d30cda2afc1b882a71426238c1318a39155a1f625cacf3b13952ab6313892313922ab44f34abf81a63d444cb84e321521aa43558a01157e2752562c9e52036279a51bc66d146d29d631385a28baf18542eb4a718c5a39924d6c6270c5226b24cbc6270c52265a535c62713d1095e5e78ac504ae301251dd0a91a3225e635589788e7f27bc4dd89c90e7e27aa069c5d907ea034a1d8c45d1fae15e40c38625097a03bc1d84a0f86da09d41774179856a0e9c0bc40d394760a042ea85d90d160a9c1cd8a6b22e20d0455e843308762e1c507853501a529ae51d868b14b50a9e816805d054d296e14085d50bb210dc219843b06822af45e78beb1846096456248318d0a20c251dc5d50c2a28ea529c66d0d261fc43f987ad146e294c3148946931747744c54a53a036256a51dc5d907ea17647af85d51ea21a2c219843b06822af417a8b77128a28ec2718a7114d6296c5378a53172a29d2245c45d1fae189452484b109152e56145825888eb11d4397890b889a093a431c531121508f6793823d10c52e3e1398488971b1aac29d4b8795822f84609825917992e16313916292ff1fec3bc87f10ec225c44bc90c512fd2e0e13b8890970317b42df4b7f9e4e44124d8cf27005d10ae4d8842a96fb175421b843b05ea1cd45bdcf2704722de611e802e91c71b0c4714b778baa176421d82f5156d1e660ed87989357187c30e827f01e23e4a4d4c27305dd24864d48920826718a4099825493530ba44d4428d851a447c879471f8c521c7a17ec05b05f924d631486271355232e4658537126926a617289a8848b091455e897a8e3f0b9438f49af8c52189c4d749458c52189c4a24b758ea631525b9d02d00b20a9a556c30115592dc625e862496df137c73d4a378d962a8451b4b6d87de00e2300c61f187a18021d0c36107420d840f083668b9710cc2e54b6b9eaa15b6424856c921f166c060490d921a18bc4874b69832615ec27284650ae10ace1598b569493037406f863c8db71a9c36d4a378d4e1aa45244a13a3ee0a92507ca3714260dec1bf8a0e96cb188c168861c96c711642bc90db00712d8613f802e96bb3d34423490b8a6a242a2d2c4630b49117e2d3845f09c12d6635791c28d2343bc34845278cce19a468a442b8a4e10ac29645a18b42170a5abc45b0c452cf679b8b36946b106451a4b37a132447401c4b259f26189255ed19d0836187a22fc45f01e505b65f5816d17152a9655285e10bc6307a552cbe50bbe2fc2168c2d104fd1cd639a8abd154a09445e4473597ba1cd45df4b0781f232ca144cbbb162a0a245ea4b0581fe080257fc6131eb12bde200814515952bce04a80911e792b5630a8ad486f30de468648ed91d214c44764aaf8c2a2aba578c22f13bd2bbe1288bfe94ef29dc5034aed820e222a3e5c0f70f9529ee2ba8a7a8db319d436c476f81ee1dba573c0bf15cd08c624d823095c7041c5714ae1820e2b822ccc0ff0b3125f630a90fc89ef18547ad412789ee049a037c1e100dd11662bc84588beb022c4be44f589ea17d2177c2ef0c3d0d5e0328cc481630d5c0584aeb80ce3e92574c4a725011f2e0248e048e73075c3e546618c261ce21b4c4df0cc1088604a822082e705cc1b44ae781963872572c105249d01a60e88068846307441184237849a08da571c4991bcd2b860e891da8e0305cc3804adf8c1e42a256ed0bf104120a6874882895b710641ed4ad985ce349a56bc4150d0a135c2f98e88957313bc0c18f348a8f151c55c4ad59eb6358487e4acf8b0a44f2566c1911f890bf614f82fc957f15d41de4ab989be166c8664ab192ba14c44ac4aaf882a452487f8f5a920b07846b4450387f2017c2814197832e24142b78669179524160cb85708a1f143c4824a23945a14c451149358a6a24d2448c36b112124ee49d82a4955b05fc1a94aa195420c92551c14b000d2a8632e84ec92cb259435d48e589be42f2121cf27048518164728604953328a40a44a8780b6017c0e348d18c222342017c02f0c3d049e0938a30931b182473c48d18c16257a1a7c6110c1623444c642c79ea23cdc30485d307f60fac1fa8659069d090e12182c705492a1606e80f109a12a065fd85be87570eac6e54a7b8b3e171a53cc6090ba529de4e7837b13b908e67938238948316fc2e9434f8d123cdc30485d317f60d3c33583fb1cd234d45e08a3f896e)) (q (ReplayFast.packedGroup 6 0x3022cec57f22ba1674079482f8cd2211a27ec4fd105d20ee43a90fc8fff315430e8623015221423f3cb710c391dce22d80388e7f02cc1ba858704962a9c75e81c304de09cc708812305f63d3c7c3849281b30dbc06c40c18af6294406043e788b60f9c88744cb8996321a39ac4570c3a1bee22b84b11fe914de22d8ada8a6b23b429a853713e503662c3845d1fae41a40c9819701b1197632e87da81d716140c980eb028a293456546d982fe3cd2359cb1f0bce2d1a1d0c2750741197613e88288c771dec6d445559fb2242c2aa460588ba061a2f6c2751cbe240c765838c8b97146c0d38f348b4709d4732863b07410eee2a083ba8b370c242f643bb8b360eea2bec6a70d9515362be854c88bf00c422f45a18af62daa2c4c6c314f514ce35586fa89eb050c27a44f38c2a1812060c0d3018110ae078891c8163024c05843bb8aee1dcc74b4347a05a0a9c5b9802315960cd60c3890308cd0cbe16390a8847b0b942d1421795361012099c373068a0eea069c093012e15ba05ec32f003717641fd83eb01a602f4099837500363cdc32c823d043a211a099c0bd159e17642d083fb07d6006c7a88f370cb20cd410b90f50265085e10b801a866b034c34585a10d8a0f7405e801b1ea21a4c5be894514761f9c431424382be0cd211ec23d0485085e1818bfb16ba176479b83031702085c5bc40bd803602f412bcf3705de176205ec0bd01a6006c345834700362fec2ec80bd054e3cdc2ea804b04ae1a242ba859b09be10aa12ec4f3203609721a3cbfb0bb23cdc02586c50d6a162487a83050b7d095e4d485be817b1a2c06985a10296176405e8f370baa006c2e583ad08420fec1f5843705ea0d1c3e88ecd17f6095c0ce85328b97052c06985a10bb202f479b85d500361a2c1d683fb07d610dc17a834710761f4412b90ab0a65168679b85d907f6006c1f586590baa10cc21b90f50b422c921d6c5d908761752199cb37007219a420c852c81a7006c79b85d901a60bbe1f88930848319b48fc40d386660dcc06982410bb23cdc00d8f51065e0fec1f586590b961cd41778132866709042ec8f3700361974853832f07f60fac32c85cb0b1238241d6868913620cca32ec5d90baa172c32e8371055a393406f8615164919762e5801b0482034c2ec8f51065e0fec1f58f370cb21974099ca39026514ce50888ca82671a2c09985328cbb3b0413e884681a7197406983710bb20cbc35986d907f63cdc00d83eb0cb21cd64d488468db3429c1b88f371f6e00bc13982970b7e06445ac465d81a60dc42ec83fb1e6e006c1f586590cba0a92359c0d306e217641fd8f3700360fac32c8a130cbb09cc42340d38bb2006c19780d305de172c2ec83dd0db21752177cf3707163b0413e896481a717641fd801b07d60cbc0698d6f05de2c92069c0d30bb2175421d84370b96095a177cf370fa1034e2ec83fb1e6e006c1f5824101a638243e8858881a7172c069836b0e7d034e2e5832f0baa17641ee8f5101a600cc11c82ee8b973cdc2ec83eb00360fec3e840d38bb2175421d832f086e3cdc00d8f510b7e172c0698735187a2de22e5c5d907f63cdc1f58659065e2dfc5c042578bb20f747a8825710c61a4a120c32f048217642ea85cb164a10cc29785a08b971b0c2ba85ca84831764120801b08023cdc1f884fa8483006c12083710bb2238c4d48f371501090612086b30d8617642e585d484831974361801b11c6090439f465d8d8617642ea865d0d66172e21b85ca8cbb238c32e873f8baa176419783dd0db33d4459280f1005e30f4177465d91c63d4400d85d907ba1754181832f16fe0bbe36c8a5281a7251451d402da152258a00dd1711ea2006c2ec83dd05de1ffc069873f04d628e432e8d130ce61fc43d6802d1436287450f8531203525961fd83eb0fb51ffe17780d30d1615ec3ff873f0d8a311239fc01b05de17641ee8f510e7d1ffe069801b05de17641ee8f371ea21ffc39fc9a5215219765118a2d144211d434942ef8036034c345873f0cba0bbc4a8473f8e7e19767a880d300361a2c32e89a5215225c2016c62709c5006e06989731ea219dc34785d907ba09ac00d802d12c925ce7a8867700361a3c2ec83dd005a2514854897290c7251443149658fe21d844b285cf12e7264423a898292cb25dc23a89748037006c06983750b0200b433b8f510d1609ac631868f13161fbc617839b0bb217541408341157a25fc4b989650c5a1874624843b170d262e7a8801b01a616046318b8f04d6176479b802d0cee1a3c3f78c2f06ea16044bf897312ca3f94316858b0c3a2944060803b00c238ea00dcf51003600b433b868f0fe619b44a290a91315006e01680d307823cdc2ec801b1ea219dc34787fb0ef2255449e895315b2258a46ec30106a5218e3f987f10f5a28da2e7cf45058b17148e9401b878216041b7819316d229342e7801b058a1fb2177c3750bb20bbc13785d5157a16046318341065e10ec5928d5f156d1ffe2d388dd0af60dd42d283690ffe09bc152473f81a60dd47db8f530af6318c5c785d9159a16fa36ccb25086e10ec6b787348cbb0f044db402da2e21a2c39f83410bb20f742ea8abd0cee034c7a8802d10c61a3c3f887ad0cba14c44ee832f16ee280c13586d9139d197634585d907ba13b432e8a5b1ea2265c68c402d8d160d042ea8abd0bb2) (ReplayFast.packedGroup 6 0x1b7438a807d02262aac0878b15022a2f5c07a80dd01f62d9c0d68bc51c8607ec3b78bbb05020e9c5ea8ef704262f841a48ec303062e6207dc0fb0dbe1bac36e8cbd03de2fc40898aab021e2c5408a8bd701ea036c28384cf17ca1d4c2198be323062fb43ab876f0a251d5e0d281a91732048c80a47538dbe1bac3708aab00ca1124624861b17aa123c3b789a50352159c5cc46e5850a144e30d8bd4899f1b943ab86df0dd607bc5f881131556043c58a811517ae109c26788f50c362f543b78901034a0e94462450782262aac0878b15022a2f9c6c58be5084e107447a8d7517c503ee426842517ca1b74384807d03de2fc40898aab00ca043c58a811517ae03ec24f89a517ce16e42868b8b1b5e12a67f08b9881f71b7465e86e101f62f54176d17f0517186c5f3407d82262aac032810f162a00f4044811517ae036c0ba857302de211c5f58b670242144428685070a262f944d28bed03a201f436e8ae51c4e2f8203ec0650226045407a80d700fa2adc3c783c505be32ea0f7c1131556043c58a803d01ea0bb45f581ef17da0a2c03d83578a1a15ca145c35717ca129c0f78bed022a2f5c15b8113155601940878b15011203d436e828b0f26072c5cc435785da2fac0f7850917d907be1768beb03de04545eb862d02262aac032810f162a12a40e88f9119ce1b84093caab10c215cc288812717c90bb608a8bd7056e044c5558065021e2c5401e808901ea334c36e82ed17da12a40e8879285db0454089810f162a2aac01e8cd30dc201945eb828b1732072c7c884a706862f92145c6df0dd61b740f78be3022a2f5c15b8113155601940878b15007a022407a828b15ca1e4c5f081cd171604a4050846f17ce159c8bc81a3034a1dbc1ae8bd48143028404f8285034a3bfc5ea428b81b6037406b84a709462f945f38f850ace1d4c63341ef822a2f5c15b8113155601940878b15007a022407a841d17ca129c1ab8beb19a61b7436f86e515ca1e4c375875717c207440e581cd17da2e645c588431776367414581ef156e0bb2421c12901ae38043448327143e210a1abc357109b07440e68bed0a1a2e2a1abc41d17ca129c08a8bd7056e044c5558065021e2c5401e808901ea036c7c886e1109a0d5c3878573108e2d9c0af8a7c909b044c555811517ae23542e88ab6908f2aac2b9816f19562d9a248c725020216cc1748200851b1ddc89c420d86de0c0c0c9820d06ce0ddc131828c855b11742624109832609d408442a586ea0ab415280ad10c50ffe05783ff0921116e0ad815d04e63a1c1ff884887fb1964682424b8b0e02cc1ba83fd21163cdc1ba8ebd109a048c22d824b0bb209cc5b6445b9e6e174422d8a2c87fb0ff48a385d48bdb09ac2f645bba14e24ea084c10920cd02c61b88e5f04ea39940c38b5706ca12dc2dd80b08be30dc413a8e65030e12dc52485bb1275157e35390d6877f159c470438b93ba0b9c4ce4287811a37e2093cde5081630742f38be2814b2a1c113408586d63b0413e8303014a262c14386b521960e2c344833b12ee42ac779866b108e2a1c1d98085024e17621d9c05d0bb1029634382871d8209f41818ef321960dac33580a5024e0efc0d883b3228e17621d9c14507650efe7b8814a814b432c1818687077e18744bb91ed07160294855833b0be239a2052d0cb06060efc30e82871d8209f4779836b031621d40e380a5108d0efe760861b12f90a1e14390cb0abe0c0c7b7428786d60e2c8f686af1d8209f41818ef3050e0efc6b786af18862594619822708ce018c7ab862492cb25942ec428786d60e2c86591ed0d5e283c1818ef3033a30b400f803510721a241434a0f9aa60efa018c031146a2cda47bc1e909b91cce314910c8bdb422c1b6860504ea39940c38b571052181c8f98e7f0bda23dc2d18c2d10711a8e35190e10e650a9e13582750bb2283c0ae82a68fc319ec1898a470fc128de308871e945b089411180388fa31f440b14a2380c63c7c8638223018120fe3358c5b025e20fa510c0ff01011ffe035808f093e33b21eac12107aa1e3a37dc5290a4a137c63342418d4e09020cbc19701b1122e2bc83b10915065e1b7857b08ba41a40cb85b70ffd1316311842b1ded12361fa85d9215a1894311861d01be131437d848d00b6401a1d0c36d1cca09d48458b571052181c16b83a08be7105434285f2943f145c28f8c5a9437016c78b85b6901711cc626880a8aab1fc43f787bf185e155207dc0fb091d284e74180bc936f125c235881086b70d6c76a49198e1232f4252891920110b8e02180ff00f50a6e548817102ea0a6a146c2e3051926c67c484668c7b0f64312433784da051c32c8336896312c431e49a98d5e3ca24d2cbe5094a2fb24c8c2c707390aa67378d2f05510ae625a85a88413082415c85fa8e230dd4388498b9e4e3d8c1b0424382023f3a11fc6890cb2090c01c421d847e08722f5c6790bd5260e183909692ff15041f947518c522682038c4d50d52434c6a2807107ba1d424bcc0d902b525de18190f492e718a4306862f12e525d631489739e56443211cc211047124c61f783ff0cb1247623287e7018117e6353897886631a0c2fc833091db05fc4ff43f98a860fe427e464b8b0a05145268a4287f305141fc8a4288b7116c32548e38606397a3a0c6a70e810be68f182f89197479c014486384e6))) (q (q (ReplayFast.packedGroup 6 0x734020807d17d203d448481571b5e0c3c0028b991db20e9403741ff864e04ac70040d597c20354555811100ae0ee40ff821788722faa0ffc0d5155604445eb83a7056a073c0128b150112010403e8be901b6035c2d981ff02e205ac5b38b8b0a3a32ac5f2865900d60f1410b41ff811220d458340d5839e009458a8089008201f45f480f500ca00f40678beb0b6605d40378cd30dba1b8c38487930e560aec1be878b1b423c145cc81a517160d7c719402580fa2fa407a810b021a2aac5eb83a7039e033c5f5802500de000c14540cf8a120ac45f2406f8b6605d46b88cd2808301f45f480f5019e2fac0ff8aab06222c540868bd70b6605d4020806f19a62f8437183a7039e46d2037c311162a01f45f4810d17ae01bc322864917e22fbc30a8de0808303545f181ff155601bc03e8be901ae001401f804116ce2eec2488be50b322e2c28f851707a9124606a8be306222c5408681ff1556033c5f5806f01ea14742108b8b11ea073447d428b82ea01940e78ae5092103560678beb03fe2aac1888b1502ea04345eb80d5051517be24b8be6862307fc555803d019e2fac037807d17d216cc66981750dbe1b8c37386eb0e561eac3c58b9906222f8c378846908da17ba378c07d17d203d406d9003013e130c5b384970ea50c460ff8aab019e2fac01e8cd30dce1eac36f86eb00fa2fa42d9806f01b611cc6eb89b72006210a0ffc0cf17d601bc03e8be901ea036c0858b150b661be45f1847303fe06940d681a916ce2e643ab83110c772f9c2a884970c7640ea0ffc10b162a01f45f486f917c611cc0ff8be5019e2fac2d9806f01ea375c37786f10e561eac26180d11b9e05ac41ec51d17151be60ff856388462f920ffc10b162a02240888bd7019e2fac037807d17d203d437c8be3107a11a42368be707a6158c8df83bf0aa22e640d481cb03fe061408f866b0a3e2e2a0ffc49900d616cc38d87151b2a1c9417081fe907b01f45f48499019e2fac0378ae30f4e1e9467387950dd6371c176c10b162a400c5b380f501b6027c17681a503521544405c31117311be60858b1500fa2fa4239927515c5033e37c80ce8f9b49d426146f982222f5c03e8be90c92110c5f740cf819e2f9437c806e8edb1bb467391808df32aac03e82b117d118ce5cc85efa3822f9a176c0f501b6400c04f88c110850ac6286859917150a2e0858aab17ca03d4021807b0dba01f45f48117997a4602067c50900df01f45f48bed0b6201ba050c64917dd01be5f6806f17ca033c58a8117011201ac03e8be9093603d40e8828b00d233b437a87a30a2633bc2618aab08da11cc0888be717c62f5c32480a117dd0a2e08b807d17d2126c28c8aab02222f5c1588bd505161e9c67382ec851701f45f480f5098611b4145451983a201f45f4849b01ea037c28987a70f9a130c234846d08e62f9c5f18db51f25144e01e807500fa2fa467386e110c2334c2b9816f17d62d9c0909181024f29f45f1411780fa2fa424d80f5022e2f9c1e5846d0df1045e5f8811717ae0444035812703a201f45f4849b01ea037c318863310162f8c28987a70f9a130c2ca84690aa23e4a289cce7244d049e555803d03a22fc4044807d17d2126c07a806919da190436e8ce717de334c5f58437024d033e0378be517da033c5f383cb02162aac03e8be917da14642898be28a33010c4db846b115e1e9a289cbe7079607440868bd700d601f45f4849b01ea144c5ea901f091d144e5f3810d021601f45f485130a320a642e88e688a332aac55b923b1775144e1e5807d17d2126c71c425b8c362fc2067c1d1021a2f5c035807d17d2126c07a86490c8a2fbc5f8861b17aa0ac4247825b19ce033a12dc10d17ae01ac07a8011078e1bd45f18cef0141033e03e8be909361012037c83d17da21340378be7019e2aac0888bd7056e0ac42898bf0819f01bc5f380cf00fa2fa424d80f504b61b7437387c90f56412a1f0c1a91731096e01e807504b501be03e8be9093614643d387a50dc21e043ca86eb00de2f5c0868111162a2aac01e825b90c2334c2f7406f80fa2fa415a82b117c22f5412d8b1500de2f8c21083e10e1f108c555406fa076375c2a88553034a01bc5cc43e191aa217a12dcbd505b201f45f4810b15560f845f788f511f2096c387857317762d9c14c876c87c301f45f4842117c6010c23583c907c1146603e8be901ea130c236846b162a2f8c086851917ad2136041883d962a043406a8bd68bdf15cc2888bea8a4301943d387a30dc201a4001807a81ab01f45f486450c922fc45f785ef1491020e03e8be917da126c07a808901062e2c03381db01a9146632484cf88422fba11fc42117c5020e5f681d1011201f45f4849b01ea020c06ac79301aa1e8c2a884c308d211b4267408380fa035c0328aab022210bc216842301062fac2e1883d10b605c45e19121081e148428c8b6718b608fc68b484396ce1d4e3ab8be68a0f04443248bd6899f14ac5f341ef835a32d4806411780fa19145f4410f8c8a2f5a050c61b17aa17447648bba80fb03d40878113162a2aac01e807d014201ea07dc5d11775028636f86eb0dba34040f78bf102262aac0878b15007a04545eb80f501f6033c0e881cf039607345f68be117322e2c08b8e33243a04a48bc834917aa02845f38ecf08de2eec4218be281f71b8c39586df0dd6) (ReplayFast.packedGroup 6 0x45fc2058be7059a2a92041c5d111e901f60908a7c8083045c3be4025800200945558041171605946a58b6680e70004629404788e612b2020c025155600040208bef088601ca020c041004a2aac03e8047087e2fa203ec02515560004039cbeb02e21f7c5b34047820e077c28884390a1a2f945f18bed134a46042d88ce70f4e19242618bd70c8211ac5f888b117cd01060128aab00822d9c0b88beb08722f8c5cc8b67034e14345f6843f085a2fa44d281070b6207fc6568b148083009455580010fbd009603a817517d6009470b8572804b01d40ba8beb06ae2fb40e8816f16ce15cc09080ff00ca00043348667004a2c54044803d008e0c9c181830517c229f45f1851117ca269403e80411732024c0d18e3303be30540d2845f108a01cc3c78be905124082020cbed03a203fc020407d855e1b3a039c08904fe186c1408bf1013a0b0c3684047804a2c5403a817517d60d5c5f681d102de2d9c2b9812101fe211c6d88e310a2203b45cc8be5134a01060d4812717c200f40448065000237943c48ce70dd633b404e82b505020bdc5eb40258cce01d40ba8beb06ae2fb40e8816f16ce15cc09080ff00ca000402c802503ca077c5cc8511008202dc6368e83153101064d28be501162f8402c8091034a010410d8039078a10146738ced056a2f5c1f38f0680832f945ea8cb92496005480f402580b202441ab85730242211c1938303060a0ff42888be11f02051c0a683c517ca26945cc84f501161014673924b19da2f54161825a8003035c06d80410cce000458a810b1556011c0d2802502de211c5b38059066d00960008b1502162aac032810d17ae00945f681d100fa2fa42d880730936010407a80db01462f54041828105322adc51081790dba1b8c5f0872b06b608045cc82e11191028e03281d10b62126c47f848f0e561b8410082e91441020e0008b1502162aac032810d17ae00945f681d100fa2fa42d8849b0082199c33480f501ba086c13f8a3d06b22e645f0808b074e46e2023c001162a04345eb810b155601f45f480f5008e1ca4370864917de020c1718b9301f62f8a041c04100022c540858aab021a2f5c03e8be9004a2fb424d81d1008e1cac47f8bd50436035409580db01ba05bc4238b670606016413f80a7028d011e0008b1501aa04345eb810b004a2fb40e8807d17d216c402080f501b62b840fe83a717c20c9c4234001804a2fb403e8be90b62126c07a80890106130c3d287a30f521bac395811115c2027c0008047007a01a45dd8aab1b2e2f5c16d80a2822304445b3807301b606940d4880a810701f45f4847301062f8a088c07d17d200945f685b1093603d402281ad03fe2f8c0418d23013d020e039807d17d2037c234846d1f262f9a039c55102a201cc5cc808303522c52041c025008215440398b5b173205440d281a716ce0494563407382a2069403e8be9004a2fb424d804101b604bc416819b17c20d7c18181dd17aa01cc58a810b021a2aac5eb88ff0b620e9c3958847160901ce0208151034a20b45f0812f01b6066c1af82bb17aa00945f681dd00fa2fa424d80f500e62f5c0888aab0b620194041924b0a262f92039c04102a2069409780db03360d7c5ea808d105a2f8415d802517da077416c828502d62aac0d68b6700a601ca0b5c07d17d200945f6849b0082199c33480f500ea019401e925d057e337455b8be708e620fc5f1415182da2c5403e8be9004a2fb424d804101ea036c2d881d103de2f840a88b8b03fe2f8c2c987d30e5a07f42b9816b042d07fe2398d231bad07be0128bed03a201f45f485b102da2c5407a81ef03fa2b841d38bd702222aac2b9917b17d6144428c8be483df00945f681d100fa2fa42d88089093603d4392872d0f921eac2ca84c30d6e11b45f88be70c360aec041879303b301ac5f2416d80fa2fa40128bed0936010406d810d17ae16c40e880d502a22f841d38ae10e4a1f242c9415182560c9c0b140d580fa2fa40128bed0b62042c55580f5171615cc2cb87290e4a1b8448c82e301aa08fc5f24119823e2e2a02bc45317310096020807d17d2015c5f1802502322aac52586dd0dc61b9c65e87090e561eac8c08be50a1214745f58b8b051636bc5f08b9903b204bc2d98da1136e06948388be68233009402b8be300fa2fa407a8111021604645eb8b1517ca142428e8beb171616cc0e681ef16ce014c0a886ed0dde33543db872b1b5e14e42cb8b9909d2069483e41518082199c03e8be91bae38b40d281a9050a2e645ea85c902a10096012811917ca142428e8beb02d62e2a08cc05717c6042c58a804900fa2fa423991810f121e5437582ec804b015c5f1804100fa2fa4555811917ca12642b9812b0a1a38045f58327204e2f840128b148233142428e816c80af01f45f4805701a2126424b8be517ce1084284851d17de2fac5c581ff155605b408c41ff80fa141c5f44119955601f45f485b301aa1b7437187090e56055c6d78da1023224cc5cc40d5955621845108b15021a23d202bc07d17d2015c5f58439019e2aaa02bc0d500ae2aac0ba81fe80af14bc02086670cd2035c02b82b10a520f44303865919290ac602086670cd20c9c095851d225107fe06a804115560ac40ff8b8a856301f45f485b306ee03d45368a6f039a0a2c3898cd518ba1eac39486e3098608045c28a208517)) (q (ReplayFast.packedGroup 6 0x335448c8daf09522fb207dc00500fe00a424080f91629033e43080f71c0501fe002812b005301f45f18005005200045f3807f02421f7c55580cf17d610f407d814900b2017c08b8b1481f701f45f1800100fe1f7c555804317ce00940d280fb162a218407b846f1c0503ee03f80cf17d614345f68be7000a10945f2849f087a2fbc00087df155601f45f18025037606c45cc856f01fe154c5ec860d11ad033e07d8b15005201fc0a980cf000201fc3ef807d0a5e11245558be3034a252c28e8bec82a7048456340fb800201fc3ef807d15562f8c5f383c9004a03dc2378fce819f000403f87df15562f9c0028025084e2f940678be7000a109c5f2849f00fa2f8c000807f0fbe2aac0218065011e024407d81a503622e6407f8cd31296072c36e8bed0f2612bc0f38137855e03ca07dc0590052314403fcbe700fa2f8c002807f087a109c2208beb17ca2aac021823b22fd01fe5c58be700fa2f8c07d8beb00fe0164029805f162a2aac08bc9151ae903ee03e8be3000a009421f842515562f9424f80fb22fe0f0c58a878d11ea245462e813719e101fe5c58be700fa2f8c002802500fe10a45f2917f0f121e343758c5d1b5e2e6408b81a503622c5402480f92001045e012800508522f948bf878d18ba36bc5cc802920f901fe5c58be700fa2f8c01480251556010c08b807f0dba1c246d7816480ff2aac012807f10c223d448a8cf11629045e03e8be3008600940d287cb162a06c45cc8dd319a501f60028025086a10745558be500fa2e2c08b8be701f645fc58a878d1012317409bc1b10221045e5558be5022e04aa067c0fb162901f601480ce800b2fa403e8beb0b660012067c06102420532002c0cf17c601f45f58be9004a00040838005084610ec3ef8be517de2e2c24c880d039a0abc07a872515a219241d2904117ad03d665e8709080a005467b400597d2033c5f1806100fa2fac555800501ea04dc58a40f5820e00041788469090a2f9c24b84c30f4e1e94370879519a600260048450800b2aac5f4800517da033c5f1807d17d600940d2803d162a06c45cc81cb1b9e1ca466a80f502d900f60838025007a218436f86e30dd61cac04f8ee50f1611a431940f5834a2aac0028bed00fa2fac5f4802503622e640e58dcf0e5614747d58be4800b00a40028b8b0242033c07a406f8b5a00940e8917b187e1ca439587b71f5614fc5f28611099d001603781a517d201f45f580cf17c600940ed8153155605bc3848cf7000a05820a9c07d02a6162c067815917c505be012816f033a133c5f2419d820616b436e87b30102184429f416f8206076c6308919209d01be5f4849b00fa2fac2d6858b019e2f8c0308029004a041c0e8806f1716019c420907d0a4a2e642108423035236ba0acc4230a4904de014802520fa0f84466406f83a22fa4083849b00fa2fac2d680cf17c6009400087df1556019409b84c308d2393458a8089007a218403786dd074a05bc034413783a2041c01287a70f521484370872b10c202045c98b05162a0b745dd8cf117ad033e03e8beb17d20094000813717da16b424d815917161f7c5558a4b12961b9c0d287ab019e20420acc1d1020e126c2d6802503ca08c42c9855102b22e6408f8daf0ed61c4c0d287ab019e130a0acc0250246085c067819d098607843d38aeb17c233541c18158842f06940d881ff1629079608380250f9e1f4c3d4872d0986085c2cb413787ba01f4000813717161f7c8f8413797d201f45f585b3020e04dc06781e51732048c0f190710c7606720f2cbe9047e2aac03e8beb0b6600a40128daf03ca1c4c5f287bb085e105429f834f17dd04de0e68be900fa2fac01281a51b9e1c9c3758dd7162a06c409b8b98847f07345f4807d17d616cc08380250002010c525806f0dc61b9c1d2872b0f56165c0d280cf1022236424e82e917e21c345eb4217834a033a0f7cbef08062aac0128ce70dc2218403d8081162a002447a8915080e2a941658d1e80fb2fa4000807d024d07963aa918080fb01f40ba40cf800211a423982f1162901f6012807d17c6292c371872b020e06947038b1503622e640e581fd0b62033c5f6407d83ca01f45c541e5883e2f9421c8599155506a6555802519aa317467686e3055e21840408b1511ea05e668f891482eb00a40a5416f855e0b8417d8bd682d726946f24165a0fa2e6208bc025090e11f458a80fb17cd00a60b2854317d600a45f484e9004a045c5f2816b02de1cea0b5c0290a86059408b8be51bd22fac5f484e9004a00041788b1502d62f8c0b7c43b15563eac3dc85b30a7105b66d78b8a82d7460402484731195045e6f48be909d20094000842f08422aac5f18ea50e76010c525852b05e21b7c5f386630efe045a0b2c543005237a41fb8beb17d200945f18ea5088a14ac5f3846b0b66241a093cd4b155500a6093802917ce2f8c1e484e9004a2f1c0dd8b15009211bc1ef877d0f0a32f4373917f10c22f940a8c429155500a6014812b800204aa093c0290002049c095c4ab09a1049e0148001083a2f9427c8beb09d22f9c0938bed095e1342093c3cb004a0ed2092d1ef0a7900a601483f2822f0f241ef41119b5e2e62014c46909d213e45f1843f00522aaa07dc3cb093e38e4430402981fe010c012842500f62f9436f877f005103d65188be281ab15040a540a397ca) (q (ReplayFast.packedGroup 6 0x28a00dc00102562fa45f584851c9a069400d857b09061c2c5f6806f0c3e2aac69b83ac8037000402e848507a61a9427b812b17d22fac04b8e4d004a05245f685ad0936052c3858bf10c3e34dc00d890c82972fb40048b67004a15442d38a510f321f445c541498002121478f83d31c9a00241df8282825712142558c49086617542688a1b1445028e5f284850002393478f800916ce009421c8431086e2aac5f48bef007e040c24c914900f600ec36e8cbd0b32028c5c5850d14a100f620f843908622f945558be90b322e2c2868bed00122d9c0d685b10079049e85592050345048e8068b8a822f045c21f8aaa822f045c5f2800916ce03fc09186dd0dc632f43958127034a06b458a8c8d1012159c0b58be2824f12ac00084d1004a16ac2dc81fd03a22fb2091c0ff00122d9c01f802500f5045e0048b67004a10fc555803f01fe2a4c5f2843f155603fc0048b67007e2e640d38025086201ec5f186dd0dc232f4384811b1b5e37945c581e7134903460048b67034e04740128beb022e37040688aaa8237000442284ab00122d9c38c818302362f5c28082c90695046e0e58001108a046401280d517c20b3c30f4119804a0b2c16b8bd701aa2f8208bc00916ce072c23f8be901fe05cc5f18c490223154422940fb839600245b3811d171603ec55580ff023605cc38c8be3030a154462440fb80122e2c5b3811d004a10d45f18dc11ba21bfa06ac1051ac5020e2d58089094a01ac0048b67004a00040e880f9035a370c0fe82af0e52211466a81df20162e2a040c00916ce011404484a500d616ac012811d03ae06ac07c878b1bc6370c3938281055e1c5c0c281830aa20d24132838709fe2f5203fc00916ce047425280250e7215446248be300eb460c8858dc080e746145c5404f9e6e0004324864117ae07245f8404380122d9c01281e703c62e2c5cc81a70b2d00665258d4f136d00260048019000a221c0a540298086334a004c00917d210d4555801910122c54030802510c21b7437187090f7200a4274814f0242048c0888b8a805300a45f580050b56009429c400980122f9400c80250002013c3d386e102f62f9c0398b1510c2049a039c48505e1013e0048be500522fac24c84bf000a16ac012804f1556040c03984c3162a11a443086e308961ee42e880bd0a7d013e0008d4a80131c3c004841d17d100260048b15009e001403a846908da2f9c04b84b30a5601fc5f88641099d01fe25f800108422fbc3248bd7059603cc2c48d3e80eb009443086e70f561b8c39580f7003200142d584c30936125c5f68be720e21e2c5cc40098032009400082f1101212142348be917ce125c2118aab020601cc3d387a50dc21e54004807a809f006400285ab000204840918b8b1732019c04581d3009e2c54178880900b22fa2039c01910122fa400082f1000a16ac081807c80b312145f38497004a108c2108aab17de040c03e87a70f461b843c98081055e05e4326404f82422e2c0918b99004a108c54b8aaa8053001406a8019800a16ac01281a500522c5402c81b11732072c03a8be300322fa408381fd0e521b8452580731555006603a8be300522c540d88b99039600140d285ab004a0064555804301fe2a4c0fe4019885200145f284c900ea2f8c1e3806b00522c540d88b990396022c0dc8059034a001400080b900fe0a7c78085b717762f545f6804f040e460c3c480190fbe046203fc5ab004a2f5c08281fd0e52339c8c1807e80eb00a458a81b11732072c0d2800500ea1074041809f886a2aaa041c5ab004a03fc0fe87290e561b840418b931775020e6c98487142a0a6450d8bd717aa269447f407580522c540d88b990396022c0d280050b5600945f4810703fa1ca439686e10f5601d45f2806b0932370c0418aab14422e4c03e82df17760bf45eb408397d201d45f28499000a16ac01281a5020e000408b40758e1e00a458a81b11732072c00285ab004a06945f4810703fa1cb43d587290dc201d45108b93177601f417e808280fb11a424285ef098500a600281a50b5600a45f1807d1556027c5f4803d81ee0094430803d0dc62fb43958a88813f027c5cc81b300fa2aac00280fb0b7a2faa07dc09301ee06942d580250002218436f86e30dd61cac0fe917b039e2fb45f084af0bee0edc5ea876f17ad027e03e809f155501f607d8be9000a00a45f1807d000206942d5802508462f9424c811781ea1f7c5c540f5839a165c07a872481f700a4068c43517c501f607e8049886a2fa2014c0f9034a00142d5802917d601f45c58049087e10b45f48be5093207fa024c1a50b56009455580490b2d01f60148beb000a06942d58025000214345f687df155607440fe80498e521b844304029800200a45c5804900fa2e6404fc0050b56009443086e30e561e2a024c029171606940028001036601242398be90fbe2aac4a5807f8b6e2fb2024c049004a0004067807d8fbe2aaa014c0050a5e08d402481a5004a01f43c686ef0052375c04f8be517d211a42378be70a56154403f8b9903a6081203fc1a51f0a2fb44a5815080fb069400285ab004a1cac2cb4029878e01242d58025230210148bf8be901a2129c5f38bf11bc60a0443586e517ad00160128001000a01f45f1802902ea069403f846909022c5402480cf155610a43ef8be5171603ec04f86ed0dd2) (ReplayFast.packedGroup 6 0xb0c12d82ba80f312641e3806b020e01346b2407580ae013c023848117d212640838035012e009400081e301e60abc2868b8b039a07aa02bc04709022fa400d8be30932041c2348bed0b621f32027c04709022fa424c810708d200245b38025096a11545f6804f03a216c40fe84c3034a069c3d18b99123242ac5c54047808e2fa400d8be3006a00245b380570a1214345f28b8b09323794037cc5f2019015e0238be9020e006c5f1802517da07442d8804f03fa069471a8aab1496010436e404f80821c92023c035084a045a020c01b17c600d465e87092302011c5f2403d802a109401a401b806a006c01e8b14806b013c020803508462f8a01ac075034a01041eb84b3006a2e6402b8bed03ae00245b3811d00de2c545f580251b821bfc38a81850aa2119c240838517d101d60378b15009e014402b8bed006a2e645f5800916ce009400080b7090212145f48be30b5a13ac29c800916ce047401287b51942069c6e0404180de2c54027805117d600245b3800117ca01d405b8469090212145f4804117c501d602b8bed17d62f940048b67006a2e6408e806f162a00940d2807500362f8a027c05717da00d45cc806f162a2fac22680011556013c040810117d22f5c255848106860bf45f28079034a47a403f407980122d9c0128809017a2f8c27581252305015e0048b67006a2e6408e806f162a2fac02b8481090a2fa45f180791556040c0d3870080f3015c0378b15090a2f8c2408be908d22fac0048b6700f201045f2407980ae01bc58a848500f210bc2ed407980ae01bc58a8079016612045f48cf1085e02845eb407980122d9c5f5806f162a015c2428be309d601342408be908d200d45cc811d004a000403c80b5034a3704383878507c901e60048b6717d613ac026802500a22aac52586df0efe0f9202bc00916ce12d401a8b9900de2c5402b802300a2119c0888aaa80af015c5f1806f162a000405b81a500122d9c5f58035173204740128dc10e06072c1c28be900f2079c07d405780de006c58a404180823ed201ac06f162a025c000805717da12d42b381e301e600d40d29071033e007c09780b51cbe10247b34035806a2fa45f5806f162a015c5f684b50ace3e545f1800916ce13ac0268083171616cc576408380ae2fb42b384b5012e000409481a31c020c0c1ca8d0480d31e043d38ae280af00d45f4806f162a2fac226800916ce00942d6808101460744041810703fa1ca43928cd50f6e059c5c581df025201a45f18485013212cc0ec80568133025c000809901e501a608385ad004a07440fe87290f6e1c0c3928097089a00245b3800108f2002c0068057026e01a2051c06f162a113401a8be901022fac2d6849b00122d9c0d28e3508d212145f1804d09d6028c26187a70f020f92051c035020e2fa2040caab0206013a01ac06f162a11340008481006a2fb404081a51c6a028a040c0810ad200040378b15006a2fb42408beb018a3d1c71a88091556252c5f140c5810215840048e97000201bc58a803517da12042558beb089a2d9c42280c51c6a02dc05d8809218e2aac027801f17c602f4080819b09d624dc5eb836d1c423c52062c081000201bc58a803517da12045f58097089a29440e880830132028e55580ff009d0266157805118d600e4140826f040623f45ea8269226a0462041c5af00122d9c01283c507a60f5c5f18be509d60312040c00100de2c5401a8bed090212ac5f5800916ce00947ca852b08ce2f8c5f283c5127100d6240856703c60efc6468035004606d42c180b91cca16dc683406f97d600245b380010132011407c81ad00de00545f680811732159c0f18c49108a2f8c27580831716222c2d58fe08107159c8bc812703460dbc71d8a84810301bc5f6800916ce06b400a8beb023a072c07d81e700f21c0c23c80d117c61c9c6248717156501e6394811a80df1134037800916ce2fac01280f903a206b42d7801503fa10d43948be319ce460c039c42917c901be55580f7009f2fac5f3800916ce2aac01f8065004a01bc5f485ad00f61b7437187b900ae013c04040578f9232f424d85ad17ce009425984b717ca2fc432092270bca18bc55d853f0c621a3c2c883cd119231e2027cbeb00de2fa42d68aab093600940048b67007e01ec37387ab098611a47c9855115562fac5f4800916ce009401f807b0dba1c240b38b8b00ae1f2465e85ad0936013c5f2844b0c122aec20585930b220f3c0ee85ea809f013c267405780122d9c0ef805680df2aac00084ab00de13440048b67007e00942348481162a06b4067406f899216ac5f5800916ce2aac01f802500de01e436e86e30e121f243dc8167171601cc040cedb17c501ce2d58aab189215442c5809700122d9c01f8025000210cc5f7841d17ca2694574859317e207746d28be080df2aac037843311ea245420e82fd17ca2c540418081173101be2d58beb00122d9c01f802517c613ac8d94015804a00540398aab10060a04037806301462f5c1428d3517a9028e000915e80df0a0404c800100de3bec144407397d2005421d8bef0c922f5c6cb85d4808f14240398bec802b2fa45f180251c0e2aac0048b67002a2fac023842d17c9011e3b68dd6802b375c376870301fa13ac6e08015008d01ce0048b67004a1444039406f95562eec0128bd7156e34c200dc01b083e))))) (q (q (q (ReplayFast.packedGroup 6 0x111418c83f507d6002487a863c802b002c2a5844b09ee26cc22483f5150a12c43408013214a137c150401388920fd422584af09a2035c37d85bf0a2e316c2ea400b8a96316435786810016004c40f8e6b1c62002c00986810a96207c632831921e9004e20884150ba6247c592400b8baa145420786810a96319462c86b10d82174c004c3fb0cd641ec19f8af30cb10006005802917d216c4083801b17ce12840048b67004a004c5f2800117c601341e4846b0032130c55587a7085a1e0475b8bea8003004c5f28029002a2c540058be90b62074400d8be7011e00245b38001083e108c5f58aab00ca00f402c8034802700a400a8b1500162fa42d8810703a2006c5f3802500020f2c0208be3007e2fac55d878d19ce1cac3d380131b9d010600d8be70796002c0148be90b62041c250846b09861e9c6738aba807f00a400a8b1500162fa42d8810703a200940008439086e07bc39487a7002607f201ac1a51c9900a600581d100362f9c0048b67004a00d45f1804d007e00a421f842515562f9407f807b0dc21ffa014cbeb00362f9c047803517c6002c25081d1007e00a4555800916ce13ac1e4802508520ed45f2403f818600fc555800916ce00d45f1804d00362f9c00584a1004a01ec36e86e3197a1ee46f28be5084a2fac2d78eda807f006c5f3803517c60f24005800916ce0094214843f17ca24e45f54035806a10c45f54035806a002c0e8800916ce16bc04f803d807e334c67c8da0806b00245b381a5035a202458a400b80362f9c0048b6717da00d45f5800b093e2f9401e8aab007e334c36e87090a3a048a01ec01b17ce002c24f8be5092e013a005c00b17e200f45f081cf006a2fac5f6801b17ce023c0048b6700020104555803f01fe334c02486df0dc60ad415d86eb0e562f5c42880450086078c58a85b317320a5c5f481a702e6364c5f1404180162fc401e8be1006a2fac5f6801b17ce00245b38001008e014402082bb10a2078c5cc811d034e015c21a8be3079211e41f187850e0d015e0048b6717da002c5f88001007a2f84023805100820aec42881e31732069c08e81e71716073c01a8beb004a2fa42d9838501ea158c5f1405197da01ac5f280671079011e5f68009020e03e40828be9162a2f5c04880770882078c70a838880832fb40058bf1097a00f45f081cf006a2fac00d8be7011e00245b38025000233b437a87930f021bac3928045162a02440288041034a069c05b8b9908d2078c07982cb17ae0e9c10085b317d210a421a8be51f6a2f8a020c1cf00362f9c04787930e4a33b43c080251b9e2fa421a804117c501160e7800916ce00940d680151c8603540fd828117ae0e94435400b807a2f840e7803517d6006c5f3808f00122d9c161800b17c6011c58a804501f2005404f804980ca0122023c03d17c20b0c0e7803517d6006c5f3808f00122d9c0238aab00ca00fc07f8049992e334a023c00b17c600f45f082c3006a2fac2118be500d601240e7801b17ce023c0128001020e16cc6038dc30f56004e0d2807d1c99002e01e8be10586073c01a8beb00362f9c047800916ce13ac0148aab0026019c005806b17162f94023846b009f10a45f4404780362f9c1e4800916ce013401283df0efa1e0c3bd8705089e05042a881a5034e42ac5cc401380362f9c047803517d600f45f081cf058600a45558013020e2fa42208bef00821df465e8c0900e5010600d8be7079200241f18b668027006c5f3808f039e0b0c0148aab079200245b384eb009a009467686f51ca61c0c3c08cef0e4a0f7c234846f162a014471a8c6b034a0a0406a8dc117ae004c7808bd117a900a603280ff192e00a201ec03517d62fb400d8be700122d9c00081e9007a12bc26e8bd500822f8c02684eb0792011c555806501fe00a436e86df0dc21dec3bf83df08de2c54048840917e20a1c83a81cb039a15445cc8b8b034604a41ca8e00808f00245b3803517d601045f184eb17da006c5f380250002011c5f88c5708122c54049846f1bbe04745cc404780122d9c0208be3009a2fb40f48001007a12bc26e8bd500362f9c15e8047076e024c0488b99037a284458a881d08de1cc2023c44117ae190c5f74041807a027c07f800916ce00fc5f681e9000200f425784dd17aa00d45f58cd30dbe1bac0208b15035a02743b7828117ae0b2471440418dbe328436e8d0100122d9c01f81e9000212bc26e8bd5004a02446c9880908120a040d28bf117a2004c09f403d806a2fac5f6801b17ce00245b3802500022fa400a81070b662c54048840917e200f4555803f0032334c5f186dd0dce191402e8d010f562f5c03e80b91e020bf41408bd51776081c5e8403d802a2c5401a8beb17d22fb400d8be700122d9c01e8be5008e2f8c23580690081011e5f4800117da005458a809108122fc4320843b17dd01062358fb4807b0004048840917e207a425c80f30592043a01ac03517d900560048b67035a005201ac50917ca006c5f3800916ce14348bf806f1715006e01e8041162a00245b381ad002a006c5f1804d006a009408b8469087e033c555403d80822c540048b67035a00f2020c04709022fa40278bed0b62126c0838469008236a2027c04f17ca142401a404f80122d9c03a8b990396022c02b804f008e12045f4846900362f8c04b800100f20abc07981e917c2) (ReplayFast.packedGroup 6 0xe5a08cce171d19045e1fd83eb0cb2105430a88ad166d044e1c6836282231b0434086190d3d043e34b89d080db0e0403641058d4e25ca081c61f005e29242dd410196ae20a4482861e81ff092c22d40fd858e1a3a07dc2e914e903e61c090fa81a315d406840799e6e01e207bc58707fd03d620d873681d70dbc07540f18d0a0cca06ac0e317050346799890e819f189c11e40c58c5611ea061c31716fd02de3148e66816b150c56b40b189e6175a018d14900d620c459b83030061024e18180470645020e33980a080c70b1c6894015816a281c05889c10cf6005400c80931406020c7598063102e1f0c1b88e6504ea061c316844d0d761ae41bb858b1cbe0d940bb856113f6395c4f98e310a8a237a05aca070162270433d8063102e1d944e78381058a1aea058c0150126280c35080828127024c0048a048127018c3fb867520c5018e4ae8093139e002450280831406018c4e08e6d140d024e0048a050106280c305801500c6270433b87dd00323994135862d12ba08bc209867d0fde197c3ac831306ee02c42f84083940a018c4e080191112257430891d10fe21d8404180919cca0a9c0c385ed008e1c2c7ab4083940e273c2e789c080c7281400a801923da018c0498a0280c70b1c00c85dd0cea024200aca070106270433d8063139e28bc53b89dd016a00641408885016e30a4131861f0c5a00544c487f50fc1020e50380c313d2189c041806314ee02dc50389cf0d56030c4ee89e90c4e033c5fa865705fe196c062824f1001033e0318a77140e273c06189dd13d2189c131895d0c3e0ba4037862d0ca63efa062c44d016a280c343806314ee281c4e786ab0186033c49489e90c4e277433584d3018a18b430f826301a227ec26c89f30cde458c4ae40d182fe32dc74940c580c629dc4e780cf125202d450180c501e203bc2318639073e067c4fd817f17590316061863680c7030c05a8a0313d2189c00c836d1cca061c13a8903140e18b40318241140a19fc062830321aa433c1ec40c5816a280c00c8e650c5a277406189e90c4e033c503806304822814353818706da22244e085a3018a0c2c40991cd13e60d1c30990b11459018e50389dd06fe018a067c0cf13e619bc06189e90c4e277400c826b12ba273c0378a06819f02d48b68a02818b29c485a40c3816a42b450140b793ba1d843bb8d0d12b902d605a860d12b9005685a88130ec2295c0eb8c29102a1d6c1bf801522ea0c5408281f5023e08243a187450b1e335438d818503e233da05ac5dd13ba00641408885140e19e405b8a0517421fc43f787fb0ec230bc3ac8779016a270485a906f0c5a18d406189cf1a4e30a48ba81d1020a0822061ce65003102d62ee80b7140a2e843f78c2f016902de50389dd016e3fbc77e806380c6270205bca071d5227cc617866f0d4e18642e983f50da627a205aca071dfa018e00c837711c629da00cc0b713ba02d45018a070c5e0e2c33c8fbf14ee1a9c0318a05133a257417a860d003102de0318f5d140902d605a89dd140e1a9c0318a050cfe267430985d30baa21bc1ee821f215a0fdc4f489f30c5619bc75187d9013e1d2c4098929184a098c311861f1f2618b485a89c1177225741068a76816b018c502867f0d8202d419e86130baa1a7c330907b0a0902d60318aff1409028e35486f281431a3c3f887f70e921b5404ecc250b8a25aa031c063140619d44ce8a070c5e182c38f895c80c73d5c03183f513d1018e23480bd00c617444ce862b013a281a04fc22d155208ca04ec95d044e08447ad8adf140502661f58f568127024c444862713d2422c04c83ef0a6d026632c8bfb167a28b410e4093858e281c68980930fe102464e7868f0fe21d8404889cf1112189c4f480490496422c2458223125227ec5ae817f05fe19641a9826316ad024e4e780918cda3cea041c32f1409020626b83f880ff03c4233407d8d521ab43b486bd22623a4c2c7820f0bf501ee35886af05f101e602382a680ef18bc30590de80eb1acc5aa407385a226aa037c2e923c1005e00488d3002e239c31388f30d4e41fc4784017802e002630c8008802f23c423488e700de42b4477867500e61a343fb86d511a6012400b824b11b618a43998eef0c5a12fc850861e802f239c1fa8073215a23bc024821f11a6056c6f4866d11d61aa4473806f0cea1a343f988c70de6236c3fb87dd0e7a1fc43df87ad0fde20ac41388e904ba1354277804d0272173400b86c7078e0f242f48e570c5a05fc732813a802f19b400b820b04c2090c12f4073a15a23bc2978de90a6a132447990af0b16170a037c60b215a23ba035d0930ba901a631586ca80cf30cc69a905480cb30cc233405995de2b0202bc6892259014613b90d8809f2a745514049a11a02f2023c187044608940cc8465007101161ee8a788087162c060404189aa155201fc997215100d62668c8680370b1c00d402995862b22012c6091d5d006e4c88d130ff61de431f40198502186453985d512ea394431682210c3d00561bf8fbe80270b9c172895480172fec52040098a96316463286810d82002c004918b02be0cfa004c00b0d02152c63289b3001225ec2ea82d50892004c2df852506423cc2004c00b13661a042a5801500121bec19585d28013152c632868118b2002c00a84f70d621b042ea805518a6036c06f811302c6)) (q (ReplayFast.packedGroup 6 0xd84002831b063a0044096894d15ea2014595876b16521a6c34e8c43136214ac7cb80748023000c03e80111866247c08e401180a60dbc1818361000601f4002831b06ce063c34180870b3600447c480388023014c1b7830300fa1a0c1d9894d223628fc4d8400586060dbc0478089011a2fdc591880517fa00441d9808d011e2fdc044800516450046046808f17ee0224591805b000b0014008801480fb014c053868300f9029e0298003032e21cc04380ad014e27cc4618869113e19bc4d682e70abd029e0538864815b064c5b4836f09b203ac32585a70fd9029e0478089011a02dc3a687a108ee21da03ec30306de021c2bd819306ce09f419c884e80a7000c439807d1136022c0468053139e3a4c3b0828d10b9014e44d805303f220ca04ac08d0e9202da029c37b00a501f6434886703f22092029c08b011a0d443b2874b011202da008c5b117f100162408e9a8007014c03e80110bea0224047808d164e09ac0018b411d0217da001c08f0022022403e809516a6092c001826b000a2d3c52e8a5f0d6e230c45b81470da50256029800304d601f400885f503460014047808912ce2d0404a854b0a49025604780890bea068c57c808d164e17fc05f80cd011e02242ee85fd17122c62029c00304d601f400885f501de160c0988ed51bb10046008807d000a20841358003049604fa008c68104d6000c30d80111cde014c76a8bbd0cd5014e002807d0116022404a4011800a09ac30d807d06ea022c04480110b0e452c029809596122c3458086b71135014e1ba903511fa01f40438189203a00e402f873e8023001413580030a5604fc03e8adc800b000c03e8681000a03bc0f181e70bea21e42a581ec800b000c135807d05721a042fa8ed50aca19aa001c109049615ec03e83750386023c002807d011206340468b271cde2d041ba8873074e0644754807d011e02240028b391f6e1a5400140059fc20012001c4df0af60dd40e3808f011215ac597874f1506023c0448087011a2c9c13784e104e6137c2bd83750502000c008878f0e222c4408a8b4b00a62a7c12c8b1880a702fc04780890bba19ac186830f046e2ce418b8b188023008c56d891c800700440068003019a021c047808900c200e43f383d10bba2d14206878d0f223174373815715f214346698b4c800b0644754857b00fa021c002836904de0252002c57b06ea01f40c682a903223aa404a8273119e15ec2d28c150c6e119404381910072137c06e8c45031a017c0298123061a045405385dd0a4e02248198329000a29fc587824d15cd029e0448b7b014e40cc59f800514fe2cec587824d0b622172053d1fb0d360cc204ac37505563b8c0e3407d81660a0405f80c70192032c045808f011a0254053826b015a22ac45a88bd139e189c749807d0ece195473140ad8116023c044808d028e1e6c23b8149114d029e045808f118622fc45b8e5b1d521e6c73088ba812b049c2bd8095015a029c059808b011a0424439813b02822e745d48299052e0b3c8a782a48283021c045808d098222dc4508e930ed2206c77e888d0b4e185c41d413b816604ec26088b706f6228209dc3750116023c0468bb1173a0a5c30d8fb717462edc3218ba70d322ed2056c8570ee1025609380ad016622d431381090af6230c04a86a71156021c045808d139e3a4c3b4881b0a462234232813b0b4221242c58839130e227a09dc08b011a09cc53286ac812b22ac043808b011e299c2b8856f09ce13942c580950d7a273a093c1270276063405380ad0c3a188c1398851018104ee09381b101660a040d2808b011e0224046813b034605040a3879b08ee229c45b8149914222cc2e08e92828f022c0468cf3028e22a445f8e931145051e67987bd0116023c0468e770ab639d44524141817e000c06380c90196022c04788ab116a230c45e89cf0c4e01f43378a631116298209dc187024f049c7f080ad016604ec0608463042a18da09dcfe1016604ec7f0813f834614ac3408fed0a5a26c40778bbc827702cc08d80ad010e062c0c787fd0071049e30c85d4807b4684093854f148a04ec01e81b3027e2b4c0a0413f86de1fac0d1403d8a9e0dbc64485ab034a04fc0dc8c6b1b263a6c011803d0fd60eba01ec0c90116023c5d98b5f007a2a520a0c29b002d04fe446808b0112023457e85f5187a186c57d8b0d0bce17845818427161504ee2c0919e824f1afc2a781268223152408841379eba224a03ac88d0112023403a813b16262c5c30d85df164101d6446813701120234596861b00e904ee04485e10bc62d2430d831e826f023c0448b51163104ae3028078825330a48ba83790fe9048e1ba857b054a2a1c06040af8b0e3fd424980af0245049e264887e824b0e441c9411f91da274a05ac3f7072e176402f85431d4a1cec6f4808109ae09b47ce8121023e02d42958fae816b02d42a18125088e10443124125816a36dc06f8624823f1cec1cb854304da3a946f48387178e047c1cb81bb22b2020405a861d04de12c208fc73b072e150c75285d9052a365c6f4826d075e188a08dc03704e6047204ac0390c0e09c2040cf71060a0c1c08d811f012a025c0408146812b188c04a82ef023e3dc418283070c46025401c83db082e10643014123812e1dca08fcf7d0237422408d411d8c3e05f4311411b9ee20c1479b889907d2) (ReplayFast.packedGroup 6 0xddc03a407780260f0400a406190aa44bc030804680272554009868b0682258c4a882811e6e0dfc065895f00e600043fa8077216a0e7406e86090062254a03bc62d01de033a009c955002624fc31482e712e201dc047896c802724f400986290cda157c4b140fd94560052055c54700790276139815c803f007c22e8849013a2dd4055859c81f3022434840f58cda1f64854913e818b16146f4850309fa00dc06240ef8cee30a43af87630c86418206ec6771026205440d87610eb61de4872812881ab00dc06e80d481d70adc160825e819f39944a940c58426047205fc57f077902ce4a38041129102762cf81950165023e27b807381ea099a01ec00912b600f45008073137e0ba437b89fe80e701cc01e895b05d227fc04487fb0ef20ea41bb808f140101ce4cd89ff01121fdc36a87f10e920b1c01e8073017e02f2039c9ff00e600f601e89da80e702243fb86d50fe21d2416382a3013900f6039803d010a273201ec0c5078203bc4ff8a0101d6344c01e87f7134e25a451286d522de033c3178a1d215a289a01ec0f913fe012410f80ef12b6266c4fe803d045213da07cc95b13fe280431780ef0ce628dc4cd407393fe2804077834900e6344c3fb86d50fe21d24024821f12b602b44cd407f823a3bdc03f84c480e729e47a883f507d6047403982791ded03be4ff80c514020f040758d130fee1b54062824b140200544f384c108ea189c86e83dd1eae27f2075d10113fd039e68987f10ec2173a033c623023a0f4c230802300ce1762069c36f06060e541b08e7d04f6062c07940c5802e03140f88926818b276c7ae89ff14021a9c06280890fe61e5c4418e910de6279c4cd8bfb00920f9c51640cd83e6005a062cf5d13fe034c0628a010ce61a9c44189bf13e203346a380150a6217b473989cd0fe20c041c08761186217141a640cda2020332069ca010ce61a9c4c68de9019b156427140c5933618a450086a71eba1e5c3f4879f019a29e47a883dd07ea0fac10f811d04c630ec3248927018a279a066ca010d4e266c3148f5d0f2e4202065c60b0e39032632186470481017679b836d04d60172023cf37008d02b639985c50d91028646880a081371a2c1a0809b0001028687780ad013602844ca822f1279031e1848a688187189c4f240bf843e0272051c9f10146266205bc9971cb902ce069856c8137026c4aa40b1938a08bc4b040798cda234434987f114161fbc617888f01fe27ac31380791e762742056c99f0c5202b43538a0a815b19b436587f30112270c8e8895e814f0dbc32e409b95e226e204ac6271cb9024604487f1058e19b43ec90a90d522802047c0890ff61de44ad82e91a4e238c4e6408d844a422c05e408b822e3d5a044c2c70d2614bc07e86711a26022444e8415022e02c2044c2c71741000e00185cc810f000c6ca407d80061e4a03dc249184e086481c407586d641ec1b040638ba63abc7c94053845e00f2023c04b00b900f61728d2b23a100ee361854c802304bc59e400d8cde1ab2003c9ed125a026c4d040038006001c3f88074800f00ec0018011008e21b4006887b000e01ec01d80030cee1a3c304807922ae0cd2003c03d008e01ec00383a5010e0e82023c03b0006018c44d403d8076000c008c053007a03f2006c01100f6021c0068089008e0044044801100f601f4029408989d2022403d400d8f7e13a4006403d8ec2022c046865b06a621c201dc07b016a1fbc617803b00f6000c0438877007a03fc44d40898496088c11280870bda00f4029884902b624c47b7407b90ca022404a80068077000c234803b017a1d2410f807b10c900ee234803b08d2023c3df8761000e021c046886d001a30a40238870811f11a403ec761000e021c045808d012621c4749889a80f70224046855c800f000c003807580ea21f44294075800619cc44d403d8f7e0036045808f0019001e43980070079014e3b0808b011a21b446e8870807b00f41b887ef185e021c029862d10da226c07c887104d6024402e4061854e066404c8a2c80bb09d42f6810280a700f43f8876101160234436889b1cca0d54438403d90ca18a43f8874901120234148821f002100ee05e800280230124001400d90f6395c440400790e61fc43a48089011a214c006800710c9003644d87f10fde30bc3df879d0006021c045808f0112003400a84771cee21dc07f8880801b0dc400182c70d8630dc14e8876800f18a4172828e800704dc4398003000b07c400b40039096224c09b803d002a21cc03e8003110221b444d837f0116023c73b8d1122c1000e02983030d06001402e835d0006417408c86a28007018402983030d0600447c4800504fa021c01c80030076039a001c05306de000c002805d06ba004403083030d063e2403e800d04fa021c01c911b136201ec17988730112001c03a801680f70c0c3418e170d3a0cec43780c280eb05c45a183a716650046002805300ba0d744398003011e022403a8b41011e02240084075800a014c02e835d001a09ec439800306de023c0db86b500f601d460883a7180501d634c8e6880bb00340de806100a60c0c3418f89000a09f4043803900ba039a030c00d00a6063c4c14011874e0bd4597400d80a6001413e808706061a0c7c48a29007201847bd400580a60c0c341807d00060dbc0d280bf001a022404683672186))) (q (q (ReplayFast.packedGroup 6 0x161c262844d06e6008c8778013006a395c0bb81c51a6a187c3168a37003242744d14035800600bc1e0802d007e00945d087ef185e012401582ad007a37a44f989f913ea18bc7ec402f8d16008c0168049043e09141a080a10001008e011802b000600b402480350b0e0ab4728804506e63b8c0e38d37005e03b42c181c0808b00b40248e51005600d41568003008a008402f805b16c203b42c181bc808b00ac0168049006a0acc5bd8f370d16196469a861f005e0b5c02b4035805601d2011c02b000600d40118a1315ee37a403f40359e6e006c509402b80060124015836f0b0209ac022803500ce09f405240358b0209ac03083c11e6e0dbc1fa8735006a132412380d3210634dc080402b8092000c79b804d007a00ac29780c50a690136024800304d60112015c02d000609ac07c87f10f5a00ac277855100c6012410f804d00aa019489e802d002627d430789bd00a62662032c02d01f21fc43d684ef0fde30bc001868b0d5e161409989f513e60ddc31089f880ab00b42a8868b000609ac07c87f10f5a00ac277804d21de1aa43628c43016d0136345800304d6021436290f702aa24d4048402b80ca00b4001826b01f21fc43d68063009208e40098077203611341ee804d0c46187421586251a6e34d4258849500aa3a14015846f08d601a2032c1350d16000c1358f3700920dbc0328c33011e310c1fa901d22361cd426586c51a6e2242047c003031e1aa42a8804904d60dbc033827d044202943048585126a3462032c049000609ac1b780c700c901de09a85510d16000c1358049005a406c1ee8a7917421fc43df8e5702ee01dc3628c4300ce34dc0de407780c60124001826b0d1640644d4806080cb33240de40638092000c1358f371aa635bc85380f3022a347c50b8045005a019431240478c22004a001c00301121fbc61787f10ec201dc0168f37011a011c04283710092088c5fd882f16ba28b417f83e70206098c031808f13d6248c4e48fc306a6162c0bb817f1d6a00f2047c2c70539018e0168077008e000c5fd80491e6e28b41f380850026282c4ea89ef0cea2e32025c9eb13de272429189d6808f018c03b802d008e0124111808d1e6e000c04487f10ec21fcc3368bfb00962d7451680d105fe0f9c01e81031172098c4f789c917ea275a031c077005a011c0248f37000602243f882c717f628b407a862707ce03f44eb400380c600b400190ef0026023c4ea86ab0a7627ba047c077005a011a031c02d000602f482c807700261a2c0318047021e021e1a2800080c7000c353802d21de004c031853b13d5018e3538e6d0a7626ea028ca550029000e0018077005a0ec2001c077005a004c3458f37048a000c6a388d10bda0d045d080010ff6026c08787791a1a0dec5464003807a37a40168013002a000c495892f124a01042094003802a00b403b803d1e6e37a423490ef002619b402889c71416225c4fc841309aa14c43f887ad0a3613b42f68139027a275400184ba80a300f403b806300a2020e0168013137a272c73689f480ef00fc03b8673002618440168ba10fee1b543f887490fe619b4024848b1bd2087c01e80a3015a135448d86d7002d00fe00980770c2200fa03bc0130c2200b45d087f70daa1fc43a48049043e02b44d1402d9e6e022c016407581121fc44cb82c701e901a658d8251166100b60248ad5042213da00dcc3309f5004e4b1801b005a04ac016801b0026018e01e858d1cca240c0c3862d210e182403140518a6239cc3f887bf0f5a172a016c01b002616ac016805100d200f406c8911004a1bf2034c051002616340348de9215a42bc4c240698026163429887c1121635e2028c01b0692004c02885311ce61fc43f787ad0f7e30bc034803d0b1a406c55c8f350f821f547ec880f0e360754251846b0586041c42c808680d3004c02885311ce61fcc05e802d0d4e006c3368045122201a448b4051817a00b400d801312262564022803d0b1a42bc8b6895e808b15ec0c98060805b00b44a2802d0036004c2d580251a2637a41fa8629016625e401e402d805a0094854402d817a087c00986a70cda42a483c8a790a620f741fb8947013e260200dc01b1bd2254c355801b12ae258c3398627131a138a00dc5f9002616ac55889630ce6006c04a89568037006c4898959002616ac55885f9049624f4314802c8037254c2fc8959002614c400d802d0c4e42b44ab402d9a320114192401b92be19d430584e30c4e255c4ac86750c161a3c3f78c2f0fe21efc79b86290026258c49e86d901fe00f2009c01500a2004c00d808112fe0eec4a28090803700b400980890fe21fcc33685f9002a254c4ac8963239a3a443798957127a351c4aa837b003500b600982c700ea02f479b8093128a00b203ac07700260b1c79b85ed00ea012203bc0850025014600a83c100a2092c00980890fe619b403b803d1172255a03bc051002a092c05e822504462b34068405180260b1c02880bd00eb087c4aa8963010624f2030c36f038a31ca028c015002601841b784c9210642b484682271a6a014401740618bf219b400980890fe61b2c3148943129e250400d4013802625444b189532326257c03980e70c123d6a009c075002600546a3806080eb004c03b801506d619b40df80bd128a087c4ab8963127a244c353822d052642a413180c90c12) (ReplayFast.packedGroup 6 0x86010815512fe1b12010c1550d8a1dd40aa86c51e6e050c0a2800f002e0fc4443401d806600dc00bc03904fa187c31184b71569004e135802a802309ac029400f80ca004a000c26b06de000406f800f091a3daa007c0df04d60dbc22b8f6a8003432c135836f018e004c79b81c30672004442b800f01b602a40858ab507ae0f4c223801d06c60d9c1d5861b167a385c02b8055002e199400080290bce05a45c8401d86de09ac79b81c30672004442b800f002602a455a83d701b601c40e090cb19563fb2007c36f018e003c05c8021061602ba008c36f04d63cdc19c81c10386004c00e807101b60e3c5e580b9014e0c2c008401d86de3cdc0e08339018e0074196862306b219ac3428624803b0dbc79b81c303820ce400e810d01b6031c1b183b9061640cc0788624803b09ac79b80b900420c2c30380118c4a00440a6401380be004c04b80d701c2038c072801d007a0f0441b401386de017c35a8059002601a401e84bd0c3901661b7827b23ea0d92009c05f00b20dbc06381c303820ce43ed860700720d9c009812111ee07a400b810b1452142c0c08a8e80b30184033806e809f3d5c02b403d80ca017c01e404d8c5e00ba024c059077900ee80b83c102220132018c00b0062001c0238005008a00b403a802b004a012c2be87af00763d941ee86cd0176221c027403b8d8612fc2e185c7007614bc02c803f009a13ba018c00b000a011401686c300ea00ac012804b00921f942bf85c7097e131c3f4875d0daa30bc77e805700da0104092868700ee00c4025864f0ca218b4304860080ef3b0477d8fb880db00b4025867b0d7601b429980bf00850016002802480db18b4036861c80eb1a9c01640718aa216a201ec56f007901be2b8803c80db117401e406988c600f2033c465007901960c9803c80c3139401e405f8af600f202ec577007901662ba803c80ab0b4c03d402186d6044a00fc02101a9004626d83ec80170044005801f04ea04ac04c811c803f0174005c00b008600b4025801f210a01642ba8c6300a901660088047003e4214021802d0096012400a84c100b2022c02b87410c1a008a02cc04b00822abc5198056803f1d1c005c0b50022011c016908500961a9c01e88070f8a1ec4390800b002a010c00f8055808a01bc011401f807a00fc26a912f004a013402c85568023422c125802d009217b400f8015001600f42bc845d013a122c5b180110ee1007e12580490bda010c8458025005a1a9c0258d47003e011401e805906f6018405a9085007e1d7472b8cf3089a11c41a8404b809201940d280550c4e011c2f6908b005a017c025801f00290196012806380aa189c1258046809700f402185510c4e0154023805f049600540128d4700b201141bd80b5007e018472b844d0c46098c1a887610eee012c693406186f61f1c3e2876910323a4c89882630cb60e8a00fc57f08ba122c22c8399003d017e02a80490bda092c845800b007a15e422e809d091621240d0877080b7010c355875d0f7a30bc02d803d0b1a1b64012907700e1016e140805b00ae2dbc7e1405b88ba05745b2821b11c900c61728022804f1304023400b80b601040058027010200c401f400b80b601042a8824b008e046c00580b5007d016e18780b5155e00fc02e80318086154402d824b008e046c011800b008201b4018400b8b1a0124030909d089a1874316805f102e1b5439786090015017e024805e80c301243e2881900bf3f0c045805680b70334012402780b6009c0224031955e015a013c58d009209d4042822b008219ec35c88170daa17b402e8031004e011a02dc1f70049007e04e801f0071000e00180b0800f000c00340598006047a027c003009d015e0018a0880ab000c3a84053800626ba028c003124101360018a9c8097000c527404980062252023c00313d9011600189e08087000c4e940418006271201fc00313ed00d6001898e805f000c4c9402d80062832015c00313410096001892c8047000c4b04019800625ba009ca510079000e00c8013004627e4015808301121fbc61787f70daa00b44fa80471396000c12589e5018618bc857852321ba1cbc2c589d9097e3db400a4023816a0062009c019004602243f8802b0006092c05e821f004a005429887f90fae1fbc61787f70daa1cf43d6879d058e088c0468281005a004c01a802f007e225c4f7872f14ea419431685b501d60bac2c581d10c3a030403e844d007a1ba423b8e430a3500fe00c80230112000c12580bd004a0054111808d008242bc021803c806b012c07d872f13be18bc4f14025804602243f78c2f0fe20b1c00c8003049600ac01683c10096189c07a40238032000c016824b017a08e43458087005a43bc009887d0fee1b5430880190046000c1e0824b004a00be00c8003078213a40168a0b04aa005402080790079009611789c700a226ea011c02f0026008c01680190006092c05e82390d160d04000822f00560094087837b138d00be00c802d0006092c05e82390135009600c802d0006092c05e82390d160d040008013004608bc244829500560e6c5ff80cb05d22862011c019005a000c12580bd04721a2c1a0800109120a6414a802b0736004c287805917fe2cd41298c170ba211042178c0d18261e1c6074019800600bc1e0802d007e00945d087f10f7e012401582ad007a)) (q (ReplayFast.packedGroup 4 0x1a9c025800c800f00040128007019a0052003c04b0006421401686a70fd21b542be87af000e00fc361803b009213bc008852f0b1600c42e183770d6e12fc7968fb8802300ec0259085005a1a9c3ae8c2f0afa1ebc01f801109e1001e002804480072a2c41185430026135c2f98ea900ae208c05a8de900262b3c89e91df00ba1aa4029800f004600ac00180070c1a0b9474e807314b1004e00984011ef6208a009c0811e6e006c12b4011805a0f747e1804e801f009c00a400184d60dbc79b80170782003c2c3800103160fd484684cb0e6a03cc00f80a4801f09ac0298017078200440078021007e19bc0398013003200bc01a867b0b1a13dc02b804d0db5004e00e8013008d00761358f37001e18242ea806b003a089a009c26b00a6003c010803f0cde1aa4795801305ca005c1e08a750029005e02280130c520044020826b00a2008401f866f0abe00b2008c0130c52008401f866f001e1aa4181836f00220d8c1bb826b219601140288c4680230c0c8a18085008a09ac79b8011010a01440bb800f004200fc031866f0d5242cc623844d06ee03dc0534011831e05dc0078021007e19bc3548f370026005c008806b0c121fa485986d5089a1874316896b010a0112010cde904d600841e085850002003c0c78f370b0a135c07489b5002d) (q (ReplayFast.packedGroup 2 0xac016803f210a012c000801500b60004005802d0d4e421402587d90fc600ac011810500ae0b94007864f0c5a25f2000c0010782000401d800b0056001c842802d0046041402b86a700961ab43918043004a00148568046800b06bc0554001808a00140168001001600aa000c0450002010c01f8ad90ef2) (ReplayFast.packedGroup 0 0x24001800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31933 : (runProg 6 (evenMask 217) (s31933,get4 s31933 0) p31933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h56 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u114 Z1758 114),(R Z7689 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R Z2661 u113 113)⟩,⟨⟨(R Z166 u36 36),(R (R Z4283 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1076,Z6723,Z1076,Z1076⟩,Z1954,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4825 u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z6923,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2187 u122 122),Z3413⟩,⟨⟨Z615,(R Z5138 u84 84),Z615,Z615⟩,⟨Z1566,Z7159,Z1566,Z1566⟩,(R u126 Z2390 126),Z3635⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u50 50),(R Z5463 u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u100 Z1847 100),(R Z7754 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨Z1116,Z6799,Z1116,Z1116⟩,(R u7 Z1992 7),(R Z3119 u122 122)⟩,⟨⟨(R u65 Z415 65),(R (R Z4939 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z6970,Z1375,Z1375⟩,(R u107 Z2235 107),Z3456⟩,⟨⟨Z650,(R (R Z5206 u26 26) u90 90),Z650,Z650⟩,⟨(R Z1604 u127 127),(R Z7343 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u107 Z2432 107),Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4023 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z5630,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u100 Z1863 100),(R u56 Z2884 56)⟩,⟨⟨(R u7 Z304 7),Z4667,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z6839 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u56 Z2044 56),(R u126 Z3303 126)⟩,⟨⟨Z462,(R Z5059 u84 84),Z462,Z462⟩,⟨(R (R Z1442 u84 84) u90 90),Z7003,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2269 107),Z3519⟩,⟨⟨(R Z701 u80 80),(R (R Z5320 u26 26) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1657 u80 80),Z7499,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2501,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4172 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z994 u28 28),Z6145,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u117 Z1909 117),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z324 71),(R Z4782 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1191 56),Z6892,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u121 (R u107 Z2123 107) 121),Z3353⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1495 u125 125),Z7064,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2330,Z3591⟩,⟨⟨(R u71 Z745 71),(R (R Z5350 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7588 u28 28),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2620,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5410 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1789 u36 36) u43 43),Z7700,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2666⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z6738 u28 28),Z1082,Z1082⟩,Z1965,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z344 7),(R Z4863 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z6929,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u107 Z2220 107),Z3422⟩,⟨⟨Z626,(R Z5170 u84 84),Z626,Z626⟩,⟨Z1579,Z7204,Z1579,Z1579⟩,Z2396,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5486,Z917,Z917⟩,(R u100 Z1851 100),(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨Z288,Z4439,Z288,Z288⟩,⟨(R Z1126 u118 118),Z6807,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u7 Z1997 7),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z4945 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z6978,Z1381,Z1381⟩,(R u107 Z2239 107),Z3471⟩,⟨⟨(R u16 Z654 16),Z5245,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7365,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2451 u127 127),Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4058 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5767 u127 127),Z969,Z969⟩,(R u100 Z1868 100),(R u56 Z2897 56)⟩,⟨⟨(R u7 Z308 7),(R Z4737 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R Z6847 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2067 100),Z3318⟩,⟨⟨(R Z488 u76 76),(R Z5066 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z7021,Z1447,Z1447⟩,(R u107 Z2274 107),Z3528⟩,⟨⟨Z705,(R (R Z5329 u26 26) u90 90),Z705,Z705⟩,⟨(R u1 Z1666 1),Z7518,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2505 u80 80),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),Z6277,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z1924,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),Z6896,(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2136,Z3372⟩,⟨⟨(R u16 Z551 16),(R Z5094 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R Z1499 u125 125),Z7103,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2339,Z3596⟩,⟨⟨(R u71 Z751 71),(R (R Z5366 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1740 100),(R Z7592 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2634,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z5426,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z7735 u28 28),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R u56 Z2684 56)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),Z6760,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z1975 u118 118),(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4904 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,Z6953,Z1358,Z1358⟩,(R u107 Z2224 107),Z3428⟩,⟨⟨Z632,(R (R Z5177 u84 84) u127 127),Z632,Z632⟩,⟨Z1584,(R Z7250 u28 28),Z1584,Z1584⟩,(R Z2422 u43 43),Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3994 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5511,Z935,Z935⟩,(R u100 Z1855 100),(R u56 Z2832 56)⟩,⟨⟨Z292,(R Z4466 u127 127),Z292,Z292⟩,⟨(R u7 Z1132 7),Z6814,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u71 Z2013 71),(R u126 Z3203 126)⟩,⟨⟨(R u65 Z431 65),Z4969,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z6987,Z1388,Z1388⟩,Z2254,Z3498⟩,⟨⟨Z683,Z5270,Z683,Z683⟩,⟨Z1639,Z7383,Z1639,Z1639⟩,(R u16 Z2463 16),Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z5837 u127 127),Z976,Z976⟩,(R Z1894 u53 53),(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R Z4750 u76 76) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z6869,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2080 u120 120),Z3328⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z7025,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2295,Z3546⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5335 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1689 65),(R Z7529 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u114 Z2602 114),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4259 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z6495 u28 28),Z1054,Z1054⟩,Z1934,Z3018⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z6900,Z1222,Z1222⟩,(R Z2161 u46 46),Z3380⟩,⟨⟨(R u16 Z559 16),(R (R Z5101 u84 84) u127 127),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u126 Z1541 126),Z7124,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2346 u125 125),Z3611⟩,⟨⟨(R u16 Z770 16),(R (R Z5374 u26 26) u90 90),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u114 Z1746 114),(R Z7596 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2646,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5442 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),(R Z7742 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u114 (R u100 Z2706 100) 114)⟩,⟨⟨Z247,(R (R (R Z4310 u26 26) u90 90) u127 127),Z247,Z247⟩,⟨Z1108,Z6793,Z1108,Z1108⟩,(R u7 Z1984 7),Z3115⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨Z1370,Z6965,Z1370,Z1370⟩,(R u107 Z2230 107),Z3445⟩,⟨⟨Z644,(R (R Z5198 u26 26) u90 90),Z644,Z644⟩,⟨Z1600,(R Z7322 u28 28),Z1600,Z1600⟩,(R Z2427 u43 43),Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4010 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R Z5565 u127 127),Z942,Z942⟩,(R u100 Z1859 100),(R u117 Z2863 117)⟩,⟨⟨Z296,Z4582,Z296,Z296⟩,⟨(R u7 Z1141 7),Z6832,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u71 Z2021 71),(R Z3232 u64 64)⟩,⟨⟨Z447,(R Z5020 u127 127),Z447,Z447⟩,⟨Z1392,(R Z6995 u28 28),Z1392,Z1392⟩,(R (R Z2264 u36 36) u43 43),Z3505⟩,⟨⟨Z695,(R (R Z5314 u26 26) u90 90),Z695,Z695⟩,⟨(R Z1653 u80 80),Z7490,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2485,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4145 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,Z6049,Z983,Z983⟩,Z1902,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4761 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z6888,Z1182,Z1182⟩,(R u121 Z2115 121),Z3339⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1484,Z7049,Z1484,Z1484⟩,(R Z2319 u46 46),Z3572⟩,⟨⟨(R u7 Z722 7),(R (R Z5342 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z7581,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z3763⟩⟩,⟨⟨⟨Z162,(R (R Z4274 u26 26) u90 90),Z162,Z162⟩,⟨(R u117 Z1062 117),Z6717,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z1949 u46 46),(R u57 Z3029 57)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4812 u76 76) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1232 u120 120),Z6911,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2177,Z3386⟩,⟨⟨Z602,(R (R Z5114 u84 84) u127 127),Z602,Z602⟩,⟨Z1554,Z7141,Z1554,Z1554⟩,(R u126 Z2382 126),Z3619⟩,⟨⟨(R u16 Z777 16),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u100 Z1753 100),(R Z7647 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2656,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5398 u26 26) u90 90),Z811,Z811⟩,⟨Z1765,(R Z7691 u28 28),Z1765,Z1765⟩,(R Z2662 u113 113)⟩,⟨⟨(R u100 Z180 100),(R (R Z4284 u26 26) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1077,Z6725,Z1077,Z1077⟩,Z1955,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z341 7),(R Z4830 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z6925,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2188 u122 122),Z3415⟩,⟨⟨Z620,(R (R Z5147 u84 84) u127 127),Z620,Z620⟩,⟨Z1571,Z7179,Z1571,Z1571⟩,(R u126 Z2391 126),Z3637⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3979 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z897 114),(R Z5472 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1848 100),(R Z7759 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z271,Z4391,Z271,Z271⟩,⟨Z1119,Z6800,Z1119,Z1119⟩,(R u7 Z1993 7),(R Z3120 u122 122)⟩,⟨⟨(R u65 Z418 65),(R (R Z4941 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z6972 u28 28),Z1376,Z1376⟩,(R u107 Z2236 107),Z3458⟩,⟨⟨Z651,(R (R (R Z5207 u26 26) u90 90) u127 127),Z651,Z651⟩,⟨(R Z1605 u127 127),Z7348,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u107 Z2434 107),Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4030 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z5646 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u100 Z1864 100),(R u56 Z2885 56)⟩,⟨⟨(R u7 Z305 7),(R Z4671 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z6841 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2052 u36 36),(R u126 Z3306 126)⟩,⟨⟨Z473,(R Z5060 u84 84),Z473,Z473⟩,⟨(R (R Z1443 u76 76) u90 90),Z7005,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u107 (R u100 Z2270 100) 107),Z3521⟩,⟨⟨(R Z702 u80 80),(R (R Z5322 u26 26) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1658 u80 80),(R Z7512 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2502 u80 80),Z3738⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4190 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z6209,Z1023,Z1023⟩,(R u117 Z1911 117),(R u57 Z2948 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z6893,Z1193,Z1193⟩,(R u121 (R u107 Z2125 107) 121),Z3355⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1496 u125 125),(R Z7085 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2332,Z3593⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z7589 u28 28),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,Z2623,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1790 u36 36) u43 43),Z7718,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u56 Z2671 56)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4294 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z6744,Z1088,Z1088⟩,(R Z1971 u118 118),Z3071⟩,⟨⟨(R u71 Z361 71),(R (R Z4888 u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z6930,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2221 107),Z3424⟩,⟨⟨Z628,(R (R Z5171 u84 84) u127 127),Z628,Z628⟩,⟨Z1580,(R Z7217 u28 28),Z1580,Z1580⟩,Z2401,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3987 u26 26) u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z5489,Z922,Z922⟩,(R u100 Z1852 100),(R u62 Z2792 62)⟩,⟨⟨Z289,Z4443,Z289,Z289⟩,⟨(R Z1127 u118 118),(R Z6808 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u71 Z2007 71),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z427 65),(R (R Z4947 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z6979,Z1384,Z1384⟩,(R u107 Z2240 107),Z3472⟩,⟨⟨Z657,Z5258,Z657,Z657⟩,⟨Z1633,Z7366,Z1633,Z1633⟩,Z2454,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4059 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z5769,Z971,Z971⟩,(R u100 Z1869 100),(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4741 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z6852,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 Z2069 100),Z3319⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5068 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1461,Z7022,Z1461,Z1461⟩,(R u107 (R u100 Z2276 100) 107),Z3531⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5330 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u1 Z1672 1),Z7520,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2506 u80 80),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4254 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1047 u53 53),(R Z6363 u28 28),(R Z1047 u53 53),(R Z1047 u53 53)⟩,Z1925,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1201 56),Z6897,(R u56 Z1201 56),(R u56 Z1201 56)⟩,Z2151,Z3373⟩,⟨⟨(R u16 Z553 16),(R Z5095 u84 84),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u126 Z1530 126),(R Z7108 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2342 u125 125),Z3606⟩,⟨⟨(R Z754 u80 80),(R (R Z5368 u26 26) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u114 (R u100 Z1741 100) 114),(R Z7593 u28 28),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,Z2635,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5433,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1797 100),(R Z7736 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),Z6761,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z1976 u118 118),(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z6959,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2225 107),Z3430⟩,⟨⟨Z635,(R (R Z5192 u84 84) u127 127),Z635,Z635⟩,⟨Z1585,(R Z7253 u28 28),Z1585,Z1585⟩,(R Z2423 u43 43),Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3995 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,Z5516,Z938,Z938⟩,(R u100 Z1856 100),(R u56 Z2834 56)⟩,⟨⟨Z293,Z4523,Z293,Z293⟩,⟨(R u7 Z1135 7),Z6816,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u71 Z2016 71),(R u126 Z3209 126)⟩,⟨⟨Z436,Z4977,Z436,Z436⟩,⟨Z1389,Z6988,Z1389,Z1389⟩,Z2255,Z3500⟩,⟨⟨Z684,Z5275,Z684,Z684⟩,⟨Z1641,Z7384,Z1641,Z1641⟩,(R u16 Z2472 16),Z3725⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R Z5991 u28 28),Z977,Z977⟩,(R Z1897 u53 53),(R u57 Z2933 57)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z6884,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2083,Z3333⟩,⟨⟨Z493,(R (R (R Z5074 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨(R Z1472 u30 30),Z7026,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2310,Z3547⟩,⟨⟨(R u7 Z716 7),(R (R Z5338 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z7552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4263 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),Z6525,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1937,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),Z6903,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2162 u46 46),Z3382⟩,⟨⟨Z561,(R Z5102 u84 84),Z561,Z561⟩,⟨(R u126 Z1542 126),(R Z7128 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2347 u125 125),Z3613⟩,⟨⟨(R u16 Z771 16),(R (R Z5375 u26 26) u90 90),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u100 Z1749 100),Z7618,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2647,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5454,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1808 107),(R Z7743 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2761 117)⟩,⟨⟨Z267,(R (R (R Z4311 u26 26) u90 90) u127 127),Z267,Z267⟩,⟨Z1110,Z6794,Z1110,Z1110⟩,(R u7 Z1986 7),Z3116⟩,⟨⟨(R u1 Z389 1),(R (R Z4921 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z6966,Z1372,Z1372⟩,(R u107 Z2232 107),Z3446⟩,⟨⟨Z646,(R (R Z5200 u26 26) u90 90),Z646,Z646⟩,⟨(R Z1601 u127 127),Z7328,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u107 Z2428 107),Z3671⟩⟩,⟨⟨⟨Z35,(R Z4018 u76 76),Z35,Z35⟩,⟨Z943,(R Z5580 u127 127),Z943,Z943⟩,(R u100 Z1860 100),(R u117 Z2864 117)⟩,⟨⟨Z297,(R Z4587 u127 127),Z297,Z297⟩,⟨(R u7 Z1143 7),Z6833,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u71 Z2022 71),(R Z3233 u64 64)⟩,⟨⟨Z453,(R Z5056 u127 127),Z453,Z453⟩,⟨Z1393,(R Z6996 u28 28),Z1393,Z1393⟩,(R Z2265 u43 43),Z3506⟩,⟨⟨Z696,(R (R Z5316 u26 26) u90 90),Z696,Z696⟩,⟨Z1654,(R Z7491 u28 28),Z1654,Z1654⟩,Z2488,Z3732⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4161 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R Z6063 u28 28),Z986,Z986⟩,(R u117 Z1903 117),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,Z6889,Z1184,Z1184⟩,(R u121 Z2117 121),Z3341⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1485,Z7050,Z1485,Z1485⟩,(R Z2320 u46 46),Z3575⟩,⟨⟨(R u7 Z723 7),(R (R Z5344 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u113 113),Z7582,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3787⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4275 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u117 Z1064 117),Z6719,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z1950 u46 46),(R u57 Z3031 57)⟩,⟨⟨(R u7 Z337 7),(R Z4813 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6919,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2183 u122 122),Z3388⟩,⟨⟨Z605,(R Z5120 u84 84),Z605,Z605⟩,⟨Z1557,Z7148,Z1557,Z1557⟩,(R u126 Z2384 126),Z3620⟩,⟨⟨(R u16 Z779 16),(R (R Z5390 u26 26) u90 90),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z7648 u28 28),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2657,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5401 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z7693 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R Z2663 u113 113)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4285 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z6726,Z1079,Z1079⟩,Z1957,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4837 u76 76) u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1276 121),Z6926,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2217 107),Z3417⟩,⟨⟨Z621,(R Z5152 u84 84),Z621,Z621⟩,⟨Z1574,Z7184,Z1574,Z1574⟩,(R u126 Z2393 126),Z3641⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3983 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z909 114),Z5481,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u100 Z1849 100),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨Z284,(R Z4419 u127 127),Z284,Z284⟩,⟨(R Z1124 u118 118),Z6802,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u7 Z1995 7),(R Z3121 u122 122)⟩,⟨⟨(R u65 Z421 65),(R (R Z4942 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,Z6975,Z1378,Z1378⟩,(R u107 Z2237 107),Z3469⟩,⟨⟨Z652,Z5211,Z652,Z652⟩,⟨Z1606,Z7349,Z1606,Z1606⟩,(R u107 Z2438 107),Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z5652 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u100 Z1865 100),(R u56 Z2888 56)⟩,⟨⟨(R u7 Z306 7),(R (R Z4733 u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z6844 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2057 100),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z484,(R Z5062 u84 84),Z484,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7016,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u107 Z2271 107),Z3522⟩,⟨⟨Z703,(R (R Z5325 u26 26) u90 90),Z703,Z703⟩,⟨Z1659,Z7515,Z1659,Z1659⟩,(R Z2503 u80 80),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4191 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z6245,Z1025,Z1025⟩,(R u117 Z1914 117),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1195 56),Z6894,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u121 Z2126 121),Z3357⟩,⟨⟨(R u16 Z547 16),(R Z5088 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1497 u125 125),Z7091,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2334,Z3594⟩,⟨⟨(R u71 Z748 71),(R (R Z5363 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1738 u36 36) u50 50),(R Z7590 u28 28),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,Z2630,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1791 u43 43),(R Z7733 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u56 Z2673 56)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),Z6745,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z1973 u118 118),(R Z3092 u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4896 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),Z6931,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u107 Z2222 107),Z3425⟩,⟨⟨Z629,(R Z5173 u84 84),Z629,Z629⟩,⟨Z1581,Z7221,Z1581,Z1581⟩,Z2404,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R Z5493 u127 127),Z924,Z924⟩,(R u100 Z1853 100),Z2825⟩,⟨⟨Z290,Z4450,Z290,Z290⟩,⟨(R Z1128 u118 118),Z6811,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u71 Z2010 71),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4950 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z6980,Z1385,Z1385⟩,(R u107 Z2241 107),Z3475⟩,⟨⟨(R u16 Z663 16),Z5261,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1634,Z7369,Z1634,Z1634⟩,Z2459,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4060 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R Z5788 u127 127),Z973,Z973⟩,Z1871,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u7 Z310 7),(R Z4744 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),Z6857,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2071,Z3322⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5071 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),Z7023,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u100 Z2279 100),Z3533⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5332 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u1 Z1674 1),(R Z7522 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2521 57),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4255 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R Z6409 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z1928,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,Z6898,Z1203,Z1203⟩,(R Z2157 u46 46),Z3375⟩,⟨⟨Z555,(R Z5097 u84 84),Z555,Z555⟩,⟨(R u126 Z1535 126),Z7114,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2344 u125 125),Z3609⟩,⟨⟨(R u16 Z759 16),(R (R Z5371 u26 26) u90 90),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1743,(R Z7594 u28 28),Z1743,Z1743⟩,Z2644,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5438,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z7737 u28 28),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R u114 (R u100 Z2695 100) 114)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z6773,Z1103,Z1103⟩,Z1977,Z3104⟩,⟨⟨(R u71 Z370 71),(R Z4908 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z6961 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u107 Z2226 107),Z3441⟩,⟨⟨Z638,(R (R Z5193 u26 26) u90 90),Z638,Z638⟩,⟨Z1590,(R Z7256 u28 28),Z1590,Z1590⟩,Z2425,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3997 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5519,Z940,Z940⟩,(R u100 Z1857 100),Z2842⟩,⟨⟨Z294,Z4527,Z294,Z294⟩,⟨(R u7 Z1137 7),Z6818,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2018 71),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z440,Z5014,Z440,Z440⟩,⟨Z1390,(R Z6992 u28 28),Z1390,Z1390⟩,Z2258,Z3501⟩,⟨⟨Z686,Z5296,Z686,Z686⟩,⟨Z1643,Z7390,Z1643,Z1643⟩,(R (R Z2475 u46 46) u64 64),Z3726⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z6029,Z980,Z980⟩,Z1899,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4755 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z6885,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2089 57),Z3335⟩,⟨⟨Z514,(R (R (R Z5075 u26 26) u84 84) u90 90),Z514,Z514⟩,⟨Z1473,Z7036,Z1473,Z1473⟩,(R Z2316 u46 46),Z3548⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z7568 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z3760⟩⟩,⟨⟨⟨Z141,(R (R Z4270 u26 26) u90 90),Z141,Z141⟩,⟨(R u117 Z1058 117),(R Z6551 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z1945 u46 46),(R u57 Z3020 57)⟩,⟨⟨Z334,(R Z4799 u76 76),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),Z6905,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2166,Z3384⟩,⟨⟨(R u16 Z564 16),(R Z5104 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u126 Z1546 126),(R Z7129 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2377 126),Z3614⟩,⟨⟨(R u16 Z772 16),(R (R Z5377 u26 26) u90 90),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u114 (R u100 Z1750 100) 114),(R Z7633 u28 28),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,Z2648,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3898,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z859 u113 113),Z5456,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u100 Z1845 100),(R Z7747 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z268,(R (R (R Z4312 u26 26) u90 90) u127 127),Z268,Z268⟩,⟨Z1113,Z6795,Z1113,Z1113⟩,(R u7 Z1987 7),Z3117⟩,⟨⟨(R u1 Z392 1),(R (R Z4937 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z6967,Z1373,Z1373⟩,(R u107 Z2233 107),Z3447⟩,⟨⟨Z647,(R (R Z5201 u26 26) u90 90),Z647,Z647⟩,⟨(R Z1602 u127 127),Z7338,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2429,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4021 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z5609,Z954,Z954⟩,(R u100 Z1861 100),(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z298,Z4623,Z298,Z298⟩,⟨(R u7 Z1145 7),Z6835,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u71 Z2023 71),(R Z3234 u64 64)⟩,⟨⟨Z458,(R (R (R Z5057 u26 26) u84 84) u90 90),Z458,Z458⟩,⟨Z1427,(R Z6997 u28 28),Z1427,Z1427⟩,(R (R Z2266 u36 36) u43 43),Z3512⟩,⟨⟨(R Z699 u80 80),(R (R Z5317 u26 26) u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1655 u80 80),Z7494,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2491,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4163 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z6077,Z989,Z989⟩,(R u117 Z1905 117),(R u57 Z2943 57)⟩,⟨⟨(R u71 Z321 71),(R Z4774 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,Z6890,Z1187,Z1187⟩,(R u121 Z2119 121),Z3351⟩,⟨⟨Z531,(R (R (R Z5081 u26 26) u84 84) u90 90),Z531,Z531⟩,⟨Z1487,(R Z7058 u28 28),Z1487,Z1487⟩,Z2323,Z3579⟩,⟨⟨(R u7 Z725 7),(R (R Z5345 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z7584,Z1712,Z1712⟩,Z2613,Z3789⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4276 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u117 Z1067 117),Z6720,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1951,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),(R Z4818 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6920,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2185 u122 122),Z3390⟩,⟨⟨Z606,(R Z5125 u84 84),Z606,Z606⟩,⟨Z1558,Z7154,Z1558,Z1558⟩,(R u126 Z2386 126),Z3632⟩,⟨⟨(R u16 Z780 16),(R (R Z5392 u26 26) u90 90),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u114 Z1755 114),(R Z7649 u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2658,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R Z7695 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2665 u113 113)⟩,⟨⟨Z194,(R (R Z4286 u26 26) u90 90),Z194,Z194⟩,⟨Z1080,Z6731,Z1080,Z1080⟩,Z1963,(R u121 Z3059 121)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4852 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1277 121),Z6928,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2219 107),Z3420⟩,⟨⟨Z625,(R Z5167 u84 84),Z625,Z625⟩,⟨Z1578,Z7203,Z1578,Z1578⟩,(R u126 Z2394 126),Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5483,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u100 Z1850 100),(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨Z287,Z4427,Z287,Z287⟩,⟨(R Z1125 u118 118),Z6804,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u7 Z1996 7),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z4944 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z6976,Z1379,Z1379⟩,(R u107 Z2238 107),Z3470⟩,⟨⟨(R u16 Z653 16),Z5214,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u16 Z1614 16),(R Z7357 u28 28),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u107 Z2440 107),Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4046 u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R Z5752 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u100 Z1866 100),(R u56 Z2891 56)⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1161 71),(R Z6846 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2058,Z3317⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5063 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7020,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u107 (R u100 Z2273 100) 107),Z3524⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5326 u26 26) u90 90) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1663 1),Z7516,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2504 u80 80),Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4203,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z6269,Z1044,Z1044⟩,Z1919,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1197 56),Z6895,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u121 Z2128 121),Z3359⟩,⟨⟨Z550,(R Z5089 u84 84),Z550,Z550⟩,⟨(R Z1498 u125 125),(R Z7097 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2336,Z3595⟩,⟨⟨(R u71 Z749 71),(R (R Z5365 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1739 100),(R Z7591 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2632,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),Z5421,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z7734 u28 28),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2675⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4296 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R Z6754 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z1974 u118 118),(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4903 u76 76) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R Z6949 u28 28),Z1341,Z1341⟩,(R u107 Z2223 107),Z3427⟩,⟨⟨Z631,(R Z5176 u84 84),Z631,Z631⟩,⟨Z1582,Z7227,Z1582,Z1582⟩,Z2415,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3990 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5502 u127 127),Z926,Z926⟩,(R u100 Z1854 100),(R u56 Z2830 56)⟩,⟨⟨Z291,Z4462,Z291,Z291⟩,⟨Z1129,Z6812,Z1129,Z1129⟩,(R u71 Z2012 71),(R u126 Z3202 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z6986,Z1386,Z1386⟩,Z2242,Z3489⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5266,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,Z7379,Z1637,Z1637⟩,(R u16 Z2461 16),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z5830,Z974,Z974⟩,Z1893,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u7 Z314 7),(R Z4749 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z6858,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 Z2074 100),Z3326⟩,⟨⟨(R Z491 u90 90),(R (R Z5072 u84 84) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1470 u30 30),Z7024,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u100 Z2285 100),Z3545⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5333 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u1 Z1675 1),(R Z7527 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2522 57),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4258 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R Z6411 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1931,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z6899,Z1210,Z1210⟩,(R Z2159 u46 46),Z3376⟩,⟨⟨(R u16 Z557 16),(R Z5100 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u126 Z1536 126),(R Z7118 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2345 u125 125),Z3610⟩,⟨⟨(R u16 Z761 16),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u114 Z1744 114),(R Z7595 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2645,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5441,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1802 107),(R Z7739 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u100 Z2700 100)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4309 u26 26) u90 90) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z6775,Z1105,Z1105⟩,(R u7 Z1981 7),Z3114⟩,⟨⟨(R Z386 u80 80),(R Z4910 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1369,Z6964,Z1369,Z1369⟩,(R u107 Z2228 107),Z3443⟩,⟨⟨Z641,(R (R Z5197 u26 26) u90 90),Z641,Z641⟩,⟨Z1591,Z7316,Z1591,Z1591⟩,(R Z2426 u43 43),Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3998 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R Z5550 u127 127),Z941,Z941⟩,(R u100 Z1858 100),(R Z2851 u53 53)⟩,⟨⟨Z295,(R Z4551 u127 127),Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z6829 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u71 Z2019 71),Z3231⟩,⟨⟨Z441,Z5019,Z441,Z441⟩,⟨Z1391,(R Z6993 u28 28),Z1391,Z1391⟩,Z2261,Z3503⟩,⟨⟨Z687,(R (R Z5313 u26 26) u90 90),Z687,Z687⟩,⟨Z1650,Z7391,Z1650,Z1650⟩,Z2482,Z3727⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4131 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z6031,Z982,Z982⟩,(R u117 Z1900 117),(R u57 Z2937 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4760 u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z6887,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 (R u107 Z2112 107) 121),Z3337⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1479,(R Z7043 u28 28),Z1479,Z1479⟩,(R Z2318 u46 46),Z3550⟩,⟨⟨(R u7 Z720 7),(R (R Z5341 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z7578 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3762⟩⟩,⟨⟨⟨Z158,(R (R Z4271 u26 26) u90 90),Z158,Z158⟩,⟨Z1060,Z6713,Z1060,Z1060⟩,(R Z1948 u46 46),(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),(R Z4800 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6906,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2171,Z3385⟩,⟨⟨Z599,(R Z5108 u84 84),Z599,Z599⟩,⟨Z1553,(R Z7131 u28 28),Z1553,Z1553⟩,(R u126 Z2380 126),Z3615⟩,⟨⟨(R u16 Z774 16),(R (R Z5380 u26 26) u90 90),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u114 (R u100 Z1752 100) 114),(R Z7646 u28 28),(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,Z2649,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5457,Z864,Z864⟩,⟨(R u100 Z1846 100),(R Z7753 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z269,Z4343,Z269,Z269⟩,⟨Z1114,(R Z6796 u28 28),Z1114,Z1114⟩,(R u7 Z1990 7),(R Z3118 u122 122)⟩,⟨⟨(R u1 Z398 1),(R (R Z4938 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,Z6969,Z1374,Z1374⟩,(R u107 Z2234 107),Z3449⟩,⟨⟨Z649,(R (R Z5203 u26 26) u90 90),Z649,Z649⟩,⟨(R Z1603 u127 127),Z7339,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2431,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5616 u127 127),Z958,Z958⟩,(R u100 Z1862 100),(R u56 Z2882 56)⟩,⟨⟨(R u7 Z302 7),(R Z4647 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z6837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2030,(R u126 Z3302 126)⟩,⟨⟨(R Z461 u26 26),(R Z5058 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6998 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2267 u36 36) u43 43),Z3517⟩,⟨⟨(R Z700 u80 80),(R (R Z5319 u26 26) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1656 u80 80),Z7497,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2497,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4170 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z992 u28 28),Z6079,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1908,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z322 71),(R Z4777 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1189 56),(R Z6891 u28 28),(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u121 (R u107 Z2121 107) 121),Z3352⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1490,Z7062,Z1490,Z1490⟩,Z2328,Z3589⟩,⟨⟨(R u71 Z742 71),(R (R Z5347 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u36 36),Z7586,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2619,Z3823⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4282 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1070,(R Z6721 u28 28),Z1070,Z1070⟩,Z1952,(R u121 Z3046 121)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4821 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1235,(R Z6922 u28 28),Z1235,Z1235⟩,(R Z2186 u122 122),Z3412⟩,⟨⟨Z609,(R (R Z5126 u84 84) u127 127),Z609,Z609⟩,⟨Z1560,Z7158,Z1560,Z1560⟩,(R u126 Z2388 126),Z3633⟩,⟨⟨(R u16 Z782 16),(R (R Z5395 u26 26) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u114 Z1757 114),(R Z7688 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R Z2660 u113 113),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31933 ok31933)
