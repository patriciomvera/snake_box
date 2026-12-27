import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s11131 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 126457260597442) (lf 136354744451162) (lf 77978150488493595035746308)) (node (lf 1220629) (lf 1728659) (lf 738672808166719510) (lf 1220629)) (node (lf 94569074278532) (lf 598057) (lf 94569074278532) (lf 94569074278532)) (node (lf 105565532897432) (lf 3187075) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 10000375941) (lf 48933703852041) (lf 6125039683181291503624) (lf 10000375941)) (node (lf 18143619768329) (lf 1794139) (lf 909828290536620064) (lf 18143619768329)) (node (lf 2751782921) (lf 7449960551) (lf 2751782921) (lf 2751782921)) (node (lf 12684992669) (lf 112160655638556) (lf 12684992669) (lf 12684992669))) (node (node (lf 1155085) (lf 119860459299010) (lf 8781397851398063046664) (lf 1155085)) (node (lf 120409073868947) (lf 1843423) (lf 8781442902787499622436) (lf 120409073868947)) (node (lf 24741897609229) (lf 140753327849660) (lf 24741897609229) (lf 24741897609229)) (node (lf 14161584323) (lf 16644735016) (lf 14161584323) (lf 14161584323))) (node (node (lf 1319049) (lf 8707854107422429315212) (lf 828750301761896460) (lf 1319049)) (node (lf 53330676293661) (lf 130307497435301) (lf 936856480538820676) (lf 53330676293661)) (node (lf 12282388627) (lf 3244301) (lf 12282388627) (lf 12282388627)) (node (lf 117111747322053) (lf 16644833376) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 1335443) (lf 40136939708425) (lf 114358605185036) (lf 1335443)) (node (lf 117108525703317) (lf 120960574963908) (lf 747682206444732442) (lf 117108525703317)) (node (lf 88858040197222780681601030) (lf 129207851638955) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 136352328261784) (lf 1116978479695626264) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 13221666949) (lf 114912455598217) (lf 7305631303900850290696) (lf 13221666949)) (node (lf 48929945329673) (lf 999920078253867210) (lf 7674737335355692335136) (lf 48929945329673)) (node (lf 3288670217) (lf 1859763) (lf 3288670217) (lf 3288670217)) (node (lf 12953575607) (lf 1117004868243521564) (lf 12953575607) (lf 12953575607))) (node (node (lf 11610988677) (lf 1679437) (lf 101164197281800) (lf 11610988677)) (node (lf 119859250946194) (lf 1153045214564941984) (lf 936839987864404006) (lf 119859250946194)) (node (lf 8707709976289488486564) (lf 17181819102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15235342531) (lf 136355146186792) (lf 15235342531) (lf 15235342531))) (node (node (lf 1712289) (lf 1712209) (lf 7305676342096147333132) (lf 1712289)) (node (lf 2617548835) (lf 1062975421309026468) (lf 2617548835) (lf 2617548835)) (node (lf 1499191) (lf 3391803) (lf 1499191) (lf 1499191)) (node (lf 125907571875973) (lf 1117004869988352054) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 1089541) (lf 5973286983) (lf 5903588682303826657288) (lf 1089541)) (node (lf 954848893111279762) (lf 120960574849172) (lf 7674584212968361459744) (lf 954848893111279762)) (node (lf 126456052375714) (lf 1062978719843958954) (lf 126456052375714) (lf 126456052375714)) (node (lf 855787295844221098) (lf 1116998270905221144) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 40134926082057) (lf 114362699792520) (lf 8781370829800298774536) (lf 40134926082057)) (node (lf 101715094462613) (lf 14832853197) (lf 1071944679627096096) (lf 101715094462613)) (node (lf 129204227498147) (lf 17181909176) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115691389105) (lf 1117021360918183964) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 95118293049477) (lf 44535388872717) (lf 882780299661443080) (lf 95118293049477)) (node (lf 6936696433977169445004) (lf 15369789635) (lf 909834889216999492) (lf 6936696433977169445004)) (node (lf 7449468967) (lf 2105569) (lf 7449468967) (lf 7449468967)) (node (lf 1613893) (lf 1117015864433705004) (lf 1613893) (lf 1613893))) (node (node (lf 10403094675) (lf 6510223433) (lf 909828289194442764) (lf 10403094675)) (node (lf 15235063971) (lf 131407143526599) (lf 15235063971) (lf 15235063971)) (node (lf 105015642841239) (lf 3244363) (lf 105015642841239) (lf 105015642841239)) (node (lf 125908377182341) (lf 1117015865775882304) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 4630618117) (lf 44535120437257) (lf 6051207670890045292552) (lf 4630618117)) (node (lf 10268893331) (lf 14899888278) (lf 747685504979615776) (lf 10268893331)) (node (lf 22542605918217) (lf 15906676941) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559227) (lf 1117015863091527704) (lf 12953559227) (lf 12953559227))) (node (node (lf 109961364447364) (lf 99739700883462732043010058) (lf 738665111585325064) (lf 109961364447364)) (node (lf 50031738724379) (lf 14832803997) (lf 7231889378995314442276) (lf 50031738724379)) (node (lf 128655344099490) (lf 2105533) (lf 128655344099490) (lf 128655344099490)) (node (lf 9445602263833815416992) (lf 2031656) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 1155209) (lf 130306155323589) (lf 936823495189987336) (lf 1155209)) (node (lf 8117414155484147122316) (lf 15504007331) (lf 114361558040656) (lf 8117414155484147122316)) (node (lf 12953460909) (lf 3178761) (lf 12953460909) (lf 12953460909)) (node (lf 125907571876035) (lf 16644636744) (lf 125907571876035) (lf 125907571876035))) (node (node (lf 12013723795) (lf 14295916739) (lf 6051252714582900473878) (lf 12013723795)) (node (lf 12013887651) (lf 130857387704518) (lf 12013887651) (lf 12013887651)) (node (lf 855784546461073558) (lf 3514795) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 56629748359235) (lf 136354744303688) (lf 56629748359235) (lf 56629748359235))))) (node (node (node (node (lf 1204357) (lf 1646665) (lf 1117021365481586784) (lf 1204357)) (node (lf 86321931657363) (lf 14698569875) (lf 936849887629803542) (lf 86321931657363)) (node (lf 125355399856260) (lf 199018987479082) (lf 125355399856260) (lf 125355399856260)) (node (lf 136352328261814) (lf 3219847) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 11074117765) (lf 5973286921) (lf 6493974564656153624584) (lf 11074117765)) (node (lf 48930482233367) (lf 52232909840411) (lf 936849888300892192) (lf 48930482233367)) (node (lf 26940786647049) (lf 16040943847) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 16644276252) (lf 1564735) (lf 1564735))) (node (node (lf 42334217805837) (lf 128656552321218) (lf 828759097586614280) (lf 42334217805837)) (node (lf 102265051635858) (lf 1827035) (lf 828759099599880230) (lf 102265051635858)) (node (lf 26941055082509) (lf 17248936159) (lf 26941055082509) (lf 26941055082509)) (node (lf 15235326147) (lf 136354072313896) (lf 15235326147) (lf 15235326147))) (node (node (lf 1450121) (lf 8707854109071898083468) (lf 7231844329804901122060) (lf 1450121)) (node (lf 53330676293657) (lf 129757741859012) (lf 936857580050448454) (lf 53330676293657)) (node (lf 12550824099) (lf 3391773) (lf 12550824099) (lf 12550824099)) (node (lf 125907840344261) (lf 2031844) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 1597587) (lf 48933703852103) (lf 12349341728) (lf 1597587)) (node (lf 117108257235077) (lf 120960574963860) (lf 936849887898239002) (lf 117108257235077)) (node (lf 127005875298467) (lf 1071986469458690250) (lf 127005875298467) (lf 127005875298467)) (node (lf 172627486793754) (lf 136349642719256) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 13221798021) (lf 114362699792580) (lf 7453205256490795139080) (lf 13221798021)) (node (lf 48930482233353) (lf 999920078253867162) (lf 891800693055733792) (lf 48930482233353)) (node (lf 1400875) (lf 1728691) (lf 1400875) (lf 1400875)) (node (lf 12819325111) (lf 1117012564825030684) (lf 12819325111) (lf 12819325111))) (node (node (lf 11611119757) (lf 44535388921925) (lf 7305793433487435923464) (lf 11611119757)) (node (lf 18143888236557) (lf 1153045214430625952) (lf 828759099868315690) (lf 18143888236557)) (node (lf 8707709976289488486540) (lf 17181819070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14161633475) (lf 16644407340) (lf 14161633475) (lf 14161633475))) (node (node (lf 1712305) (lf 53331750395977) (lf 828759097855049740) (lf 1712305)) (node (lf 11208532131) (lf 129757741613220) (lf 11208532131) (lf 11208532131)) (node (lf 101717107957911) (lf 3408193) (lf 101717107957911) (lf 101717107957911)) (node (lf 125908377247941) (lf 1117004870659440704) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 872488965) (lf 48933166964745) (lf 7231754255613330292744) (lf 872488965)) (node (lf 954846693886673028) (lf 14967005383) (lf 738678305724858400) (lf 954846693886673028)) (node (lf 15436529831) (lf 15906726117) (lf 15436529831) (lf 15436529831)) (node (lf 855787295844221082) (lf 1117004867975086104) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 9740205143286557491204) (lf 114362699776136) (lf 6125057697579801018376) (lf 9740205143286557491204)) (node (lf 720660063086346376) (lf 14832853149) (lf 6494001601647080685604) (lf 720660063086346376)) (node (lf 129205167038635) (lf 2039992) (lf 129205167038635) (lf 129205167038635)) (node (lf 9445602264933595545776) (lf 136350984929320) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 112710479093893) (lf 1495237412451287052) (lf 7674737322161552801800) (lf 112710479093893)) (node (lf 8117288054694580748428) (lf 15369789603) (lf 936856486981271620) (lf 8117288054694580748428)) (node (lf 3288703017) (lf 2105537) (lf 3288703017) (lf 3288703017)) (node (lf 11953832472922519257092) (lf 1117021361991925804) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 12013707411) (lf 123159329734856) (lf 936849886958714892) (lf 12013707411)) (node (lf 11476983971) (lf 131407143526567) (lf 11476983971) (lf 11476983971)) (node (lf 855785096552530070) (lf 3490125) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 7822338331541218279556) (lf 1117021363334103104) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 10000343173) (lf 5973286981) (lf 828744803935240200) (lf 10000343173)) (node (lf 12282175639) (lf 14094483606) (lf 8191102054232423186464) (lf 12282175639)) (node (lf 2751782949) (lf 15906676909) (lf 2751782949) (lf 2751782949)) (node (lf 12685107373) (lf 1117021360649748504) (lf 12685107373) (lf 12685107373))) (node (node (lf 106507) (lf 120410282221763) (lf 8781388844198808289288) (lf 106507)) (node (lf 102814874558611) (lf 14832738461) (lf 7305676355290286866468) (lf 102814874558611)) (node (lf 1417261) (lf 1941725) (lf 1417261) (lf 1417261)) (node (lf 5033730115) (lf 136352327270440) (lf 5033730115) (lf 5033730115))) (node (node (lf 1319053) (lf 8117504253868195217548) (lf 7453178237092054122508) (lf 1319053)) (node (lf 8117414157133615890572) (lf 15772442819) (lf 999913478834339920) (lf 8117414157133615890572)) (node (lf 12886352044) (lf 3227913) (lf 12886352044) (lf 12886352044)) (node (lf 117111747289283) (lf 16644669516) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 12013756563) (lf 14295916691) (lf 6125039690877872898070) (lf 12013756563)) (node (lf 15235113123) (lf 127008761233574) (lf 15235113123) (lf 15235113123)) (node (lf 106115288719513) (lf 3506539) (lf 106115288719513) (lf 106115288719513)) (node (lf 13490512067) (lf 1117015866581188684) (lf 13490512067) (lf 13490512067))))) (node (node (node (node (lf 1335429) (lf 44535120453701) (lf 136354878750822) (lf 1335429)) (node (lf 117108257235091) (lf 117112149942421) (lf 101165136805910) (lf 117108257235091)) (node (lf 1026915284114751620) (lf 131407411962059) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 136351858475160) (lf 3416479) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 13221601413) (lf 114912455614661) (lf 828750301493461000) (lf 13221601413)) (node (lf 48929945346057) (lf 122610245001371) (lf 101165807894560) (lf 48929945346057)) (node (lf 3288670245) (lf 16040935654) (lf 3288670245) (lf 3288670245)) (node (lf 106115691405495) (lf 1026926278626246684) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 9887652997285959254020) (lf 128657491853515) (lf 8781442887394336833544) (lf 9887652997285959254020)) (node (lf 119857237680274) (lf 1585320401457250336) (lf 1071957877524906022) (lf 119857237680274)) (node (lf 97318390292645) (lf 17248805055) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624729795) (lf 136354475016232) (lf 13624729795) (lf 13624729795))) (node (node (lf 1712265) (lf 5436465227) (lf 7305649320498383061004) (lf 1712265)) (node (lf 12953329817) (lf 129757741858980) (lf 12953329817) (lf 12953329817)) (node (lf 12550824083) (lf 3162407) (lf 12550824083) (lf 12550824083)) (node (lf 125908377215173) (lf 16644882534) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 1597603) (lf 5436416071) (lf 12349390886) (lf 1597603)) (node (lf 117108525670533) (lf 117112082825364) (lf 828752502127362080) (lf 117108525670533)) (node (lf 12215181474) (lf 1071986469458690218) (lf 12215181474) (lf 12215181474)) (node (lf 105015911276715) (lf 16644243480) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 73735) (lf 936859236700815496) (lf 7674566185375712411656) (lf 73735)) (node (lf 88520954929301) (lf 15101305051) (lf 8781541979780278698016) (lf 88520954929301)) (node (lf 58827831877675) (lf 15168323762) (lf 58827831877675) (lf 58827831877675)) (node (lf 175926223028256) (lf 1026943870812553244) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 13758603405) (lf 44535388921869) (lf 7453367386077380771848) (lf 13758603405)) (node (lf 1279039888305635348) (lf 15504023779) (lf 7305703380186586021930) (lf 1279039888305635348)) (node (lf 8707709974640019669132) (lf 17181687998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15235375299) (lf 1116998272247398444) (lf 15235375299) (lf 15235375299))) (node (node (lf 936845490254872712) (lf 5436448841) (lf 7305703363693911605260) (lf 936845490254872712)) (node (lf 11476967587) (lf 7449927719) (lf 11476967587) (lf 11476967587)) (node (lf 105015777091751) (lf 3178821) (lf 105015777091751) (lf 105015777091751)) (node (lf 117111747289221) (lf 1117012567240949824) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 2483101701) (lf 4899528713) (lf 7453115184498247565320) (lf 2483101701)) (node (lf 954848892909928580) (lf 14966907031) (lf 7231871362397781671968) (lf 954848892909928580)) (node (lf 126456052375714) (lf 15906726093) (lf 126456052375714) (lf 126456052375714)) (node (lf 855787295844155546) (lf 1117012564556595224) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 9740205152082650513412) (lf 1663051) (lf 6493992579054663139336) (lf 9740205152082650513412)) (node (lf 828746454143238280) (lf 15101305045) (lf 828753601907441700) (lf 828746454143238280)) (node (lf 128654404575394) (lf 2105581) (lf 128654404575394) (lf 128654404575394)) (node (lf 9445602264933595545760) (lf 13422362664) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 112711552966797) (lf 1495239061920055308) (lf 891787498916200456) (lf 112711552966797)) (node (lf 8117414157133615939732) (lf 15772475619) (lf 1071965575314260038) (lf 8117414157133615939732)) (node (lf 4362477613) (lf 17249018049) (lf 4362477613) (lf 4362477613)) (node (lf 1459208065340948484) (lf 16644522042) (lf 1459208065340948484) (lf 1459208065340948484))) (node (node (lf 14161191059) (lf 1745107) (lf 909804096448970764) (lf 14161191059)) (node (lf 12013854883) (lf 127008828350631) (lf 12013854883) (lf 12013854883)) (node (lf 828762948696850582) (lf 3277145) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8412634141899923931268) (lf 1117004871196311624) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 11074084997) (lf 48933166948361) (lf 5903651732698609958920) (lf 11074084997)) (node (lf 12282159251) (lf 122059885166742) (lf 7231916398394055458848) (lf 12282159251)) (node (lf 26940786663433) (lf 15906480301) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685107357) (lf 136349911154716) (lf 12685107357) (lf 12685107357))) (node (node (lf 221195) (lf 129206375243971) (lf 6494001586253917896712) (lf 221195)) (node (lf 120407060603027) (lf 1826911) (lf 828759099465662500) (lf 120407060603027)) (node (lf 26941055131685) (lf 1941693) (lf 26941055131685) (lf 26941055131685)) (node (lf 13356277955) (lf 136352864206888) (lf 13356277955) (lf 13356277955))) (node (node (lf 1450125) (lf 8707800064226900869260) (lf 6051252709085342334988) (lf 1450125)) (node (lf 35736342732825) (lf 15772442787) (lf 7674737355146901635140) (lf 35736342732825)) (node (lf 12550856883) (lf 3260681) (lf 12550856883) (lf 12550856883)) (node (lf 125907840311491) (lf 2031828) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 14161240211) (lf 1794259) (lf 828750302432985110) (lf 14161240211)) (node (lf 125905692565667) (lf 843849) (lf 125905692565667) (lf 125905692565667)) (node (lf 136902151184567) (lf 3285391) (lf 136902151184567) (lf 136902151184567)) (node (lf 15503794375) (lf 136354744336460) (lf 15503794375) (lf 15503794375))))) (node (node (node (node (lf 1597573) (lf 4899528773) (lf 136355147186282) (lf 1597573)) (node (lf 117108525670547) (lf 121510330671253) (lf 6125039693076896153626) (lf 117108525670547)) (node (lf 56628540153895) (lf 131407411962027) (lf 56628540153895) (lf 56628540153895)) (node (lf 1116998273120780440) (lf 1026906487148216344) (lf 1116998273120780440) (lf 1116998273120780440))) (node (node (lf 11074183301) (lf 110514274869385) (lf 7231844327605877866504) (lf 11074183301)) (node (lf 48930482233365) (lf 120410684874907) (lf 8781532972581023940640) (lf 48930482233365)) (node (lf 2751766537) (lf 1859795) (lf 2751766537) (lf 2751766537)) (node (lf 12953575611) (lf 1116998271173656604) (lf 12953575611) (lf 12953575611))) (node (node (lf 9887797121270128132100) (lf 128657491845314) (lf 936849886690279432) (lf 9887797121270128132100)) (node (lf 119859250954395) (lf 1153045214564942032) (lf 882796792335859750) (lf 119859250954395)) (node (lf 97318390292621) (lf 16040845503) (lf 97318390292621) (lf 97318390292621)) (node (lf 14161600707) (lf 16644866088) (lf 14161600707) (lf 14161600707))) (node (node (lf 1450145) (lf 6375989323) (lf 747674509863337996) (lf 1450145)) (node (lf 1008911880453062808) (lf 125909249589412) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 837769598262853778) (lf 3211559) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117111478853765) (lf 16644915306) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 106663500726404) (lf 44535120453641) (lf 114360618450986) (lf 106663500726404)) (node (lf 702645114753925252) (lf 990909030104334484) (lf 7231862355198526914592) (lf 702645114753925252)) (node (lf 15436406946) (lf 1071986469458493610) (lf 15436406946) (lf 15436406946)) (node (lf 102816351084699) (lf 1026926278357811224) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 319495) (lf 110514207752328) (lf 720650713075810312) (lf 319495)) (node (lf 84122774184073) (lf 14832853205) (lf 936836689329520672) (lf 84122774184073)) (node (lf 102815948431523) (lf 2097401) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691421881) (lf 1117015863359963164) (lf 106115691421881) (lf 106115691421881))) (node (node (lf 13758734477) (lf 42336231399437) (lf 7674728314962298044424) (lf 13758734477)) (node (lf 86322065875085) (lf 15772459235) (lf 936849889374634032) (lf 86322065875085)) (node (lf 8707709976289488437388) (lf 2105593) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8338874188302428700867) (lf 1117004869317263404) (lf 8338874188302428700867) (lf 8338874188302428700867))) (node (node (lf 10134659219) (lf 6510223437) (lf 882806691430170636) (lf 10134659219)) (node (lf 12013838499) (lf 6912794663) (lf 12013838499) (lf 12013838499)) (node (lf 105015777091735) (lf 3227973) (lf 105015777091735) (lf 105015777091735)) (node (lf 125907840311429) (lf 1026943873228472384) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 2483134469) (lf 48933703852101) (lf 7674476113383164837896) (lf 2483134469)) (node (lf 954848893111279748) (lf 14899888326) (lf 7453232291282698944544) (lf 954848893111279748)) (node (lf 26940786663461) (lf 15906726061) (lf 26940786663461) (lf 26940786663461)) (node (lf 846779546229620890) (lf 1026943870544117784) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13490135177) (lf 58829979623499) (lf 828752500516749320) (lf 13490135177)) (node (lf 50029725442067) (lf 14832804045) (lf 8781397866791225835556) (lf 50029725442067)) (node (lf 1053944578930204834) (lf 2105565) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9445602264933595480224) (lf 15435874344) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 918828892453707908) (lf 112713566560397) (lf 7674755336560062316552) (lf 918828892453707908)) (node (lf 8117414157133615939724) (lf 15504007363) (lf 936859785516154954) (lf 8117414157133615939724)) (node (lf 4362477609) (lf 3162371) (lf 4362477609) (lf 4362477609)) (node (lf 117111478853827) (lf 16644571200) (lf 117111478853827) (lf 117111478853827))) (node (node (lf 10403111059) (lf 14698586323) (lf 936849887495585812) (lf 10403111059)) (node (lf 15235080355) (lf 131407143297191) (lf 15235080355) (lf 15235080355)) (node (lf 855785096552431766) (lf 3408225) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8412670170696942895236) (lf 1117015866312753224) (lf 8412670170696942895236) (lf 8412670170696942895236)))) (node (node (node (lf 13221568645) (lf 4899512329) (lf 6051252706886319079432) (lf 13221568645)) (node (lf 100065759912082) (lf 189121973256216) (lf 882806692772347936) (lf 100065759912082)) (node (lf 3288670247) (lf 1957999) (lf 3288670247) (lf 3288670247)) (node (lf 12953559213) (lf 109961632350236) (lf 12953559213) (lf 12953559213))) (node (node (lf 614411) (lf 129207314784459) (lf 828753600028393480) (lf 614411)) (node (lf 120409073885339) (lf 15101321435) (lf 7305703376888051138596) (lf 120409073885339)) (node (lf 26941055131661) (lf 1810621) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624713411) (lf 136353132675112) (lf 13624713411) (lf 13624713411))) (node (node (lf 1712269) (lf 8707854109071898132620) (lf 6125039685380314759180) (lf 1712269)) (node (lf 53328528777241) (lf 125909316706469) (lf 891820484265033796) (lf 53328528777241)) (node (lf 12282388643) (lf 3195149) (lf 12282388643) (lf 12282388643)) (node (lf 125908377182403) (lf 16644784218) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 7748434236364146507923) (lf 1728707) (lf 8781370837496880168982) (lf 7748434236364146507923)) (node (lf 125905692565637) (lf 843817) (lf 125905692565637) (lf 125905692565637)) (node (lf 136901614297241) (lf 3252619) (lf 136901614297241) (lf 136901614297241)) (node (lf 15503777987) (lf 1117015867520712794) (lf 15503777987) (lf 15503777987))))))
set_option maxRecDepth 524288 in
private def p11131 : Prog := (q (q (ReplayFast.packedGroup 6 0xf2a0e5c1cb0481081e103845484d70ef41e2826b077d0476091832c822f045c21b811d096905ae0b5829a825b0f5409683e68247057c091458b84fa162a08bc1170b79048e0b0800e822f048c08b843e8b8b0a040b0832c8b870ae413d800f010e0a2a2e0c0c901b116fe02a825e82ef026c0bb45bd8986047422145bb82ce070203ac07300e90afe15d82be8b170acc15441cf84fe073a155c32d00f20a6a141c283055515c60d082cf062e04cc186858b017e0acc2b883470329162e167831702660c442dd858b048116ee167831702660c440d08055057615d42b1823d029a03f4033800f0176035a2dcc09f053516de15c828a833b067428bc55707c50b5e19682d70a2d16d62ab83e08b6707f411545b185c600ac08045af84fe07ec0e745ad84fe0cb20cec557033916ae01280d88b53158417145a382da064229ac27d065914ae0bd853483df0b0c295419d833a0f72029c2bb0632001c02981ef0b45169e2d28190809b01a4026430386420c0a2cac2fd07c9064e2d28192833b16840f881df04ea16640ce85a5001e02ec2ca45a582c6059400740d581aa016c06c45a3848e09822d0c2b90a31167e27581008b3b05740d581928b370b34173459982c60b4c1964547855e151a16cc2d90659165e0f682628b2b04d40cb4593805207d213bc2af04ee16460158027051d15de2bb8134809b0aec026457785a615da299c2eb05ca07bc299458f833205740d281928b1b071412142318456007c118439781c203741cb435186a20e92282c289051606fc2824531856e07b4298458b837e0b8a2c4c281001d161e04c800e8b0b05cc2c1c0770189160604f829c8aff003c0b2857d85020cb203fc09d050201fa2bdc18d069915e600381028aef03b4174457583de112607f82e8871f00ac0a7435181be0e3a11cc103029d074e00a81d2842b06ec11c4047862e112200bc017008d083610a820c843f085410f42c986a20b22295c2b30a5515be1a9856e8ae70d3c1a5457185560cac0cb456f83520d2a2b6c2410a1515ae167831305c9154613e82c3052d152e16185288a93009c04a454385fa101229fc2cd05f114761fc8301078d145e16c800e891303cc09a411581d60452224c133029103d607a810e854b0a9406241c986a20722111c54303e5086e193828e841b083422440478286011a084c0e902110846108821b0895087e10f822309bd119e24480cb08cd115e13a8548882f115c12784168893081c227441b859a0b921bac32705350d7615b8538866709d415b853e83030604199417f82fe0cca14fc35d06ea0a7a1bfc4490146106a1b8c1a10a9506de0d38199036d047608e811909790b1e18d82ea84cf0b3417d42658336064a0e9c267054606ec12781d28127024c04782b9051108e6132824b03a708e40e9836f06e1095e12b81bf04810b0607a810c839b09fc0e6832c844b07c401382e882e30b041bf851706a2156c1648551058e02b40b88275052e0a2428e82248a9b06642a6456984ea0cb22b3c01b00710de60d483788acb09f415485450539158e0d0831d00aa052a2b0c1d903d2003a2afc02500ad157616681fd05f5154613a855084bf0aec12f455b856a14e21aac355065d0de61a9834c86b70b3419642c985820b22009c01300660d6c1bc4559867e06e22abc34f065d03ee079810e81f303e407d832c8aab03ac087455383020cc22a8c2c105310dae03d80c8835b0dac0d6454f8056003a2a6c1a502ba06422a5c2bb00aa036a2a4c2b50511025e03880c28123025c00180908a8f09dc1444545838a08022a1c2af04ee0a2a2a0c277051d14fe0f5828e8a7b079429dc275051914e613a828a8a6f07ac1744535813605ca277c13309dd08fe158823f055114ce169800e8a630234147452f85a60b44007452d84ee0aa2295c0bf0a5309f4155452782660c32292c0030201148e16a830a8a4309f4154451f80ee030a15fc31d04c10ab613e82ad057e0aa2285c3130a1500d6275803481a70b74069451d85e20cb228dc2b90681072616082c6838f07240e3832c8a3309d4144451786a20b041a640b1804e01bc058808e8a2b0c541884513859e0b8a288c3530695143e15b83408a1b09d40f0450b859e0c42278c2b705150e16275810283870c5c0a4407580ea0cb20e0c1c303820cb21bfc35105820d221bec02709e10de601d837e806b009c080402d805a00d2019c02d006504260178108808f00ec02340458076011211cc03f04710d8e1c2836286e70de41b9437586fa0dd227cc02709f105be058816e8a130c641a040ad815a140a069c2db001d0346069833f01a1141e02e814c8a0b01c4007438383fa0a6a1bfc013008d0dbe1bf836e870303b40a5416f80de05ba1adc35b06c10da61c2836882df05bc04f435b86fe0d6a1afc38306bd0d961c083648a0701bc04f450181d6043227fc007001a040227ec17b0136057c0b941e183c203de15b828881eb03d407b832c809b013413140cd817203320bec35502fa0cc227dc4eb001d0db613a82b901120a2a1abc07b065900060e9800106da0e041ab44f980e6023a27bc1c5048113d60e2824689e701bc04744f1811e002408144ef8336065a276c353033e0d02275c0ef01e20cb2112c22509d306f410044e780fa031213dc27904f6003a272c0f3022909b6136827107f5) (q (ReplayFast.packedGroup 6 0x1602268c27f0b710de60f58378898702641f044b180be053a24cc05b0295124e18e850e8437077410d44798a5e16b2133c2cd03fa1714133810b0ac2166c2e8822e88e30b0c157856488df0a042e644158632105222dc2c30a410de615c831906661064043837885530c6c15443798b920b8c193837888830b3c2e2443d824615a220bc2eb05ca07c429744138652104a20ac2eb03ba14ca209c5b105c90f8616882f087af075c2e1429d84ea0a7208ec27b02390f56010814e876702040a64279832a14120f6c2b703da0a2c14481db089507b615b827904f6112c0f6829080470524011814a86f3083414741c9813a07221bbc1a101af015415d80d6826f03e409b43758b0605e21b4c32506950c5618a850e86c709d416b40a381460d8c24980a508f10d8e051841e849b0d8c1b4824d049611ba1b4c4d104a211c215ec2bd082e092c128841486c711cc26b824f09a50cfe2dd81f485e7068417943398a0e052217dc2c306f10bd62ab851c85e70c7402a814c81a7034c19642d986460da2162c2af05b102ee18b8340810702ec04142bd8882104a138c2af0a8106ce0d08055063a053a0cfc0290b5506660cc81b283170ca419582c105f504362cc857e81d70b4c07582e480730074075810d0aaa00e417a819f037a130a01cc0eb003a04340e4818b01d6043404d8038807f0c6c0a5403b807600fc22d41c985360dd419585ad098506b6225828c83470e0c13f8588833f007408182cd0ba1062e2aa818b01d6067c17985d0833f068c00e819f0aa9068e2aa818b01d60bd42e8418b803a155407581a3003a03ac280818b0b8a10f20d1c2cd0205062e0b0818a833f03ac29f810282ab0ecc0aa83ba8317158408140958a92025417440238046040a068c31705ba04c418640cd814a12c2061c0a50931020e04180d0817315f419382b2810313740e480c30342066c0cf833f01720e8c1eb83e101c202041bb82c504e209bc1ec83db0a1a0f72040c3d507460f5c1f080e106c60334040853907b902e60cf81c9057a0ce406183df07c20d340d181a107460f5c07081ad03360f540d083a30172062a26ec339065d0c16091800f05ba15a2066c3df019a0e8a0e4c33f03910bc61008374855309742d440c38342066c13e833f06720b0c2f0854b01860aa428f830505e20a72229c27d0586114a178c2f10649114e294851f0531030e13e854b01860cb216cc27d058617842e382d90a3e0a742b283230b19112e042808b001d01de0b080768323066c0c84313815e13ca16cc2af0a590a961898512843b09d4152421782be0b62106c02709f5081610682050896087410b845288971374110844a840b081426f44e385860abc2a8858d0a591386087855505a60b9225cc59d02ba06ac2c244b7859a0aca102c20509c50986158831904760774130445580f2059a228c29b00de16e2227c0f502e906ce0d381b2889b0c4c228423f858609f411f41b583c610620d9c353036a019c0d94441889e09342264263828604fc25c425b84c60ac4123825a818b01c406242578622095c0a643f98a860fe201cc01d007110ce18b8133033605321e8c4330882049c25b40778b1e15340d2807701f605e21e7c00b000e023a10cc3d104de0f3a102c2050432115221ac2db0b5902860508434896b09d42be44b386360ba2252c31702660c4223ec31d0b7d11661978182887b03ac21e40f381e614040a64451859e0ba209ac13904ca04d2019c0ab006510fe07c8138887b07042a744378342012c06d4205840a114410784e0840b08141048458886b129421280a508f902560148094823710d4090811b086d10d625a8127087d10ce08d81210875030e03d80c2823f10cc259811f086612cc21a4433824a049c08d843c823f047c21945e783ca166a2f2c1e50a3112ce0908129024e12ca17cc2d505f114ce18c85328bc70034005816684370c6417140b5810a026405a4193856e07ac10d82b28183066c060812f0b4d030600780c10325112618d81f10891011e099819b0a0e011a2f0c2c306910b2603181b88393072403482c88bbf019c0a745dd85aa0c8c186451b8342146a17cc32305f1176e0108056832b065429c458b86360b922bec2b703d60a22261c57d001d072e13e81ca890b09d404d829a89030cec19f814a88730ae42c542a58ab60ad40cac0290511064618b8133032a0644194807b054a0c4220cc31905d5101615c828e878f0f1c092811b09850f1e25e811f09690dfe1e382ff080902861bf80ab01421212051c0a301561202051c439014610622ecc009011d175e03a808e8bab0a8406245d38006174a082c02b001e077c08245d3801607d22ddc00d001616ea2e8c01d020604042e7c31b05c503ce079810c89e7006c27945c7855e152a082c02b0209162e13d82888aeb0a0414d45278586162a240c0a109010da616a852683170da40c54527862e149a17bc2f7021d0afe02a82be8a6f0c742ba42b3863214da023c19b008d0a0e159828284bb0c6c2e3425b84ba0cec12d4171856a05c20f9c02903e5007e00f8038840f087c10384508b9b0274100829a8b9702740ba457d824615f20b9c32b02e5172616881df05c5171e16980fd05c916f60f58262850702f414145b1865203bc2d8458780ee027a292c0090a490f9e0df800e877b161c059412d825a) (ReplayFast.packedGroup 6 0xe7a08bc0a1022e049a094c539066e0cc2093c5570715049616a83f2824707941f0411f862e0552089c2cf0721044613f81c6821b0ac411d410b8a72041e19b832e820309d41eb409580e60ca41958337066a0254086828881df178c21a40ed80160264100857481d70c841e940d9831205d2067c353036d030e2ab838c81830ec41d582370751020e14c839a80a70b44174404d804201c4067808e8083072c02940398186108200ec557003a00e4175833b0bca0f0201cc557003a07941e0401d803a155c2f383dc803b00e400e804d063e020c0ad80410a21020e2ab804d063e00e400e811f01060d2c089816d0352054c22181270979020e19a84e0809b15ac00e8083064a0132041c56b007200740ad832507a215bc089404d809a04a4092843a809b111409384c08083056c2b781b10226046a01cc557036a15ac00e825d01020b1c2c5831b03a207a40f281d90ac20b341f2810f00720ce4020812b028e047c1e483bf06060dec1b9825304aa08d41cb826f055a0f1201cc31b04ba02042c582cd021e15ac01f814d0782046c026831f00720d4c03381890306020c06040398696069c0d58458803b00dc01c80d9045200742b58557030a0624085817681b30074175833b0bca155c1ee4039803a00e406c82e70b360b4c08740d98072016400e81b50ad6155c11481e900c6018401f848901b20cd419d83f70596054c26784bd0996086423540d985ca106c0758327022100fe04083948073016400e81b50ad6155c2ae83e500ca018c19283c701b20efc113858d0499007601b803f0072157400e80650a5e0aa407682a505c60c9419a834902020a4c11540ed807e007429780390aba155c11381e303b2158407780ed024614d42b683250ade06140834123807e00740ec856101da03bc0f182270a5e00e42ae8557031214d42b68325020f03641f2403f807e089c16f82aa81b3103417682ee807f00e401f83fd054a002c2ae855700b20194292831b04b6090c06bc059017f0f94206824d077e041c1f4403f801600e400e8557017e02740918179006e0a9402c80630312002409c81af007e149205fc557006e061205ec1bf044613da03ec52f05c9014e27b8296809b0c941e8403d809a0dc40d080d700e2014c179803d01f9014e02683710342035c038805500a603f40ee8261057e07340c7836a80a701341b881a101ae01c403e80bd00a614bc25981dd001e04bc06440bd8366068402680d706e201c403e80bf04ae10fa026c0bd009a01f4167807480fb01f4167853701fa0fc4007407d83ba08f2026c04d03420aec02a80d9017a0b3c107807d06ad02f602a82bb0342084c200804d048e097420a80bd050603641a2806700e604d42b1404d86360774026421380d211f2107c0fd0565012e19b83350342012c2ef8436841700142ec40ff81fe083c216820b085d083e1078213095d03fe2548429044212aa07ec0ff01fa003a229c0ef08a9113e01580250299081e1008206888313bc19484a4821b09d40ef81f1021910f60fe845085270a4c27540db80ce036a0fbc00303ed09ee13d828c88730cdc2ac4327864e0b4407d441584ba003c07f841481f7048c07d800e88670c6c07f840783e20baa118c31b05a603f417441c989d603e2085c55d021607f42d982310392158203fc16100fd05060a084cc88030aec28443fd82c2172a1fbc335067a06e21ebc3f707ad067e15c808d033e10121fbc08d03ce101211ec23d057d0fd627881f505190fce16d82f081f303e419c4173813615bc0d4817287af0f5c21c43f182620bca1f7c20d07db00342bc404f809e10ca150c2a109ed0d3614581950512174c0474265801611ba10fc2db043d066e16684c281eb03d40bc419183220d3207dc09d089d03060ae81ab0336030413280fb09710fae226844107990cb613a81ac85ef0c9c196840482ef0c942b7417389fa05dc0b982f705350f8613a81df0b9a0f360f8838783be0e1a0d2c2b9000602342e04139834a04e21d7c31b09d90e9e031814e872b0c6c0a742ab85020aaa1c9c2cf0ad10dd609c833884cb0dd413240fb81f6168a153c1cd057d095e03582a708f90556098825682a7054c0aa4299872a08dc1c9415789ce160c14c415382ae054a1ccc3fd080208dc20342c387d60fcc11b83ec84fb149c161827c82a7054c1e6422f845601941174391864e0b6c0fa828e862315b40df850a861f0904188427d8b1a09f2186c30d061e0b6c1204389855e114a06ec0dd0712038c1d74389872203741d3426d87320e22128c26d04a1037606f80dd07e10e661cc80e10721087e11e8514838f071c14d421982820862108c4f50b72002c1234207840e087c10843c385aa15a20fbc00b03ed0eb6144833b05d109461fa826f07ed004e1288012874b07ac1394397877e08dc1e142ef89aa0bbc2624175821e05d21c3c52f0879092e21f82f28477116c2a5823b017a003a0cbc24b04a211d2044c0890336065c22543518336065e0b1812f018b03140cb42b380ce06ca0a6c1390299064e0c982b3065b0234043852e850b15442a2845a83e707cc1cb835107dd086e16683e0807b0b4410d403b807a00ea023c317008d07ce1d2838701c60eb20e0c32d03820a140f944d1801607fc26844d383fa09d4228853a8593018416441a7834e0da213ec27d0506))) (q (q (ReplayFast.packedGroup 6 0xa2011c08106a6124c024815900450126019800104ea0cec18d8195067e0a22011c08100b2000413a84990292012427580230072026404280b28073003c0b38478802b00040c2808100ca0d4c2498171006609d40cc843f058a031c122803900ce016c00a848106360d3201cc25104e606e402e848b09ae017c01c8472802b020400a406582e200040c380dd01ce102a02fc27304a2128a01bc381029d00ce019803703ca0f8a019c03300020d540c0403780e214ec01b85470b4200cc2868001079e017c120823309a6045428c83370aa6061c28680d680bf168401980370a760df413a8027012601bc1e780710002146419b8553030e115c07385470a1a090403b805f00ca028203bc53b0b4200cc01b84f9072501c61aa80710066146419b80010102061421c82c9015501c60ac85a10a76151c0198037028a018c0138519066e000413a84570a1a039c2a98187079e024c120806f0142017c285807080bf061c073808301ba128201bc519066e00cc000805f0aa6000401984d30a320cec286853b0b4200dc02e83b309ca017c2a383cf04820174035809680bf056401bc0810a320cec29d8337000200cc2698149029e139402c805b0a06045c01b8355030a045a01bc553030d00ce286808104ea0db403b85190a76151c19d808500fe091401b8033065a08c41a883ef009500ce19d808103f602dc1f6814f00be00ca01bc1590a1a017403b85190676000404080f300d600dc0fe854700fe09142ab8097830602fa01bc06b00ee00dc116407f80ee151c286807f01230034028407f80ee0cb403b81fb045d01de0f2851680a30c5c16e805080e30c5c08180f100a304c4187402980ce02ca000c00100520f8a025c0f906e90006000856900ea0144025831b00e202741e682ea80e300042b480750435014604d821a809700042b482df00960b4413a835b00520624038805104e203f403b80c700fd01c616f82f680a3012c03a80010ad202c410d404b800209d41ad856905a60b4421980fa808b116c04184d6805300a419a832e80530204083834f0681000619480290b9e000201cc0cb01810006014816102be0574000808104ea14ec14483ef06760dd2014c02902be058400783cd03ae0bd2016c161079900a60af815d0002001c0408275032a0cec15c844f065a14ec27c8374802b019c24c400184ea00040af8161002a00a401683e7001e07142428092805b0004194815f02c200540148317010209d4185800f005a0a1c0de80bb06860a5a016c00102c20c5c194801504ea00b417183ee805b0004194802902be058400785af07d60bd2014c015005203a40008015062e0ca411283e2802b000400a83290892042c1f1401d862e020428d8051034a09dc0254015862e005400e804b0a350076000815f02c2020400a800f005a06f40388485003a156c02280e707b2037401c407184ea05ac09440458002057c0b08015001e00741f5817d0a3900e618b8045007203fa022c06b096100e602c83a6805b00040af827a803b075c29d40158002057c13d800102be05841e68102800300042b482db05ba0f0c29d8539066e005404e800f03ce0b3c19783f8802b000413a85b70a7615a4092801d03ce034a009c3c30ad20b3c1fc4001814615a416e82db0122040403882cf07860c5c13a813b07de043c22580d3002200a400d8021032a087404680f707660cdc04b8307061203d4198806b000205bc2b9400184ea039c167816905360494101812f002600540938039019a0544084836706ca0d7c1ac802d08220af4000804481eb039c0c480dd081a127c24684250942118408c824f077d028e2b48091014603d2080c08104ea112c069808d0255028e16d82cf05ba0f0c13a810f07de112c06980a30052006c0928207076a05bc08d40f582fa02442b482dd05b60f0c13a852b0146159c0698029040e0f62051c08104ea04040ac812a812315a416e83c3013a028c0d48090814715a404382cf01e9004e051845d083e123c0098490825f115c0f94071862e09d42778133089601c4026820d076504ae18b83cf041a0f5404740f5813a002c004827505ea00740d6851907060cdc19780d881d3041c28c40e187760e7407083c481bf0d6c06c4091821e05e200ec01d012203a40bf83e2803b04bc00e4091812201fc140809d070601dc17d80c681b302740b0800901b10246048809d05020e0c06f80e9013a0a040b081a901e903a604e800905020e0c0b0855701b1037606e826c81230bd406f809d02c202440f5821b0381037e00580090896037c074812b025f0b7c2e2412b8012000c08180e9813a05fc0048003034600741bf40df850205840fb835b04c902de16881ce815701a411940758aae099c01dc3e505fe0ee2019c059045900be0a6812e80330b54268827506ba0f0c15b8195041601d42d28166802b09d400a80c30b6a04ac06f8033000300ec2138421083a10b4208842b003200bc0748215037602dc0004033823200cc24a845f090e125c01c81d3052a126a019c0ab08cd005615e8119002a05540ad80ab053e00ca0adc49508be093c24b4155898e065c264407980f2027a0a9c2750a7613a414d414d879e0802097c12f0121007e00f8567052104e603782f100e904d612c8272825f09d42284039807211ea066c431019a11fa095c3a103c2) (ReplayFast.packedGroup 6 0xa540144007850e0cec002821b05c50016002800104ea001c21e8085011607f40c582d6800f155c01d40058a7a145a000c517000a000413a832f066a0cdc209851906b6048a002c00700120012003c51704ea001c00681df03ca00ac1668217023900362d080070a2e09d4006833b0bca0a3c2eb82cd0049003613a80010a2e001c2cf82e9059a14ec2d080070a2e023c03a8264800f145c13a81f1006a145c03a851703e201140138419043a00040108042800b145c000802d000a001c0f8821d065a030c023801b004e008404680e701ba00fc0068269002a062413580310849003606e80e703e2113400880070092092418c8037096e08041f2806b0aee0c94006801d0096075401c836f0846104420f8361002d012e24e84a708c6098c075400d895a0034075404984e6002a023c02d008b145c0f8853a805b145c13a8045008e0124202802d01be0f32024c517008e0ccc2ad803f0002015c02140478a2e09d4023807306b6011c02280d8808f011428b808f06f2145c000804707d613fc1824047808a023c000819d0a2e011c1c38456808f000401f827504e609440968137081d01161b6803f0a2e000425a805702e2010e139804184a2002a01fc0750a2d00a6139825109ae136c151848a804b00a401283b6807b07941d2401d83f2007201cc209003900c6018801c80270abc0094015856e0052005c00b0811003601c800d08d204f4236400d801a050201cc4bb08ca04fc25f4037856e165a01ac08d080900ce102822d003900ae2ca801c80530bf400e4025860200762ab83d88033149413a84eb006a04141464015863216f2009c55707bd003609f81430975002e1ed83a300860f2a004c17b02e5000e01980010102002418b800d01de000c15c836d0016004c2c3801501b6007402a814702261774238830e802b004c001836d00120c5c000800d01de09d40468087009a003c10681310765004e04080030012000400680ef04ea067c2e38013010e003c10683f100a1004e15c80d48017020400182b90012000400680ef04ea002c009819f0b8e0244007808701a9004e004831700060db4000800d01de020413a80150026101200ac08d010e013401b800e8027002c040800305720024000800d01de00cc00e8113067e15a403d816701fa04c40e1400b800609d40d9803d0a620e12001c00900160f0c00180010066003407782d506460344007807b0b8e0be418b852300e6004c00c84f68027003c00a832c801702040048001001a03bc13a83890052004c0058025089500a600680090006000401980ef04ea00bc1fa8153059e01e42b4402589d60b7408f400b80060004004800d01de0c5c019808104ea0fd40e4800a802b07b405e82aa8027000401980090aae003407780130ad20c5c04082750a76072409c816680270b3c16a83f8800700cc2ab800900020034002800302ce004a006c00902660b640198001010209d400682b7062a08fc027821f09d616442d3820103da170c1a2801505390036004800d0066155c16c857107f100562c184ef02ca027a006c2750012011c275800d055e171c13c845a801b00240998033010209d4006833705160a2406283110b260ca40df84a4801b04cc18b8191061a0d1c0ab80410881002e07680388013155c000827500120db4005827d03de14c412584eb0219002e004836d057205c4019800104ea002c0c3800d00d200541288245008a16dc05680610047120c22380a509b100360048171006600941398023007a0032012c00906da00040058187057205c4019801504a2091402f804509ae0b0c071840307fe08dc1fd402382e200cc13a827306e20ddc2b181b3010e083406481db031e0a9a006c06b0012002c1b681710066000400a8251001900561b6800104ea0c7402a821104bd00360c382450732135a005c009057200cc1d7851c80130054011800d02e200cc0008275001207b4012800b00d6018c0c182c104a2103402f844702420382005c015001600940b8802b009200a4019833b026a14e4057806c805300540058023001200a401581ed09c6091401f80810471012600a8023001207b400584e3048a00ac01f8029010209d4144833b047100fe00480290132003c040831b0a5e077c05b814b0ad214ec14a80950af500ae00a800b0046002401481ed006609d414d802b037a16942bf81f506b60bc2015c275002a0a6c011800900160a240d68337090204440ff818d06d1009603380150016008c004802903da138c0068245006601a403080248053020413a8007032a0cb419d838e804b0bd40f68001007e14040c180b5001e077c05b81ff012d00360ac80e5019d002e00a802300120094019800d0052002c0cd857e80530c6c00480250b92003a012c007004a0cb2006c03305e900260198275000a0024006859902c60fd40448363055e0a12011c015010209d402481c90046000402e802b009200cc040827500b214ec025802905e9016602c85bb004a016c22583bc80bb09d421f402b809200cc000808104ea0ecc0a584eb00c6017429d835d00560cfc16f81830ad202d40b34049863a012202ec08b04ea13ac081802984ea000404284eb011600e2011c0330002020413a8353092610fc02484ed00460ecc24084eb0052022c042803907dd00a6031853b00560cfc16f856908a6)) (q (ReplayFast.packedGroup 3 0x14003855b0666094413984770012111c05484d88013018400285570186001c2ad833304a209cc23b84a3014e1362003c003000e002428c82e105be104c2b44009817205c42ab8005000e1464004827304a2000c2af800a8013155c00281710002064c128827306da002400380c3003e06140114009801a002419e8406801b002419e806f00f9002613a800903e201bc0ef800f002205c4006401186360722006c557001207ac01e80010a060db42ed80050081002628c8007800a000413a833b05720a1c00383ad00a60b4c166844b005d001e00382b9016201bc14382b700260ad40028557062609cc01985d50542) (ReplayFast.packedGroup 1 0xaae0f742ab8001000a1472000c00100060062000c007000214e419d800505ca066c20b40018aae00040c285570186))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11131 : (runProg 5 (evenMask 217) (s11131,get4 s11131 0) p11131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h58 h61 h64 h72 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s11131 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1814 u67 67) u103 103),(R (R Z5826 u50 50) u60 60),(R u1 Z18 1)⟩,⟨Z440,(R u121 (R u107 Z2125 107) 121),(R Z7211 u108 108),Z440⟩,⟨(R (R Z911 u84 84) u90 90),(R u56 (R u52 Z2685 52) 56),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3866,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z66 65),Z1836,Z6780,(R u65 Z66 65)⟩,⟨Z551,Z2295,(R Z7447 u28 28),Z551⟩,⟨(R u52 Z980 52),(R u56 Z2826 56),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u126 Z1546 126),(R (R Z4941 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z247,(R (R Z1919 u69 69) u103 103),Z6817,Z247⟩,⟨Z644,(R u127 (R u107 Z2433 107) 127),Z7521,Z644⟩,⟨Z1082,(R u126 (R (R Z3210 u122 122) u125 125) 126),Z1082,Z1082⟩,⟨(R u65 Z1694 65),(R (R (R Z5155 u42 42) u60 60) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z1975,(R Z6936 u28 28),(R u72 (R u71 Z365 71) 72)⟩,⟨Z774,Z2605,(R Z7808 u108 108),Z774⟩,⟨(R u121 Z1277 121),Z3375,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1749,(R (R (R Z5401 u26 26) u60 60) u90 90),Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1822,(R u58 Z6081 58),(R u65 Z31 65)⟩,⟨Z479,(R (R Z2183 u108 108) u122 122),(R Z7328 u108 108),Z479⟩,⟨Z938,Z2764,Z938,Z938⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4749 u60 60),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1857,Z6786,(R u65 Z70 65)⟩,⟨Z561,(R Z2342 u125 125),Z7469,Z561⟩,⟨(R u52 Z989 52),(R u121 Z2962 121),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u127 Z1586 127),(R Z5010 u60 60),(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨(R u72 Z285 72),Z1924,(R (R Z6844 u28 28) u108 108),(R u72 Z285 72)⟩,⟨(R (R Z651 u69 69) u79 79),(R Z2503 u108 108),(R Z7623 u108 108),(R (R Z651 u69 69) u79 79)⟩,⟨Z1124,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z1124,Z1124⟩,⟨(R u65 Z1701 65),(R (R Z5188 u60 60) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z2030,Z6975,(R u72 (R u71 Z369 71) 72)⟩,⟨(R u1 Z814 1),(R Z2611 u122 122),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1341,Z3591,Z1341,Z1341⟩,⟨Z1754,(R Z5462 u60 60),Z1754,Z1754⟩⟩⟩,⟨⟨⟨Z35,(R u52 Z1826 52),Z6716,Z35⟩,⟨(R Z489 u90 90),(R (R Z2188 u108 108) u122 122),Z7406,(R Z489 u90 90)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z2770 u125 125),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1495 u125 125),(R Z4836 u60 60),(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨Z161,(R (R Z1869 u108 108) u116 116),Z6792,Z161⟩,⟨Z575,(R u126 Z2382 126),(R Z7485 u108 108),Z575⟩,⟨Z1056,(R (R (R Z3120 u108 108) u122 122) u123 123),Z1056,Z1056⟩,⟨Z1637,(R Z5052 u60 60),Z1637,Z1637⟩⟩,⟨⟨Z290,Z1937,(R Z6859 u108 108),Z290⟩,⟨Z699,(R u121 Z2541 121),(R Z7742 u28 28),Z699⟩,⟨(R u7 Z1148 7),(R u127 (R u126 Z3293 126) 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1712,(R Z5296 u60 60),Z1712,Z1712⟩⟩,⟨⟨(R u65 Z418 65),(R u56 Z2047 56),(R Z6995 u28 28),(R u65 Z418 65)⟩,⟨(R u65 Z847 65),Z2651,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1379,Z3665,Z1379,Z1379⟩,⟨Z1758,(R Z5636 u60 60),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1831,Z6750,(R u1 Z42 1)⟩,⟨(R u107 Z523 107),(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7419 u108 108),(R u107 Z523 107)⟩,⟨Z973,(R u126 Z2815 126),Z973,Z973⟩,⟨(R u126 Z1530 126),(R Z4887 u60 60),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),Z1893,(R Z6802 u108 108),(R (R Z191 u67 67) u84 84)⟩,⟨Z609,(R u126 Z2393 126),Z7504,Z609⟩,⟨(R (R Z1075 u69 69) u87 87),(R u126 Z3203 126),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1658,(R (R (R (R Z5086 u26 26) u60 60) u84 84) u90 90),Z1658,Z1658⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z1962,(R Z6874 u108 108),(R u72 (R u71 Z361 71) 72)⟩,⟨Z703,(R u121 Z2548 121),(R (R Z7759 u28 28) u108 108),Z703⟩,⟨(R u72 Z1222 72),Z3351,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z1741,(R (R (R Z5361 u26 26) u60 60) u90 90),Z1741,Z1741⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z2117 121),Z7188,(R u65 Z427 65)⟩,⟨(R u65 Z854 65),(R (R Z2660 u116 116) u123 123),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1393 u123 123),Z3763,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1768,(R (R Z5696 u50 50) u60 60),Z1768,Z1768⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1818,(R Z5848 u60 60),(R u65 Z21 65)⟩,⟨Z467,(R u121 Z2128 121),(R Z7252 u28 28),Z467⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3868,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z67 65),(R u52 Z1838 52),Z6782,(R u65 Z67 65)⟩,⟨Z553,Z2310,(R Z7448 u28 28),Z553⟩,⟨Z982,(R u127 Z2862 127),Z982,Z982⟩,⟨Z1553,(R (R (R Z4950 u26 26) u60 60) u90 90),Z1553,Z1553⟩⟩,⟨⟨Z267,(R (R Z1920 u69 69) u103 103),(R Z6829 u28 28),Z267⟩,⟨(R (R Z646 u69 69) u79 79),(R u127 (R u107 Z2439 107) 127),(R Z7578 u28 28),(R (R Z646 u69 69) u79 79)⟩,⟨Z1088,(R u127 Z3245 127),Z1088,Z1088⟩,⟨(R u65 Z1695 65),(R (R Z5170 u60 60) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z1976,Z6938,(R u72 (R u71 Z366 71) 72)⟩,⟨Z777,(R (R Z2607 u116 116) u122 122),(R Z7823 u108 108),Z777⟩,⟨(R u121 Z1279 121),Z3452,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1750,(R (R (R (R Z5406 u26 26) u50 50) u60 60) u90 90),Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1823,(R u58 (R Z6309 u28 28) 58),(R u65 Z32 65)⟩,⟨Z481,(R (R Z2185 u108 108) u122 122),(R Z7357 u28 28),Z481⟩,⟨Z958,(R Z2766 u125 125),Z958,Z958⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z4766 u60 60) u84 84),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1865 u108 108) u116 116),Z6787,(R u65 Z71 65)⟩,⟨Z564,(R Z2344 u125 125),(R Z7470 u108 108),Z564⟩,⟨Z1023,(R u121 Z2963 121),Z1023,Z1023⟩,⟨(R u127 Z1592 127),(R Z5034 u60 60),(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨(R u72 Z287 72),Z1925,Z6856,(R u72 Z287 72)⟩,⟨Z654,(R Z2506 u108 108),(R Z7633 u28 28),Z654⟩,⟨Z1126,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z1126,Z1126⟩,⟨(R u65 Z1703 65),(R (R (R Z5206 u26 26) u60 60) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z2041,(R Z6982 u28 28),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u65 Z840 65),(R (R Z2612 u116 116) u122 122),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1370,Z3615,Z1370,Z1370⟩,⟨Z1755,(R Z5606 u60 60),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1827,Z6723,(R u1 Z36 1)⟩,⟨(R Z490 u90 90),(R u107 Z2226 107),(R Z7407 u108 108),(R Z490 u90 90)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u126 Z2803 126),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1496 u125 125),(R Z4857 u60 60),(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z1870 u108 108) u116 116),Z6793,(R Z163 u8 8)⟩,⟨(R Z594 u108 108),(R u126 Z2384 126),Z7490,(R Z594 u108 108)⟩,⟨Z1058,(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123),Z1058,Z1058⟩,⟨Z1654,(R (R Z5071 u60 60) u84 84),Z1654,Z1654⟩⟩,⟨⟨Z291,(R (R Z1949 u46 46) u54 54),Z6864,Z291⟩,⟨Z700,(R u121 Z2542 121),(R Z7743 u28 28),Z700⟩,⟨(R u56 Z1195 56),(R u127 (R u126 Z3294 126) 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z1734 u42 42),(R Z5308 u60 60),(R Z1734 u42 42),(R Z1734 u42 42)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z2077 u103 103) u120 120),(R Z6996 u28 28),(R u65 Z421 65)⟩,⟨(R u65 Z849 65),Z2652,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1390 u123 123),Z3677,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z1760,(R Z5648 u60 60),Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u52 Z1832 52),(R Z6754 u28 28),(R u65 Z63 65)⟩,⟨(R u107 Z529 107),(R (R (R u107 Z2239 107) u108 108) u123 123),Z7420,(R u107 Z529 107)⟩,⟨(R u52 Z974 52),(R u126 Z2816 126),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u126 Z1535 126),(R Z4899 u60 60),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1902,Z6805,(R u7 (R u1 Z195 1) 7)⟩,⟨Z631,(R u126 Z2394 126),Z7505,Z631⟩,⟨Z1076,(R u126 Z3207 126),Z1076,Z1076⟩,⟨(R u1 Z1666 1),(R (R Z5125 u60 60) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z1972,Z6926,(R u72 (R u71 Z362 71) 72)⟩,⟨Z704,(R u121 Z2550 121),(R Z7760 u28 28),Z704⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z3353,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z1743,(R (R (R Z5371 u26 26) u60 60) u90 90),Z1743,Z1743⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z2119 121),Z7189,(R u65 Z430 65)⟩,⟨(R u65 Z856 65),(R (R Z2663 u116 116) u123 123),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1426,Z3808,Z1426,Z1426⟩,⟨(R u107 Z1793 107),(R Z5736 u60 60),(R u107 Z1793 107),(R u107 Z1793 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1819,(R (R Z5855 u50 50) u60 60),(R u65 Z22 65)⟩,⟨Z470,Z2171,(R (R Z7253 u28 28) u108 108),Z470⟩,⟨(R Z915 u90 90),Z2757,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3875,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z68 65),Z1845,(R Z6783 u28 28),(R u65 Z68 65)⟩,⟨Z555,Z2336,(R (R Z7449 u28 28) u108 108),Z555⟩,⟨(R u52 Z983 52),(R (R (R Z2874 u87 87) u103 103) u120 120),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1580,(R Z4985 u50 50),Z1580,Z1580⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z1921 u69 69) u103 103),Z6838,(R Z268 u8 8)⟩,⟨(R (R Z647 u69 69) u79 79),(R (R Z2478 u46 46) u64 64),(R Z7596 u28 28),(R (R Z647 u69 69) u79 79)⟩,⟨Z1103,(R u127 Z3247 127),Z1103,Z1103⟩,⟨(R u65 Z1698 65),(R (R Z5176 u60 60) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R u7 Z1981 7),Z6952,(R u72 (R u71 Z367 71) 72)⟩,⟨(R u72 Z801 72),(R (R Z2608 u116 116) u122 122),(R u72 Z801 72),(R u72 Z801 72)⟩,⟨(R u121 Z1280 121),Z3498,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1752,(R (R (R Z5410 u26 26) u60 60) u90 90),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u52 Z1824 52),(R u58 (R Z6409 u28 28) 58),(R u65 Z33 65)⟩,⟨Z484,(R (R Z2186 u108 108) u122 122),(R Z7401 u28 28),Z484⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z2767 u125 125),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1484,(R (R (R Z4797 u26 26) u60 60) u90 90),Z1484,Z1484⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1866 u108 108),Z6788,(R u7 (R u1 Z89 1) 7)⟩,⟨Z573,(R u126 Z2377 126),Z7473,Z573⟩,⟨Z1032,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z1032,Z1032⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5036 u50 50),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),Z1928,Z6857,(R u72 Z288 72)⟩,⟨(R (R Z675 u30 30) u46 46),(R u121 Z2535 121),Z7636,(R (R Z675 u30 30) u46 46)⟩,⟨Z1127,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z1127,Z1127⟩,⟨(R u65 Z1704 65),(R Z5245 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u72 Z386 72),(R u56 Z2042 56),Z6985,(R u72 Z386 72)⟩,⟨(R u65 Z843 65),(R u52 Z2620 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1372,Z3632,Z1372,Z1372⟩,⟨Z1756,(R Z5630 u60 60),Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u52 Z1828 52),Z6725,(R u1 Z38 1)⟩,⟨(R Z491 u90 90),(R u107 Z2233 107),Z7415,(R Z491 u90 90)⟩,⟨(R (R Z969 u67 67) u87 87),(R u126 Z2806 126),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1497 u125 125),(R Z4881 u60 60),(R Z1497 u125 125),(R Z1497 u125 125)⟩⟩,⟨⟨(R Z164 u8 8),Z1871,Z6795,(R Z164 u8 8)⟩,⟨(R Z596 u108 108),(R u126 Z2386 126),(R Z7491 u28 28),(R Z596 u108 108)⟩,⟨(R (R Z1072 u69 69) u87 87),(R u126 Z3201 126),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1655,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1655,Z1655⟩⟩,⟨⟨Z293,(R (R Z1950 u46 46) u54 54),(R Z6865 u108 108),Z293⟩,⟨Z701,(R u121 Z2544 121),(R Z7753 u28 28),Z701⟩,⟨(R u56 Z1197 56),(R u126 Z3303 126),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z1737 u42 42) u50 50),(R (R (R Z5338 u26 26) u60 60) u90 90),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z422 65),(R u121 (R u107 Z2112 107) 121),(R Z7023 u108 108),(R u65 Z422 65)⟩,⟨(R u65 Z851 65),Z2655,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1391 u123 123),Z3729,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z1761,(R Z5661 u60 60),Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1833,Z6764,(R u65 Z64 65)⟩,⟨(R u107 Z535 107),(R (R u107 Z2241 107) u123 123),Z7436,(R u107 Z535 107)⟩,⟨Z976,(R u126 Z2818 126),Z976,Z976⟩,⟨(R u126 Z1536 126),(R (R Z4919 u60 60) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1903,Z6807,(R u7 (R u1 Z205 1) 7)⟩,⟨Z632,Z2401,(R Z7512 u28 28),Z632⟩,⟨Z1077,(R u126 Z3208 126),Z1077,Z1077⟩,⟨(R u65 Z1689 65),(R (R Z5136 u60 60) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z1973,Z6932,(R u72 (R u71 Z363 71) 72)⟩,⟨Z770,(R u121 Z2551 121),Z7798,Z770⟩,⟨(R u121 Z1274 121),Z3355,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1744,(R (R (R (R Z5380 u26 26) u42 42) u60 60) u90 90),Z1744,Z1744⟩⟩,⟨⟨(R u65 Z431 65),(R u121 (R u107 Z2121 107) 121),(R Z7192 u28 28),(R u65 Z431 65)⟩,⟨Z897,(R u56 (R u52 Z2672 52) 56),Z897,Z897⟩,⟨Z1427,Z3823,Z1427,Z1427⟩,⟨(R u107 Z1799 107),(R (R Z5741 u50 50) u60 60),(R u107 Z1799 107),(R u107 Z1799 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u52 Z1821 52),(R (R Z5858 u50 50) u60 60),(R u65 Z23 65)⟩,⟨Z473,Z2180,Z7294,Z473⟩,⟨Z926,Z2758,Z926,Z926⟩,⟨(R Z1445 u84 84),(R Z4745 u50 50),(R Z1445 u84 84),(R Z1445 u84 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1848,Z6785,(R u65 Z69 65)⟩,⟨Z559,Z2339,Z7467,Z559⟩,⟨(R u52 Z986 52),(R u121 Z2961 121),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u127 Z1583 127),(R Z4989 u60 60),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z1923 u69 69) u103 103),(R Z6843 u28 28),(R Z270 u8 8)⟩,⟨(R (R Z649 u69 69) u79 79),(R Z2501 u108 108),(R Z7608 u108 108),(R (R Z649 u69 69) u79 79)⟩,⟨Z1105,(R u127 Z3257 127),Z1105,Z1105⟩,⟨(R u65 Z1700 65),(R (R (R Z5181 u50 50) u60 60) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R u7 Z1992 7),(R Z6967 u108 108),(R u72 (R u71 Z368 71) 72)⟩,⟨(R Z807 u79 79),(R (R Z2610 u116 116) u122 122),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1282 u90 90),Z3500,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z1753,(R (R (R Z5413 u26 26) u60 60) u90 90),Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1825,(R u58 Z6473 58),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z487 u90 90),(R Z2187 u122 122),Z7403,(R Z487 u90 90)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z2769 u125 125),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1490,(R Z4832 u50 50),Z1490,Z1490⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1868 u108 108) u116 116),(R Z6789 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z574,(R u126 Z2380 126),(R Z7479 u108 108),Z574⟩,⟨Z1054,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123),Z1054,Z1054⟩,⟨Z1633,(R Z5040 u60 60),Z1633,Z1633⟩⟩,⟨⟨(R u72 Z289 72),Z1931,Z6858,(R u72 Z289 72)⟩,⟨Z683,(R u121 Z2538 121),(R Z7692 u28 28),Z683⟩,⟨Z1128,(R u127 (R u126 Z3291 126) 127),Z1128,Z1128⟩,⟨Z1706,(R Z5266 u60 60),Z1706,Z1706⟩⟩,⟨⟨(R u65 Z415 65),(R u56 Z2044 56),(R Z6993 u28 28),(R u65 Z415 65)⟩,⟨(R u65 Z845 65),(R u52 Z2623 52),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1373,Z3635,Z1373,Z1373⟩,⟨Z1757,(R Z5632 u50 50),Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1829,Z6726,(R u1 Z41 1)⟩,⟨(R Z492 u90 90),(R (R (R u107 Z2236 107) u108 108) u123 123),Z7417,(R Z492 u90 90)⟩,⟨Z971,(R u126 Z2807 126),Z971,Z971⟩,⟨(R Z1498 u125 125),(R Z4883 u50 50),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u72 Z185 72),Z1879,(R Z6796 u28 28),(R u72 Z185 72)⟩,⟨Z606,(R u126 Z2391 126),Z7500,Z606⟩,⟨(R Z1074 u69 69),(R u126 Z3202 126),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1656,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1656,Z1656⟩⟩,⟨⟨(R Z298 u69 69),Z1957,Z6869,(R Z298 u69 69)⟩,⟨Z702,(R u121 Z2547 121),(R Z7754 u28 28),Z702⟩,⟨(R u56 Z1200 56),Z3317,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1740,(R (R (R Z5350 u26 26) u60 60) u90 90),Z1740,Z1740⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2115 121),(R Z7132 u28 28),(R u65 Z424 65)⟩,⟨(R u65 Z853 65),Z2658,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1392 u123 123),Z3759,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1762,(R Z5691 u60 60),Z1762,Z1762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u52 Z1834 52),Z6779,(R u65 Z65 65)⟩,⟨(R (R Z540 u67 67) u79 79),(R (R (R Z2266 u42 42) u43 43) u60 60),(R Z7445 u28 28),(R (R Z540 u67 67) u79 79)⟩,⟨(R u52 Z977 52),Z2825,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u126 Z1541 126),(R (R Z4940 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1905,(R Z6808 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z635,(R u107 Z2428 107),Z7515,Z635⟩,⟨Z1079,(R u126 Z3209 126),Z1079,Z1079⟩,⟨(R u65 Z1692 65),(R (R Z5146 u60 60) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),Z1974,Z6933,(R u72 (R u71 Z364 71) 72)⟩,⟨Z771,Z2596,(R Z7799 u108 108),Z771⟩,⟨(R u121 Z1276 121),Z3373,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1746,(R (R (R Z5395 u26 26) u60 60) u90 90),Z1746,Z1746⟩⟩,⟨⟨Z436,(R u121 (R u107 Z2123 107) 121),Z7201,Z436⟩,⟨Z909,(R u56 (R u52 Z2673 52) 56),Z909,Z909⟩,⟨Z1430,Z3854,Z1430,Z1430⟩,⟨(R u107 Z1805 107),(R Z5821 u60 60),(R u107 Z1805 107),(R u107 Z1805 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11131 ok11131)
