import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s29945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 8264866511433774596240) (lf 16643981352) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98531217785703672605851654) (lf 8265096213702441074752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098442) (lf 1032203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 1026915279751823404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1035944469642133588) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 7010483405318030360596) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 125357211287616) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728711) (lf 1130491477466808342) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 1044936279357980704) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 7822284264148849655836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935485086) (lf 7822320307239519846454) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 1130514568285077542) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522875))) (node (node (node (lf 1597579) (lf 819740903416971292) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 981896874993221672) (lf 12013854883) (lf 12013854883)) (node (lf 1477237857281687620) (lf 8412634141893413404744) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66527500738633) (lf 6272568601973985820684) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253959) (lf 123151745236999) (lf 253959) (lf 253959)) (node (lf 95119232770189) (lf 918828889097732140) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1035951068054077536) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 8560145015501272629268) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 774704900767809564) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505339063) (lf 123158993305676) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040033) (lf 1130494776270176282) (lf 2040033) (lf 2040033)) (node (lf 3260685) (lf 828759099465662500) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 8486421093999130017820) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 981884782781349942) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 134702523875376) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 100064886702120) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1117015860944044072) (lf 1368103) (lf 1368103)) (node (lf 1712329) (lf 8265096220299510841420) (lf 1712329) (lf 1712329)) (node (lf 61030076604459) (lf 828753600296828940) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 116557561544788) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8486529189186280128556) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1130493675819008012) (lf 6510223433) (lf 6510223433)) (node (lf 2023607) (lf 6494019608349008805910) (lf 2023607) (lf 2023607))) (node (node (lf 18143619768341) (lf 7822194192156302082076) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087627) (lf 134702523744288) (lf 6376087627) (lf 6376087627)) (node (lf 3162395) (lf 7010555475006696325162) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 8486511165991677591580) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 954873077803057210) (lf 13624729795) (lf 13624729795)) (node (lf 130307497681093) (lf 138003608961118) (lf 130307497681093) (lf 130307497681093)) (lf 3342673))) (node (node (node (lf 109961364504708) (lf 1008900883859898412) (lf 109961364504708) (lf 109961364504708)) (node (lf 1035927981531652258) (lf 11543593004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981896882577490058) (lf 1035940072937799756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 1071957875780075532) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622125) (lf 12214845494) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 1130494775867523092) (lf 1745107) (lf 1745107)) (node (lf 2105581) (lf 6125039693076896153626) (lf 2105581) (lf 2105581))) (node (node (lf 12416458905) (lf 819740897981153308) (lf 12416458905) (lf 12416458905)) (node (lf 12953559197) (lf 900819985864540214) (lf 12953559197) (lf 12953559197)) (node (lf 794709) (lf 1103489671851704356) (lf 794709) (lf 794709)) (node (lf 3326247) (lf 1044949475108126800) (lf 3326247) (lf 3326247))) (node (node (lf 87046200935750735069642768) (lf 1026915279751708712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 119853881704506) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 1130525565549002822) (lf 131407277777123) (lf 131407277777123)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 8265006124671490523280) (lf 116553870164008) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127007083520195) (lf 954868682575216704) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 954863185889493046) (lf 112711552868493) (lf 112711552868493)) (node (lf 94569476931722) (lf 7822284272944942678060) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 8412724223781565628506) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 8560009907512451268628) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 10201579544) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 12885934144) (lf 12282388643) (lf 12282388643)) (node (lf 2023623) (lf 1130500273559961622) (lf 2023623) (lf 2023623)) (node (lf 3252619) (lf 8191237162221244547104) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 8486367050803601473564) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 7822338321638029361206) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 1130534359494672422) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 873787397950750852) (lf 918820095219302428) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8338730055520019054755) (lf 1117004865827602472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 9150539933640156676168) (lf 14027399367) (lf 14027399367)) (node (lf 8121032745) (lf 6125012663782550487052) (lf 8121032745) (lf 8121032745))) (node (node (lf 81605370723245044590002182) (lf 136348770959418) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 8412670155297269645356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 9150621013826612281444) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 7674755343157132083220) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 864776894657396764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 136353133035596) (lf 105015642841239) (lf 105015642841239)) (node (lf 2039961) (lf 1130507970409906202) (lf 2039961) (lf 2039961)) (node (lf 3244303) (lf 8560226089090658467876) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 8043735265026314502172) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1035927976967716918) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 112159514787880) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 125352782102568) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 9150539935839179931724) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 7010528436916257636364) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 1035947770391609434) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1035922479409578028) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 134702523580428) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924214) (lf 8781442895090918227990) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893333) (lf 10469457948) (lf 10268893333) (lf 10268893333)) (node (lf 136352328261814) (lf 15033253984) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1130512368859136032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 8781505956480817807402) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 1026906484061798428) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 954875276826345530) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1130511271360757822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277151))) (node (node (node (lf 352267) (lf 13422362631) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 8043600165833586163756) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448843) (lf 8486484175180238897236) (lf 5436448843) (lf 5436448843)) (node (lf 131407076245678) (lf 8560226075896518934540) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 864774695634141208) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 14630469690) (lf 3288703017) (lf 3288703017)) (node (lf 1794259) (lf 138001058529300) (lf 1794259) (lf 1794259)) (node (lf 1941693) (lf 828753601236353050) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 696349) (lf 1103496268921569316) (lf 696349) (lf 696349)) (node (lf 3260715) (lf 8781695128555888640080) (lf 3260715) (lf 3260715))) (node (node (lf 106113677910173) (lf 94566456066088) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 125351439925306) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 1130517869235929162) (lf 131407277777095) (lf 131407277777095)) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 1026926274868150312) (lf 3422855203) (lf 3422855203)) (node (lf 15503777987) (lf 8412724209487914467392) (lf 15503777987) (lf 15503777987)) (node (lf 8121032807) (lf 7231790286609372577804) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 100064887128118) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1008926171754922074) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 6494019607249497178132) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 8265042148516679974936) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161600663) (lf 1130514567211335702) (lf 14161600663) (lf 14161600663)) (node (lf 3350935) (lf 8560226086891635212320) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 7822320292945868685340) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 918834386655871030) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321377) (lf 1130511270018580522) (lf 15101321377) (lf 15101321377)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 85769020735495) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646791) (lf 981894678385999944) (lf 1646791) (lf 1646791)) (node (lf 128108608659657) (lf 6272613637970259607564) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 1035937874786959432) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 954857687458938924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 1117019159881777254) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 5903651740395191353366) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 1008892084880736284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 125358553464916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295834777) (lf 1130517866014703642) (lf 14295834777) (lf 14295834777)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 954848890023739420) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 918839882200645690) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 1130534360165761072) (lf 15504007331) (lf 15504007331)) (lf 3244363))) (node (node (node (lf 581639) (lf 126453166161960) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 11543199788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 981896876067078220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 7231916387398939181068) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10805715085) (lf 1035951068926492768) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 1130514566540247052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018041) (lf 936849887629803542) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253527) (lf 116558702215196) (lf 1253527) (lf 1253527)) (node (lf 136352328261784) (lf 136354743648356) (lf 136352328261784) (lf 136352328261784)) (node (lf 1126021967331868826) (lf 1103509462792863776) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321))) (node (node (lf 53328528793625) (lf 85770363551772) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042086981) (lf 112157300195386) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1130525565012131902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795))) (node (node (node (lf 1400971) (lf 15033171975) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 819749697295401004) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 8412724220483030745172) (lf 5436448837) (lf 5436448837)) (node (lf 7449944113) (lf 6493929535256949604372) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403094675) (lf 8412490000317058220056) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 868410) (lf 3288670225) (lf 3288670225)) (node (lf 14698569875) (lf 1103496267847827476) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 8560027928508030550048) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590957989897477251082) (lf 900805692213379100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 100064014319670) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1130534359360454692) (lf 69825364451407) (lf 69825364451407)) (lf 3178801)) (node (node (lf 106113677893785) (lf 13422362664) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377182341) (lf 136347898544186) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 1130525566220091472) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1026930672914726952) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 105561572851776) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 8191020978444014092300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046286980775231620) (lf 112155286781959) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 7822338316140471222316) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1026943867457142880) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 855785094202769428) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 981868290106933272) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 1130531059885998102) (lf 1745097) (lf 1745097)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228692) (lf 7822338307344378200092) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171377) (lf 954863183674900534) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101206689) (lf 1130525563669954602) (lf 15101206689) (lf 15101206689)) (lf 3195205))) (node (node (node (lf 1155205) (lf 94560953106439) (lf 1155205) (lf 1155205)) (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012101) (lf 9150620998433449492552) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 8781370831999322030092) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433759) (lf 1008918473160097803) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8412724198492798189612) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 1130485979237498892) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040055) (lf 6272631657866327261206) (lf 2040055) (lf 2040055))) (node (node (lf 12282159251) (lf 94568469331996) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 14228111444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950489) (lf 1130493677161185312) (lf 16711950489) (lf 16711950489)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 8486484144393913319452) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1026926274868150330) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 134703463465030) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178833))) (node (node (node (lf 109961364504708) (lf 94561892663303) (lf 109961364504708) (lf 109961364504708)) (node (lf 100067236438178) (lf 116559775957036) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410282221763) (lf 1008918473831350348) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960527) (lf 891813890684928012) (lf 7449960527) (lf 7449960527))) (node (node (lf 1450129) (lf 136348770959466) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 1130488178797658132) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105595) (lf 8560199059796312801302) (lf 2105595) (lf 2105595))) (node (node (lf 1253525) (lf 126454307012636) (lf 1253525) (lf 1253525)) (node (lf 1414164371814629402) (lf 15436071014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 1130500274499485732) (lf 794715) (lf 794715)) (node (lf 3211559) (lf 1044942878038360132) (lf 3211559) (lf 3211559))) (node (node (lf 35736342700049) (lf 864785690750451752) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853827) (lf 1026937269984591930) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1103509465208782916) (lf 57731273252903) (lf 57731273252903)) (lf 3539301))) (node (node (node (lf 42334217805837) (lf 15436177510) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 918828887084318764) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 1008922873220038740) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522337840) (lf 828747003763834900) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 12013723795) (lf 112160387203096) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1130531059751780372) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018049) (lf 7231916398394055458848) (lf 17249018049) (lf 17249018049))) (node (node (lf 711654513434574986) (lf 1035913683047759900) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 8265006136212335362102) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 138001058676774) (lf 15101321435) (lf 15101321435)) (lf 3522871)) (node (node (lf 123708011454621) (lf 15033172008) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 8265060184905422045248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 1130534363252768862) (lf 135805726941351) (lf 135805726941351)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 8265006124671624773784) (lf 1032232) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736542807803314182) (lf 8412670166292385923136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8781695141208057757862) (lf 5903624713299868942348) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017453136196747268) (lf 100059450884103) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 94565114003500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697860) (lf 1035944470984310868) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1666396739890462770) (lf 7231844334202947633172) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 126456722931776) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728663) (lf 1130493676490096662) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 7231979448788838760480) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 8043645193033766928412) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 8043681236124437119030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (lf 3244351))) (node (node (node (lf 1335443) (lf 85771235573788) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1008918473160097832) (lf 15235080355) (lf 15235080355)) (node (lf 1477237857751474244) (lf 9150503904843137646664) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 66527500738601) (lf 6493929530858903093260) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385031) (lf 123154631229498) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 918828890439909420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 123153758896224) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 7305793440084505690132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954848892909928580) (lf 10469310492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 125358016593996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 1130496975293464602) (lf 1843353) (lf 1843353)) (node (lf 3326221) (lf 8560081973902582349860) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 918820093004709916) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 8412724203990356328502) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 138001058758704) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3892641799) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546787) (lf 123153758814248) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638077641) (lf 8412670172889455689804) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545429098570) (lf 7453232280287582666764) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1026915280154820652) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 8781415873493153955862) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 8043555121041219354652) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614297241) (lf 14630764634) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376087579) (lf 138001058627616) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 8560081977201117233194) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1008892085552283676) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 981894675969933370) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 134705745166440) (lf 125909316706469) (lf 125909316706469)) (lf 3162463))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 136350985551916) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 112158642618444) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 8560172032700990390284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 7379400274593406222360) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 12885426234) (lf 3288719401) (lf 3288719401)) (node (lf 14698586323) (lf 1130496974890811412) (lf 14698586323) (lf 14698586323)) (node (lf 2105533) (lf 6272613645666841002010) (lf 2105533) (lf 2105533))) (node (node (lf 1515673) (lf 7084369465202851627036) (lf 1515673) (lf 1515673)) (node (lf 12684992669) (lf 918834384642457654) (lf 12684992669) (lf 12684992669)) (node (lf 794701) (lf 1130511269615927332) (lf 794701) (lf 794701)) (node (lf 3457321) (lf 1044957171689521246) (lf 3457321) (lf 3457321))) (node (node (lf 87046201075363972919820304) (lf 1035922479140667432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 119855223881786) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643271) (lf 1103509465343000646) (lf 128108608643271) (lf 128108608643271)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 125351036928040) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 8265123235300205346880) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 981884783653765174) (lf 95118293049477) (lf 95118293049477)) (node (lf 95668988559498) (lf 8043645201829859950636) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062963875027648652) (lf 8486511200076538052698) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 828752501322055700) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 981868287690752024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 1630359) (lf 138001058545686) (lf 1630359) (lf 1630359)) (node (lf 3260675) (lf 8560172043696106668064) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 864776897476165660) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 8043699250522946633782) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510223393) (lf 1130500274902138922) (lf 6510223393) (lf 6510223393)) (lf 3375425))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 981901273039798312) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 954873080621727816) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 6272586616372495335436) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187979) (lf 981890277923356679) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 8486457131592242069548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 1035953267077333092) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 8781587009179482718228) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 918820090991149084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 100617327796375) (lf 13691240524) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239497) (lf 1130511268944838682) (lf 15101239497) (lf 15101239497)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1035927978309894198) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 1130517867491098672) (lf 15369789635) (lf 15369789635)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 116557561364520) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1117019159478976552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 954875279644983372) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 8560054939110678544396) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 1117012563684425818) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1035922480751755308) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 138001058463756) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924200) (lf 855785094336987158) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805780631) (lf 105563585773596) (lf 10805780631) (lf 10805780631)) (node (lf 1116998273120780440) (lf 136354475212896) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 1130514567882424352) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 936849889374634032) (lf 3326235) (lf 3326235))) (node (node (lf 8191210140627843104918) (lf 1026906485403975708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 981896874993221690) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 1130512370872401982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293535))) (node (node (node (lf 614411) (lf 13422911560) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 8264961094718503436332) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040706222) (lf 8781587004781436207116) (lf 16040706222) (lf 16040706222))) (node (node (lf 3422773267) (lf 1008889885857480728) (lf 3422773267) (lf 3422773267)) (node (lf 4362477613) (lf 15033172026) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 1103486372243030036) (lf 1728707) (lf 1728707)) (node (lf 1153058959936815292) (lf 828755800259641370) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 50031738740763) (lf 8486322014807327686684) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 1035927976698921014) (lf 69823350956091) (lf 69823350956091)) (node (lf 630813) (lf 1130517866685792292) (lf 630813) (lf 630813)) (lf 3309867)) (node (node (lf 123705863954589) (lf 12214255656) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 126450951569466) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 1130525565817438282) (lf 131407277777063) (lf 131407277777063)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1008911876761583680) (lf 15503843527) (lf 15503843527)) (node (lf 7047274569) (lf 7305577262904345001996) (lf 7047274569) (lf 7047274569))) (node (node (lf 6346382602072256233604) (lf 1116992772475125814) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8265042159511796252716) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1035947768177016922) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8781415872393642328084) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 8265060162915189489688) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578662) (lf 125357748158536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966907031) (lf 1130517865746268182) (lf 14966907031) (lf 14966907031)) (node (lf 3416479) (lf 8781587015776552484896) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 8265042150715703230492) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 918834387998048310) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 1130512369530224682) (lf 123710025113761) (lf 123710025113761)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 85771235967004) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 116555346772008) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 9150593976835685220424) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 6493974566855176880140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 136347898544234) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 8559982887014198624278) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615582834835) (lf 1026906483658653724) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711852185) (lf 1130525562596212762) (lf 16711852185) (lf 16711852185)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 954868679756480570) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 134702926594110) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260747))) (node (node (node (lf 10268844165) (lf 9329000488) (lf 10268844165) (lf 10268844165)) (node (lf 100617059360931) (lf 105564659515436) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385855918090) (lf 981896877409255500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 109963377180726) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 1130517865075179532) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712016057) (lf 1044936278686892054) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393367) (lf 119857237147676) (lf 12416393367) (lf 12416393367)) (node (lf 34638576115755) (lf 15301853284) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967331803290) (lf 1130534359092019232) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277089) (lf 1044939579503476798) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732825) (lf 1116978477951549468) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 112158642372666) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1130531062570352702) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 1663115) (lf 15033171979) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 819749698637578284) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 8486511196778003169364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 8559964871516177481748) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013707411) (lf 10201022488) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 16643981370) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 1103503964429336596) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 828753601639006240) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590957989897410068490) (lf 918820090991296540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 7527136373262611120182) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756454942) (lf 1130496976098770982) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569)) (node (node (lf 123705863938201) (lf 13690830888) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172896167502018) (lf 8486403099391829803072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 1103509466014089296) (lf 131407143526567) (lf 131407143526567)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 10469212167) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1035937872303685672) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1116998269160849472) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 8559955859918876213260) (lf 8121032805) (lf 8121032805))) (node (node (lf 253969) (lf 112159514787898) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 8043699245025388494892) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 882806691967041556) (lf 2056371) (lf 2056371))) (node (node (lf 702645114753925252) (lf 8412724187497681911832) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 13422805064) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 1130534358420930582) (lf 2040021) (lf 2040021)) (node (lf 3178765) (lf 828755800930730020) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 8043699236229295472668) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171361) (lf 954863185017077814) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821409) (lf 1103509463463952426) (lf 17248821409) (lf 17248821409)) (lf 3227973))) (node (node (node (lf 1220741) (lf 94560953106443) (lf 1220741) (lf 1220741)) (node (lf 125355399856260) (lf 119853881704488) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646789) (lf 1117002666804592712) (lf 1646789) (lf 1646789)) (node (lf 136355080093896) (lf 828752500785184780) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695903) (lf 1008918476045942860) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1008900881645305900) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 1130488178260787212) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 828752501456273430) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 6715389547731715719196) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711753881) (lf 1130494776672829472) (lf 16711753881) (lf 16711753881)) (node (lf 3277079) (lf 1044936279760633894) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 981870487788011548) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 105560230330426) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 138002266783818) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211601))) (node (node (node (lf 13422952580) (lf 954857688331354156) (lf 13422952580) (lf 13422952580)) (node (lf 126455515504802) (lf 119858310889516) (lf 126455515504802) (lf 126455515504802)) (node (lf 8043708269824413548682) (lf 9150593979034708475980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960495) (lf 909828289194442764) (lf 7449960495) (lf 7449960495))) (node (node (lf 1712273) (lf 9329164394) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 1130491477332590612) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056429) (lf 8560226081394077073430) (lf 2056429) (lf 2056429))) (node (node (lf 12416393365) (lf 10469851164) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814563866) (lf 16643981418) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 745557) (lf 134702523777060) (lf 745557) (lf 745557)) (node (lf 3227943) (lf 1044943977549987910) (lf 3227943) (lf 3227943))) (node (node (lf 53328528744465) (lf 918828887084204072) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571876035) (lf 116556688949306) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1130534361507938372) (lf 61029808136231) (lf 61029808136231)) (lf 3359079))) (node (node (node (lf 80999653353768227677749252) (lf 1138794) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 954857684640153644) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1026937270387376212) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522141232) (lf 7010456383720266088468) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 116561118134336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 1103512760522489876) (lf 14295802005) (lf 14295802005)) (node (lf 17248821441) (lf 8781442900588476366880) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 85769020981276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 864791191127326774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 1130507971215212582) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 123708011454617) (lf 15301640232) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167501956) (lf 918839884214009920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 1103512766159634536) (lf 131407143297191) (lf 131407143297191)) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 8265006124671624773776) (lf 954863182198259752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106405347334) (lf 8486457142587358347328) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076843046387410583718) (lf 6051198665889813790732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 100064886734902) (lf 95118293082253) (lf 95118293082253)) (node (lf 783720904639398026) (lf 1116987273641410604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 116556689129556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 7305631310497920057364) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 10201415704) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 12885770304) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 1130494776001740822) (lf 1827015) (lf 1827015)) (node (lf 3219847) (lf 7305766425083811184672) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 8265006121918684200988) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015575691422) (lf 9150485880549023481910) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338129) (lf 1130525563401519142) (lf 6510338129) (lf 6510338129)) (lf 3277119))) (node (node (node (lf 1597587) (lf 864776894657298439) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1026932871938015272) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 8043735289215570313288) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 8559964867118130970636) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385055) (lf 125351036928007) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 8043735273822407524396) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1117015861346893920) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 7674737328758622568468) (lf 2040053) (lf 2040053))) (node (node (lf 954848893111279748) (lf 819740897712603164) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135802102669479) (lf 126457528238156) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040009) (lf 1130500273828397082) (lf 2040009) (lf 2040009)) (node (lf 3162383) (lf 1044936279626416164) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 1008906379203444790) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1130507971886301232) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 109955994943499) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 1035953265466703912) (lf 56628003282983) (lf 56628003282983)) (node (lf 1908937) (lf 8486457149184428113996) (lf 1908937) (lf 1908937)) (node (lf 1630363545429098538) (lf 6494019602851450667020) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 116557561708628) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1130496974353940492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 7231916392896497319958) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10268893333) (lf 8412490002516081475612) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184537) (lf 125359358771296) (lf 136902151184537) (lf 136902151184537)) (node (lf 6107521051) (lf 1130507970812559392) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 909828291207708714) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1035937872303685690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 138004280049768) (lf 128108474179749) (lf 128108474179749)) (lf 3211615))) (node (node (node (lf 106507) (lf 12214951990) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 11543756844) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 8265123246295321624660) (lf 1679437) (lf 1679437)) (node (lf 16040902862) (lf 7674737324360576057356) (lf 16040902862) (lf 16040902862))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 13422362682) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 1103478675661520916) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 828750302701420570) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 105565801250972) (lf 954863182198292534) (lf 105565801250972) (lf 105565801250972)) (node (lf 794653) (lf 1130512369127571492) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 1071984267011932264) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919787536) (lf 94565113888808) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342661) (lf 1026943867054456890) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643239) (lf 1130531063107223622) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 954868679756480552) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 981890278997311552) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 828743704692031500) (lf 7047274597) (lf 7047274597))) (node (node (lf 112710479093893) (lf 1008906381418037302) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1008926170412744794) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8560027921910960783380) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 1026904284635545624) (lf 86321931657363) (lf 86321931657363)) (node (lf 100067571941522) (lf 116561655005256) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023575) (lf 1130507970141470742) (lf 2023575) (lf 2023575)) (node (lf 3285391) (lf 7674737335355692335136) (lf 3285391) (lf 3285391))) (node (node (lf 2214830101) (lf 864776898818342940) (lf 2214830101) (lf 2214830101)) (node (lf 175926223028256) (lf 8265060179407863906358) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 138001058709546) (lf 15101321425) (lf 15101321425)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969251) (lf 1008922871206674472) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027399367) (lf 981894677043822664) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 828747003226963980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 954857686116761644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1117019159479009382) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 8560289130689348747284) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632912558071889926) (lf 954848888546983964) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239449) (lf 1130512368456482842) (lf 15101239449) (lf 15101239449)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 100064014712886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 1130525564072607792) (lf 15369789603) (lf 15369789603)) (lf 3162443))) (node (node (node (lf 188423) (lf 119856096297000) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 136347898544168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 8265123241897275113548) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 8781415867995595816972) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 119856096591962) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1116987273641803820) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1130507969470382092) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 882806692101259286) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805780631) (lf 109961632350236) (lf 10805780631) (lf 10805780631)) (node (lf 136351858475160) (lf 15033417824) (lf 136351858475160) (lf 136351858475160)) (node (lf 120410684874907) (lf 1130517866417356832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 1044936280431722544) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 1035913683316555804) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1008918473160097850) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 1130514569895690302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3318163))) (node (node (node (lf 1155211) (lf 13691347020) (lf 1155211) (lf 1155211)) (node (lf 1333122667527872550) (lf 8412535047308448284716) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 8560289126291302236172) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 1026904284635398168) (lf 5570256915) (lf 5570256915)) (node (lf 3288702993) (lf 15301640250) (lf 3288702993) (lf 3288702993)) (node (lf 1728659) (lf 1130507970007253012) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 1044936278955327514) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 819740902544556060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 100062672142390) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1130525563267301412) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 106113677910169) (lf 475176) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 126452293746746) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 1130531063375659082) (lf 135805324288199) (lf 135805324288199)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 3422904355) (lf 918844280247222312) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177416278210) (lf 1008911878103760960) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7047274537) (lf 7453151215494289850380) (lf 7047274537) (lf 7047274537))) (node (node (lf 7526974222789667537028) (lf 100064014286859) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 900814490588217388) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1035947769519194202) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7231916391796985692180) (lf 2023603) (lf 2023603))) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 126457259802696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 1130525562327777302) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3482023) (lf 8560289137286418513952) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 9150485866255372320796) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744825) (lf 8265096208204882935862) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490593) (lf 1130514568553513002) (lf 141302345490593) (lf 141302345490593)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 1116978478823964700) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 1117009263874179112) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399365) (lf 8486529204579442917448) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 7010483400919983849484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433739) (lf 981896878281670732) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 8412697176895033917484) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 6493974572352735019030) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893331) (lf 85769020833820) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 14227947604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950537) (lf 1130531060154433562) (lf 16711950537) (lf 16711950537)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 954848891365916700) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 981890277923356730) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 138001461477438) (lf 1876069) (lf 1876069)) (lf 3293515))) (node (node (node (lf 13490135185) (lf 136348770959400) (lf 13490135185) (lf 13490135185)) (node (lf 127005875298467) (lf 109962706092076) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 8781442889593360089100) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 126453166194790) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 1130525561656688652) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360888) (lf 8560172038198548529174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805780629) (lf 123155772080156) (lf 10805780629) (lf 10805780629)) (node (lf 34638576050203) (lf 15435907174) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 1130494776941264932) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326241) (lf 1071961177267748926) (lf 3326241) (lf 3326241))) (node (node (lf 53328528777241) (lf 11543085096) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 981901273039798330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1130534361105285182) (lf 61029942616135) (lf 61029942616135)) (lf 3424613))) (node (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 864785690750566444) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082885) (lf 1008922871877861460) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 6125012668180596998164) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 1032250) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933445) (lf 1130525562193559572) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884026638398) (lf 6494019613846566944800) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407194837147) (lf 981870486714007580) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 7822284278442500816950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664121374) (lf 1130500274633703462) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244337)) (node (node (lf 106113677893777) (lf 14227767336) (lf 106113677893777) (lf 106113677893777)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 1130531063778312272) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 10469212171) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 1117002666804314152) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 7822338331533634011208) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 8781316788803793485836) (lf 7047258185) (lf 7047258185))) (node (node (lf 385041) (lf 116557561364538) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1026943868799320160) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 1008889886529028120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745049) (lf 1130491477735243802) (lf 1745049) (lf 1745049)) (node (lf 3195149) (lf 7010528450110397169700) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 8265060165114212745244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557105825) (lf 8265123229802647207990) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345375905) (lf 1130531061228175402) (lf 141302345375905) (lf 141302345375905)) (lf 3162439))) (node (node (node (lf 1351813) (lf 94567328481320) (lf 1351813) (lf 1351813)) (node (lf 1026915284114751620) (lf 1035951066443415592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012101) (lf 1117002667207360584) (lf 15638012101) (lf 15638012101)) (node (lf 136355080077512) (lf 8560027917512914272268) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 1130491476795719692) (lf 5436448841) (lf 5436448841)) (node (lf 2023655) (lf 8560027923010472411158) (lf 2023655) (lf 2023655))) (node (node (lf 819742003801809042) (lf 774704901707366428) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867118911640) (lf 1130496975696117792) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 981870489130188828) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1116998268757737530) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 134704134553680) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244369))) (node (node (node (lf 13423018116) (lf 981879282806915079) (lf 13423018116) (lf 13423018116)) (node (lf 126456052375714) (lf 123156845821996) (lf 126456052375714) (lf 126456052375714)) (node (lf 927853687049044106) (lf 1008918475173527628) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 936849886958714892) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 136348771008632) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 12214681654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1103472078591655956) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 8781587010278994346006) (lf 2056381) (lf 2056381))) (node (node (lf 12416458905) (lf 136349911810076) (lf 12416458905) (lf 12416458905)) (node (lf 1414162721943142426) (lf 1032298) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745549) (lf 138001058660388) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 1071965575314260038) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 954857684640038952) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 1008926169741606970) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1130514570432561222) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383))) (node (node (node (lf 81000833945388945089052676) (lf 16643981323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 981879282807029804) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871693) (lf 9150611997831264501844) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317119488048) (lf 6272613642368306118676) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (node (lf 105564995961004) (lf 119859653066816) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098995421161226388) (lf 1130534358286712852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303889002688) (lf 855785095008075808) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 981871590655615114) (lf 7379562406379015110684) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105565935550638) (lf 9150449851752004452406) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967070927) (lf 1130511269750145062) (lf 14967070927) (lf 14967070927)) (lf 3391803)) (node (node (lf 123708011454609) (lf 15435874344) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 918839885556187200) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1130534363923857512) (lf 135805189808295) (lf 135805189808295)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 8265006124671624741008) (lf 1008906378532012072) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 954868681233039424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 6124985642184786214924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479126669) (lf 918834388870463542) (lf 112710479126669) (lf 112710479126669)) (node (lf 95669055742090) (lf 94566456180780) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062963875027697804) (lf 1117009264277127252) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056437) (lf 7674566191972782178324) (lf 2056437) (lf 2056437))) (node (node (lf 10182728842672787832836) (lf 136349643374616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959873587) (lf 136352327729216) (lf 3959873587) (lf 3959873587)) (node (lf 1826967) (lf 1130496975025029142) (lf 1826967) (lf 1826967)) (node (lf 3227907) (lf 7674701306558673305632) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 8412580074508629049372) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 900819989488533558) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1130531060959739942) (lf 6510338081) (lf 6510338081)) (lf 3309887))) (node (node (node (lf 1597603) (lf 864776899690758172) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 112157300195368) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 8265096218100487585864) (lf 13490512069) (lf 13490512069)) (node (lf 8121032777) (lf 8781325796003048243212) (lf 8121032777) (lf 8121032777))) (node (node (lf 647215) (lf 9329000506) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 8265096202707324796972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 1035953265735155812) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 8781541973183208931348) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 85765799608348) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 13691076684) (lf 105015642841255) (lf 105015642841255)) (node (lf 1646745) (lf 138001058578458) (lf 1646745) (lf 1646745)) (node (lf 3211535) (lf 8560199067492894195748) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 918820094346887196) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 1008906380545622070) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 1130512369932877872) (lf 7181492323) (lf 7181492323)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 109960491499560) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 954875278302806092) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 828755799320117260) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1026915281496997932) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 1130500272888872972) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161192) (lf 7674638250666331865110) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715094462613) (lf 774704904928591900) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897432) (lf 126458870415456) (lf 105565532897432) (lf 105565532897432)) (node (lf 52232909905995) (lf 1130511269347491872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 1044936280029069354) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 1008892086894460956) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1117002666804314170) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 138004682702958) (lf 130307497435301) (lf 130307497435301)) (lf 3244383))) (node (node (node (lf 221195) (lf 1138746) (lf 221195) (lf 221195)) (node (lf 57727649128487) (lf 7822239236948668891180) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 8412697198885266473044) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902830) (lf 8781541968785162420236) (lf 16040902830) (lf 16040902830))) (node (node (lf 1812111379) (lf 10200875032) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 14227767354) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 7010483408616565243930) (lf 2007229) (lf 2007229))) (node (node (lf 32437673631771) (lf 8043600157037493141532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 981884780365168694) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 1130514568150859812) (lf 696397) (lf 696397)) (node (lf 3195179) (lf 8781541999571487998020) (lf 3195179) (lf 3195179))) (node (node (lf 88521357631641) (lf 1116987273641295912) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377215173) (lf 123153758814266) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726957799) (lf 1130534361642156102) (lf 135805726957799) (lf 135805726957799)) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1008911876090232872) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 981890280339488832) (lf 15503794375) (lf 15503794375)) (node (lf 57731273498665) (lf 7010429357724455305228) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835717) (lf 1035927979182309430) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 8412580083304722071596) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 9150593986731289870426) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 828753600833699860) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 7527172385566955733016) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 1130512368188047382) (lf 14967005383) (lf 14967005383)) (node (lf 3318163) (lf 8781541979780278698016) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 7527172387765978988572) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 8486421108292781178934) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821471) (lf 1130507971483648042) (lf 17248821471) (lf 17248821471)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 1026906486276390940) (lf 2483134469) (lf 2483134469)) (node (lf 55528357437477) (lf 1026937269984591912) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 9150566955237920948296) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 7010456379322219577356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 105561572507655) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 9150539918246993887276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 126452293779558) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 8781695095570539806740) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856673923078) (lf 981870486713860124) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 123159530176596) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711852233) (lf 1130514567479771162) (lf 16711852233) (lf 16711852233)) (node (lf 3326223) (lf 855785095410728998) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 8486457122796149047324) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 1116992771602710582) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 1103509463866605616) (lf 15504007363) (lf 15504007363)) (lf 3195211))) (node (node (node (lf 319495) (lf 125353654517800) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 8486484170782192386124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 828759097855049740) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 1026943867054456839) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 1116987274044571692) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1130512367516958732) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018103) (lf 891813891356016662) (lf 17249018103) (lf 17249018103))) (node (node (lf 12416393367) (lf 112160655638556) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780440) (lf 15301689444) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1126021967331868874) (lf 1130525562998865952) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211553) (lf 8560226095687728234544) (lf 3211553) (lf 3211553))) (node (node (lf 35736342749209) (lf 1035913684658733084) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042054213) (lf 1035940071326974010) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1130517868430622782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342687))) (node (node (node (lf 1269899) (lf 14630871130) (lf 1269899) (lf 1269899)) (node (lf 1333122667527872548) (lf 8486322023603420708908) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 5167996941) (lf 981901275455766612) (lf 5167996941) (lf 5167996941)) (node (lf 7449944145) (lf 5682272796012252938260) (lf 7449944145) (lf 7449944145))) (node (node (lf 10134659219) (lf 94568200896536) (lf 10134659219) (lf 10134659219)) (node (lf 4362477609) (lf 15435874362) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 828752502127362080) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590831888008332066826) (lf 864776894657544220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1116992771199549494) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 1103509463061299236) (lf 69825498701915) (lf 69825498701915)) (lf 3522861)) (node (node (lf 88521223381137) (lf 12885426216) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 8456585274) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 1130534361910591562) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 85771235426332) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 954873077803057192) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1035933475868033088) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 7674512144379207122956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 105557411708935) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 900814491930394668) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 8486529217773582450784) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 8781442893991406600212) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235077) (lf 981868288764755992) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 13422641224) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843413) (lf 1103509462121775126) (lf 1843413) (lf 1843413)) (node (lf 3547567) (lf 6272640672762163413028) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 900805695837372444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 8412670160794827784246) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821457) (lf 1130517867088445482) (lf 17248821457) (lf 17248821457)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 85771236130844) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642914) (lf 116556688949288) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399365) (lf 9150611991234194735176) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093924) (lf 8560009903114404757516) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 1008918473160097799) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 981879283881033772) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1130484879725854732) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 8560009908611962896406) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 85770363011100) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101141145) (lf 1130534358689366042) (lf 15101141145) (lf 15101141145)) (node (lf 3211543) (lf 936849888703545382) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 8265123215508996046876) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1008911876090232890) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789)) (lf 3342667))) (node (node (node (lf 10201727108) (lf 9329164328) (lf 10201727108) (lf 10201727108)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 8486511192379956658252) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735147) (lf 882806691430170636) (lf 8523735147) (lf 8523735147))) (node (node (lf 1319057) (lf 1117019160754192486) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 1130534357749841932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 8781532967083465801750) (lf 2056411) (lf 2056411))) (node (node (lf 12416393365) (lf 125354795368476) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814629418) (lf 136354877866086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 1130496975964553252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 909834889216999492) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 94561892663336) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342723) (lf 1008922871206674490) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 1130514570298343492) (lf 61029942616103) (lf 61029942616103)) (lf 3457381))) (node (node (node (lf 24740152582149) (lf 15301959780) (lf 24740152582149) (lf 24740152582149)) (node (lf 58826892337187) (lf 900814488306401324) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522337872) (lf 6272586620770541846548) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 1103509461987557396) (lf 14295916693) (lf 14295916693)) (node (lf 17249018081) (lf 8781415878990712094752) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 1008892084880883740) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 8043645207327418089526) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357382577569822) (lf 134702523793446) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260721)) (node (node (lf 123705863938193) (lf 14630469672) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 8043699256020504772672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1130534362313244752) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 10470121500) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 8265060189303468556360) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258153) (lf 5682272791614206427148) (lf 7047258153) (lf 7047258153))) (node (node (lf 253963) (lf 119856096297018) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 8412634126500250615852) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1035951066711900256) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1044936278552674324) (lf 1859763) (lf 1859763))) (node (node (lf 954848893111279762) (lf 83571340296216) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091735) (lf 119860458373196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843401) (lf 1130493676758532122) (lf 1843401) (lf 1843401)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413179532) (lf 8412634117704157593628) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115288670369) (lf 8486484158687564480566) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564843680) (lf 1130534359763107882) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211591))) (node (node (node (lf 1613957) (lf 1138728) (lf 1613957) (lf 1613957)) (node (lf 125355869642884) (lf 123152416636968) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077641) (lf 8043735291414593568844) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801067) (lf 6272640659568023879692) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 927837191354318986) (lf 981901276328181844) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228243499) (lf 1008900882987483180) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1103472078054785036) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 7527046286976412385308) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 14630600794) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 1130500274231050272) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 828759099868315690) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 105561572507706) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 138002669437008) (lf 128108474425541) (lf 128108474425541)) (lf 3260753))) (node (node (node (lf 13423018128) (lf 981879286095626284) (lf 13423018128) (lf 13423018128)) (node (lf 126456052433063) (lf 126455380754476) (lf 126456052433063) (lf 126456052433063)) (node (lf 981897982156300426) (lf 9150611993433217990732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523735119) (lf 1044936278015803404) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 702645107438092312) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1130493676355878932) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 8560289131788860375062) (lf 2105589) (lf 2105589))) (node (node (lf 1319065) (lf 10470015004) (lf 1319065) (lf 1319065)) (node (lf 12953559213) (lf 16644030584) (lf 12953559213) (lf 12953559213)) (node (lf 745501) (lf 1130507971080994852) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 1044946176573243466) (lf 3309863) (lf 3309863))) (node (node (lf 87045020344130017658339344) (lf 981879282806915112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 1035947767908483130) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1130517868967493702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851))) (node (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1008900880973905964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 1026937271729553492) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 828750302298767380) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 123158187999296) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827027) (lf 1130488178931875862) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 882806692772347936) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 7527136358968959959068) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550622) (lf 864791192469504054) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070879) (lf 1130512369261789222) (lf 14967070879) (lf 14967070879)) (lf 3473723)) (node (node (lf 7084274890716363292816) (lf 868392) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027628456416746422278) (lf 8043735284817523802176) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p29945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c3d980a9000a113a7fbc1bb059a0e5c1c0409f813e371a13ac7470fca1eca139c0e9009a01a436b883d015209cc13a8bef02da2f843a0856f0e023fd63a681e0907b03a4026883c9fc31b7436c8fe09fc702a47fb874c9f6b1b5c6edc06f02f90dfe36e86d906fa0e1416683b0813f0dfc41d809f1b620e441c080ad05f520ee0dd83930701027e11b8d9f013e0a3c6b882911076335a536c0e910bb02a441ec7290e121ce4095483b808601b436e80cf046a024c02b802302ae06643f6c1c10ef10dfe05780b5046e367c04f82cd1b620a3c6b8829119ae010c04980b9008608d4011877906fe1cc60ab80568e271cec3f2875c86ff1b747d3819882cf201c398409f8e26371c1c88db1013e059c3f6810b1ae2098c6c4837f063a0e12389c09f06fe0e0204fc713013d0dfe0b387ed05ae0b346c48db104c6042c6b8409f8dae217c42e809f046e367c34c868f015a07240e281c1037637e468d8d3701d23fd41bf48398722371a11bc071046d1c3e0658df68deb11dc22f43c980e63ed213ec70f0ebd059e36b86990d1e277c0b3827d039207046fc8d370a920dfe6f78fc30a2909f60b389e513ae20f411b8d9f04f609f43f6837f0b4a20e441d86d713be27a404f869b0d1e0d9c1e4837d07020c3c05782d7059a362419c8db104961d6c38487290dea02a406280c919ae354c3efc15d0eef00e402b46f59fde112c37a8643101e1dce40487de8793371c1c389e513ae20f411b8d9f04f620e441d86d713be027c1c983911aa636c47f980c91bee3fe42468fef08961ddc6fc8def0b02133c22f416793ae20f436b89df0dba1b640e2823f1a6e05a40b389210336066407783c90ee60ec418f814702791dce16680d305fd1cce3af80a90e1e1cb21e4ca6d06f908fe36b8ffa846f0b4c143409f9ffa354c04f8d370356346c0b3c0a11b8d042e11b8019047d028618f839306f9027e7fe8d530342028404f809b0fda0dfc36b806f02fa06040c781830322005c01180e319fa335c016807b0e361c7438f87010e0a1c2437f87730e66059c11c8d71045a042c00983c91bb610ec7f141679ffa354c0d080a50136059c1c08387072e0bd46d84ffd83421b5c0d181a51a6e346c3b8c06f1ff51d96109824a82cf068436b80b5017a0b5c16682d31ffa36246d88d9f1bf2084c2c0816706fa1d9469b818101ee346c0d285911aa51d960d58a6d1a35059e0d080a5013e026c36b83871ffe0bd469b877103461c046a9876503f209fc0b5816712853ffe36b817d030207e407b8d53034a346a7fec6d7036606bc68d8d371ff703dc0c04ff985ea02a43b88ff7900a1c927f9c6d7019a0bd43b887010e4a02a424784911fd91dde36b80c905ea1dc43bb87010e1a1c943a980a91fde37e42c0858303c6060c7f9817d1a6d3fd669b8d531fe63fbc03386dd0dae152455b8a7d04f6250c0b7819b03321d0c3a38041012e1c1438684650e4e1ecc22780a9076a032c6ed84811bed3fce0c18185030e33f466b8ff18082024a7f7c6d7093a12647f6cde71f8637ba7f5c16300ad3fa60b18dc69fcf02b405783849fcb085c12c47ed8db61a5c3438fd11fc6111421d85c88e2b1c543f64fe38dba1b6402e805b02c6057c0568fe1815e03647efc3b107013f4636d86970d0e00f401f85ce9efb00fc02d4ac79ef21b12562c01b004e08d2561c03f1f292b06067805a956b12dc24147798dae1c66037818089bf1aac7be437f86ce2b1c26f837f158a1aac378880b0e321fdc3bc831d1b8d29b618f8dc68ef32b1c35586970d1e1b1c30586010c222b021bfc52106fd137e1bf84df0a422b121bfc6d7156a2b1c55c856f1fa237e21bec37f01720df226fc6d7156a29b456383670d661bc440587190ef20b5c3fb86970d1e137c56086010c161b1a3bcc3850e2707240e08df90a8634da26fcac706ce29b435986f1101e1c4c3f98a81060e1b5c55a8ac30b4e1a0c26f851715511c5e38b87789fbb088411186a29fb33f3c7ebcfd710153f467e88ac51fb23f545634fdb826e0ce2043c08709153f661b3856d0fee1c644058ac70de71aac3794fcb9f961dea7ebc7190fee1b227e8cab90a363f427eac6ab0d913f4e7db80289fa315845544fcf8d661bca7e6c1ef022a06627e5c80d0fed136e168828489a3134405884da9f93005c01283f48a1f144c28781009f8f036402b4fc5888a01727e1c07309560f0423147578eae20143b84fc186be1baa7dfc0d702aa01627dec7a31f771f9439d45ed882a178c2f686a29f7302dc0144fb7843608743514fb5895a118a7d9c0df02be3ec622080589f5f035c0dc814b03fd3eb625a80be9f57035c0dc8fa9829608027d3c0d71f4b057402b47c381ae057c21d8058841320143e14203841202b41014fa38886016a7d0c5931f3f129c26c4f9d81b2016a7cdc43d00b53e661cf83009f2f13143ce88050f7116762ce86ea88b701cc1dd845a9f1b12947c64f9581b610dc02d4f93837a164c25385809f23129421684149f1f036c21b805888b711d4251845a9f1b10b426c4f8b86c61baa7c4c3610dd53e1e16a82869f0b1b1c2dd8f838ff21f4e40487d29f03193c3754f7f81ea03fc0cc4f7d8d8e3dee3788f798fee3dde406880a9eeb1abc3644f7389ca139c0144f7185d619f27b7c30706d20d5a7b6c24704d53dae25e84c118b5) (ReplayFast.packedGroup 6 0x2a4388872ea0331ca405450178ce6365a802c7f50f413ff602780511afd3e8e109824c9a87369c4f2c5db10c51bd603686d70de9218e1db840690771de41698023051509ee36b849b093e36a47e18da6847f01bc11f40a5814a402411b809f04f6363404f80a504f60b5c36e86d900d220ec43183b106fa0e04187832d015a06840e481c11a16350c4f2813f0282015c01d8ce8999734b47e18d2e90c720ec04f80a504f6402416b81bb07020e14187832d10c6332a4f1c03d1f45218e68589e3035603a44314cdf80ae00ec01e8cde90c701340628291058201a44318ffd017e12347ef4ffd81be36fe3398dbe90c701cc43186411b75278e69387791f6a20f600b81f103ea015a41dc09f014a09ec6d147058076015a204c073094602fa13dd009046e0b5c36e86d7063a20ec7f3838504b202cc05d81a10392070400c80270416085c0cd846304f6102469f8d25198e35646c58dad1b52061c2a48293128510260268273081220f4382828f0522330241ec2bb009a359c6a58d2f1bd60324250900514da050467744098dba066c36b8cc51aae348c69e8d951b320a540c38549128509ee0e280b3046e278c68340a585ae029410b827b014a0b5c04f86dd0db220f420481a1039207140e081bb07620df41878ffca027404c0544ff19fe202a280ac7f50e713ff60368ffd04e6368c0218057027e279615d8d0b1a86349c02680e9019204a44f290138e7240463fa87289fe31cac7dd812888130b5c41e80a5042e010c03680bf04b61a5c34784090bfe3fa6206805a8813085c2044fdf81521ca4384873902611cd63398d3088133fa402d427380ce01a469140a5814a09ca0cac06d032a3fc213ac8050e6909ce01c8fde814b029436e86db05ae01b47fe82a9013e1a6434b80ad034207240e281c1037609d403482c12022096412d831d0072015c02d8097012604fc0c18199021a00a41eb8409078a11dc6939013051e09cc69f80cb1b55404e532865714c109ce1478d3f1a1236b42508272a02335646818d1f1a7235b406484a114da04fc0a08cdf0082015a51dc6410a9228ea536c04d14d9403e09f805693cb342c6e0804d094202a2229c2d704f70c7412c427585ae096418e8d8c814b1b7436d82d700da3ff4154809f0dae006401180270fda3f7c05680bb034207240dd80970126118c0cc8465030602940e2827a814b008c3f6820b00321b7436d82d71ffa0aa403482c113ca013405290051a4a36b46d480e909421524320845304ea05ba3a3c7e50e8d401614787050e6236ea382c2c100d21b5c24d8641156e0a043b387050e4e02a40648d1d0a92353a052cd591a3e34e46b68d6701d203240524fdf8dba1b6c16b806d1ffa0aa436c8381070a0c7441e83b1012607c402b49e58dba1b6c16b8ffd0552278c1c2831d065a342a4f1c0230fda009c36b80bb039207142318d091a0633fc6888d15051e19042a48ab684f709ec683483d8dba1b6405680d11fbd1d5e4f289e90cc2278a13dcd3d1b16348c6cc8d9501920aec03380e9014b12842a48004813f1b7436d809f04f601b441e80a505ae1d5c1548ffd843e0a2a3abc0a50eae371a41cc5d3080d1d5e1c8831d06f9029641e8d7104f640146c480a504ca37f401c870d888a016a052c83d1ae23624106804f013e0a3436e86db0e1a026c05281a11ffa354c7fb8db105520b4c1c28381061e0e1c3ab470d907a35c46c4820d009e09ec0369005013e403c6d882cd053e367c03482bd0e1a20e41c2830f04961d6c3fa8729017e12340544839813e09ec14f8d9f057a01a402781c91bf23fbc05487290e121d6c3b2830f10711c366c4809f04f6403c6d8829f1b3e0af441e86970d3608a47fb8d531ae208340369005019637dc01c9011038a070468d8d3701d21c3441cc83906f91c36027830f04961d7402b870d027e1cec0945011859a1a6c34c86970d1e0e141c080bf0722128c2528f9500ae0ce41e281331f71403e41e8d711b12083413d806d013e0a3436e86db05be0aa4169828b00461fb469b80672022403c0648d531076371a808c2d304f601b4802848d1fde02fc0e48df8a01f0adc02780a91ff21ca41c3870906fa1d6c187824aa01706ac0944ffb83223ed27f4c631047520f67f4827b0086401402b475785ea1d5c125427b84f602cc807427b99ae027c8048ff71aa6030c16680650dba1b6c8058d9f055e3fec80781c9038a07046fc8d1b1a6e066c0c3827b027e0504808427b81d201347f78ffd107a02a415e8d8904b20c3c09487350e6e1c04382874d0e8607840b7816d0ade09ec4e8500f813e4024166900ea02333f40238fc69ff7027c80482cd1ff6403e41c83809ff7335c04f90091fee354c01187ed1a6e061c8058d9f0dba1b6c15782171b120af4027802701863ff403286d7017607240e284631bf2346c6f78fef01d215247fd500d900e1d0a805ccd7013e40247fb8d5301863ff41668065051a1b5c14e828b1ae2008c013802f0fda34dc0c3807b0e361c043a0900b070202ec0e481c508c637e468d8def01d215240b7500b813e20e4804c6dd0db6401e15682b100e20b4c8005005813e1b7436d80ab015a02bc1c082f9019e0ab4801c2b120030864145479d900a1e727ffc0a90e521c243d083fe9ff705bc05487430f67201c393400582de1d0c3a387050e1a)) (q (ReplayFast.packedGroup 6 0x1b740ce901d20a5247e3d9806313fe2bc45ae8b051a4e0dac1a88d29063a348413286d31a691ece03189ff1a4e0d044828b5b0f66347c48f8d3520ea41ee06c8adca0eb1b7436c8d2504c6348418e83ad1fc7035c56ec44500bd1ece69381030f662b7266fc21f05a20a2a56ec6dd0db22b747d38fc707592b7608186dd0d0e1a64025804309fa06744828b35020a256a48ec2cb04b11d8e3f7876280c7018c5788add06e22d7248bc017007220f60cf817e8ef73f8c0f147578fca1caa380c6dd0db205540ab83aa828f02b438241438dba1b640a381430755197e167905c86ff0b2c7f2406380c62bc2121c5230a3e017a031c06315b9028635586c680c71dec582907500c636d40508d2703763fdc3f68ffb0046005c804823481430dfc0e08d2680c741d45ae89ff107a0e4c7f38391122e0e1405a82d305ae0b6c03182430cbe058c050465f813e1b7468e8d251a4603243ab803d0e02197c0ab828d052206640498cba922f20f47f3839320ea08ac5ae81c1038a072468e8cff1a6624741a689170282337a48ec6d720f520f683a8b5d0dae41bc694883d1b4a0e7c83c81c31ba2247483dcb3f0ade148c5a4491d923a0d3283cc06f0dae060483c817c923b08ac05681c31ba2245c48e8cdea0f31b74011801701e241e411a483d80de1b7436b86d905be0eb40db8181107a05f283cc2a3033d018e0318d74a0ef194c300507596ba41dc5ad90791f9e41d440750798dae2cfc2b78521169141de35989ff123e1b1c3fc907590121df482f491f8d0e1a5c36d860b0c46172c5a7491d807a41d2050c7ed1fce02823d9ccd9072634740a08cff007a1eca3bdc9ff15ba0c1c3bd49178dae247c48b856f0a42247283ac1411f4e35123bdc3590ef620343c5907385de0e2a3fdc7fd0ff541c639680a8a0df34a411f8d0ca0db3fdc804506b807e414a834c28b1b1d2dee1c38b7b20d22fba5d6cbbb16f72dec1b4837118312dee5d6836b16f541a61b68b6c9f473e8c2e98664a0cf373424d8dd4a0cb07041c2506381e2060211fc1bf047d418603786d701e2064c0bf505f860e0dc41ac419581a2065282ec4a90cd5202e406880b0de5416e69186411a5d3f8605680d71fc1416606b814b00ad415e25a866aa0ab12a405f4d638076358a828c2db15960e12827c0cf204940e616d866aa06f03c43f64df5842e08d266dccdb1bea32dc0c28cba9beb062c0c38cd899b7336c68e81891979358e02b80b10cd533060e28cc0959702ec33547df9a960694688475783421f7c00b901d15961d5c0a78cc1863e04f2565c15d0726035c0ff47df9f4e1d5c3d9c14f063e3f9c02b4757a07233fc0d18d008cbf0adc02780690cae197c14080a90f661d9a380c09f00c6013c15d80a50d2e1a3c3ef80c9209e2b2c03580a90e4a1c0438d90510c1237d40158039007a00fc804823712421d5c1318cc11ac611b403f4921924240dc6624df5813e015c02e80db088a37d2828c09f20a2015c02e80db086637d2828c09f20a210cc2168df4a0a33f4400d80a50d2e1a3c02f80ad015e02c47f38381082a0d0431e86009597027c565867320812b2e03180a5013e1b6c36b86970d1e18248288acb1f8a01cc231845f00360eec2459053819e015a7e2c6731bd134e601e8fc495971b6c36b80b1016e02ec05e8057070a0e0400d8039007a00fc7e883412012122c31b8461208634e45655051814a1a3c34b8609013e1b5c06d805700be005400d8039007a110c8049043159634e42518462a09f1b5c24684950936128424f90411bc2377c0e4904d8b1a1602820c6d71f8637a406d842d00bd40ee24f849b092a123481d901b19a237a42168ac180722b0281fc6d71b2a3f0c6c947df80c61f7c04f4d7d8fea1d6a69cd0411acd248614a82911aad1f7e3ef81bb0726035c0ff8057203a005c3bc47df8fbe015c06d88318ce635323efc6dd002e00e401e803b0fda402465e819b1a72336c68e8189052a098c4904709829e015a077c153027a028600b805680c7027c15d80a50fbe018c38481c5063e02841be8385070e02d405e82d31ae603bc0a7813c81df08fc6908d3b0346412436e86d7004a03bc2318ce1033236040c28641106226ec05485490e4a361438085810e9a160c0f14709814a018c3ef809f0dae341438481a5036634ec6c28f93107719cc6c1406380c6019c0348d211ae6070441d47df818203243ef8d3a8e130294682903f009a027c82482bb01521ca438487390f4235f469d839306fa0c3c7ef4d7d809a4124826813f0282338401d805d086210ec2228d7f1afa361c1d985d5080d413681f904b809a04aa824c6d70936127c6c08fc31afd3f7e0268fde8fbf03143ef8cc2a07f038c074903ea08f03340545045901a1dea6fac6730ce237d2821c5d70bb63792820c28d051e08dc6ca503f8fda348281ec0bb070940ee36b80731f86117c66784771bbd40e60d281ab1a3940de1478cc09f7f00ec7df5035975a19745d450339b02176c6ee471d900e1c72818cccf0a263352817c8070ecd4046808875aa05b07e41d8502b809e3e8a565cacb159140a60d18187015201f4813c725100a1c6a812c06d0072024a811c657139d40865f6865717d5407e36e901d00b2052c0a28198a03b1b7401c803b03392b2e32b8aca8deb128c37a501b8936127c6ee47118f4e) (ReplayFast.packedGroup 6 0x366489e84a7076e45546cb8401082e10646c8803f00c3054403051438e561f943e4849b217742ec6c7506ba286052c8488d950cbe365c2478d73009e44e413984b5096641ac0549165818e33148b1c03920a541ae6ca8d93076e348c6cc8549091e09cc39388070f5e113c233846b1b2241ac66251438cbe365c16780d91a46365489c86d70db234f406580ef220e02fc2cf8d990a92450a89cd139057e0af46bd5139a272363a077c4b31ffa12d4246865f04e602a4394872b0fea1f943ad878522c603bc8b251699b76459e2a48dc0a2cb02c4167830081df1b6405886dd0756459418780eea2cb0e1c2598ffd22ce42b48b28d20a2cf12cc7fe8d7b22cb0b3c10990ef04a1458e39587e50f9212346ca8d231b2e366469e91618a92457e2c48572a2bb123424b90a31b95455e8ab8d1a93d336a46c586411b61275e4ec89d706d627a2860c5910b01429685290c11b153ffe1db8ffea2b701a47ef51599a62129469651538d1e1a5c1fe86091b3245548a951578c82341a8aacd9f0bb635ca8a9cd9f1ae6341c37683111755454636b86db00de01b40398cbb090e45046975139858635ca68ac1b1036a345411f8d32992735ec6ea86d70d2e1a3c3048dcb0bb6324a850c6d70d2e1a3c1fe85db0c123254376913896ef42845bb514f87122dda13dc27b1b61453624690e6a2971984203511ba236367a8a4cdcf094a372a5f1c6d706aa1bb45f151479b2e12946c95145896a12a46f851438b12231a85bc6d71bc236646fc8fc306aa42dc6f5514188d622d289fc3b721a944f66cc84b11b2544ee0d681af1ba1404680880a88ecb0af43b251339baa44cc6bd51399be23664070912ca26f061c868513586aa432c0b8856b089d44ce36b86970d1e0ff42ed8609192a195c64951318f3e44be40387aea25b01c416480be88bf01cc22f512b81a602fa894cd732126330a893cccd2126363a810c5db2041449636b8dcf1f263512891c32d070944860699114a23f1b5c231c07308c54476810865d17dd446e80b8d8aa2331b6c03a846b090e2f3e5e88bd30cc22f3a88bc64116d9445616580bea1fb37a46fb864121f9444e6cf909319ad43f61fe86970d1e43f46c150a385b2428a882c1ad00ce4412888c0b1017a0bfa887c4b52215443625384b51bed442e16c866aa2130ae41618d74a20f12d4848510581d2440e1888fdea20317545f550ff9b0a37e434b868f1bc243f630490fb8bb62faa849c2c9212543e63fa87a113c943de18783849bab027c6ea50f581620c025f6cdef0d2e1a3c304903317d943ce6f486d90b3e352c2c48be6a1e302a439487f50f421004877c5d30ccd43b666882ad14eb0a4453a50eb895e19aa874c4a921cf0b5433546f59b3233146cb85490dea365286dcd1b21b63752872cd0f1b26372c86dc0e906aa05ca81fc72b0fca1f2439388070f5e363c6c9903f1a7a36646cf844f0dda11942ba85830b12365c21484d282871b5c6c78d3d21b636646cf86ed0aea075c0ea8c0f02862462397c72f0151438e68a85491a213fb66fc85491fd943863fa87069fdb1b5c7f650df8dae372c6e88fc30a92373286ed03f0a9236622bbc6ed0aed436e69e818519c5436605680b905fd435e68a8cf519aa03a40c4816ca0b7416c69b50d58c821152869c36903bd434636b86ed0a9226f2867c68f0d321452866c641218d432e15f8355001e00440b9844d05051c463888404a1930a3c54350c78a8a2f8280dd01b1bce125c6f750c59ba2071c68650c38e4a02a253ac38906aa29d2860d0a50572363a85fc2731a46084c3994ccb8dae126424e8ccaa17b42f416282c71af542f66c482c31ba942ee37685490aed42e636b8d8f1b2a1bb42a48c94a16f19045f047338e66093285acd1b0dae1a5c347828317d61d9c30488071f861c9c688849b0151427e36b849b093e427a859c1bd039235123f9c8090fe61a0a858c75f0f9a1cf409850a18dae42841b4836d17c52dde36b8b77181e0dc45da50af8cae2eaa856c35506e942ae05d90a9817219aa834c0b90166082c1099068a14f367c14e8d70a14b0afc15a8da4a14717ec3364fef89423fba808d011049d428636b8ba106d62d9a84fcd4b1f86352284ec7e50f09426e05680b9060104ae67680e50255426624c80a8a12f2dec5dd472d8e5a09fc3b5c7cd0ed540060389000a12b425469b429d84320a7284ac3551b3d1e6e3fa879a8f4f1e243d3509380da0a7c1435091859e19aa813d0270151423e10c8234a11b1c9c054508b9b160d546d24cdf80e2337a14ec071053a0a22229c21708a542260748128a10f0d5413f508381ba420a842c2cd0701420e11f869b0d1e3fdc0c6833ca10301a413f426b814209ac3b187fea0ff1d5c054417d80de1b7436b82cb05f602b4069817d20eb1de4078819e9ac70b9c1c74cd986d60e2a48fc6dd0db60ac415787c185920a2a3d9c38f0f261b2c3ca88028efb20243be415b815a0c02081c15b0f6634940818cd90076015c05780db1ac634c43398d3682b7040c66c815b1a4d1ece0818cd9007603640ac80568e47037418041618f821e2439141038f66349c0b08102831b0b2c18041038dba040c0cc895b031a34723d9cd27123e347c3d9810320ea00f482980571f4e336c05780ad131627444bd838106d634a23c7c7fb0f1d41f601f805ca0eb))) (q (q (ReplayFast.packedGroup 6 0x5ac19e8cff06222e3c5d584870dda129c699440ba04201dc03882c90516102c6ea80d9017e40d41fe90df229219bc6e9503580ee09c42059127053a357c0178d7b009e40848338dd51b9a019c03882c90516082c6e583b70bb605ac68680e91743004c38188070f3e218a121c6db090e090c5d090350622360c3378d86a06b2e3c32a9034974336241888ba0a1bf036400c90b58866016a7f4c0d91fd12e8636b8df722263fb42358b8a910b038425280be881701dc03882c90516221400c80d9017e102c02d414381b2050a442d021217a01dc03882c921261a6c347901b02d60cf485a90b1110a36046888de919a2031c88248858db6424c2438071053a0b24143828d0516019c34786970c12406c7fe820b04e22e8486f90e12252360c6aa846b018e00bc6bc9029110a34ea870c6db090e0c446898cb91a1e11ac88c85db06e2318286fd09304e22e3c667912921be360a5c7c6d7171e2e7a667c5db1bbe333c86fc46b172219845c94b8f975211245c74ba180ce346c6fb9113214e379c0748ba0a16b1a3c34c816b0a2942c60709027894e02fa0b5c07700e20b2414580d902d5408603b9021096612d4058807105920a2c347869902d61452810c2c90cd53ebe0638fde97430edc017846b018e01fc0098709a1c21c7a121c6db090e1b5c8718d13197211ac5e58c5306e22e2a0b5c0230d361a3c0a1833502a204f20a1c0190e1103be813807e80ef1a5c347807701de416c0d681ab227637346bd8d8f1baa343428986410c12372c64985db02d62faa077c0ef1a52441c68a40efa20e44ea03bc27301de050c82d8ba1048601dc6e68dd501b219046da88850a0a2f861fe86d721be3ebc216805b007600e480e8cdb1375221606c839f110705740ff901d00ad01de34d868f067a44e41aa80771b0234446f7804f042603a41888b7116da1984858825080ef0d5434d868f067a44e436b80d900ee15145f091570c820c446c4473b889a42dc5bb8be3073e371a226c54921c60c446c2407786aa1b5c441888516ce2db422591570c8211340748d8904264414098873b0e721f943fa870b0ed21d14009827f02da00ac03b828d0306024c66b42439742050c82d868f0d2e18241218dcd1af6372c6ea80d90bb619046498beb02d236d44e6901d1fd5090e34781430d2e18245d0905b0d3603bc19e8355048636046888def20660c445b542439742050c82d869b0d1e03bc19e913904e6433c12184a72041090e06c86d704861602810c3550dae42d487d902116cd43ee34786970c1242e46c4864116f635e41cf8bbaa1730c446878d1b22ae43ea85ac3550dae15145f08b670c8236247fe82130622343c6808d131a36455c2ed80cb21694086058868f0d2e182436d8b6d16d619042248d891bce2d8c2ec8487090637f401c8f9a9743050c82d869b0d1e03bc19e8d8f1b2a35cc6838d9f062205141fe8505110d226e01c805a910f1b5c6cc90dd0dda2e820a2c6d70d2e1a3c6c9860922aa15145cf41438d361a3c077833d0db60b3c32f8887020634a46978d2119fe34c406c8311028612cc05f806d028a4542443c0ef110e050c1fe84b30a0a197c167869b0d1e0cf436b86db01b202fc03684871136373486f8dcf2282333244dc6d706aa221444f88a71136438c22483111b01221e32f82cf0d361a3c19e86d70db6363c6ca8d731a0e03641888143096602fc0368891111605162438449110d050e3478699220e1452077c14301de416c28581449f5f37446a286d70db2167c6e7858919192fbe0c38cd683b737e436c90b8828b076c0a247af8f5e3eba0a2c68f0d2e182406c86dd17de37346bd8dcb1baa44cc2ed864117d605a44e6901d02892fbe34786970c120d545f78d811bba40846f74bef8a0e2f7e1aa8bdf0c822fbc37690fe97bf1a3c34b860901b21b646f38df90a922f7c48590b98b3e42e46fb505ba0b6040a89ac641223942ee2a290b6a1731b5c1aa8be317ba16246a94bdf8dae0d545f18bdf1b1217646fe490b888618e47e8805a81df03bc0edc0dd0d361a3c0a5890b073e0cd40ed813c9217052c1038faf0a3e407a3d7d01d20b1076e00b905881df197c89c81db1a62347406580ef2121076e848865f028644e4139848d096a12cc077906b0986076c6a780cb2289130e6f480cb1a95076e1aa8ffd0db2167c36b85490f5e2f74403879f02a2242c0ed8d491a9a0edc26183fea0d7373c0658d448f5f1ebc3b387430a9244d20a1d13904e61b5c6ca8d73009e41ac6cf849b0286052c81f80a92172052c06c8d231b324284218805ea07f36546cf849b1ae6013c394872b0fea1f943d087c9217640fc6cc50bb9b2a367c24d90bb1a4542e67c991651b2d42866cf86970d1e364c30491552171050e6ca906b1b3e126c6b9804f01b2348c89c82730dba1b5c34b868f1a7a44f40a180a90186032c6628d9700da00e48508443085a180482190b91b3216042658095028b06640a28056a14300e406c80608287367c24d8d73009e1ca43fa87a1028640fe2898d93076e455420341438e561f943e48727100e1d0c69e8d9f093603646b98d8f1b321bb42a48575028616240b790a1001e40fa89ecd3d1b2a367c24d8d73009e44e434b868f227a02a40658d97228e129c25291551b32182485c513d9b3e126c6b9804f01b21ca43fa87a12286) (ReplayFast.packedGroup 6 0x1b436d9025012e407c1a3c43b09050a7636c859f0dae362c69e8d991b2e090e1c481458a92162460541438db21b7403b83ad0d361a3c36d84870336050c283833d0815050e36e86db055a1b5c36c859f02860d54384854912ea2f2c5ee8bb514fa01e40eb8cbc82871b642cf8d8b198a34f46cc8d9708d60e242c48bf880ef01dc05980b90342050c6948d2f1a4201ac02782c32156416c69b829d21260a1c145849b1a3e32ec1468019005e051407780c7018634c47d98d1c828b11b42358d2b1f2a34c20a1c077034202e405986970d1e019c0a281431af6013c834896b217a375483382431b1e449c14e828b1abe009c86f86011ba63e442eb82651b9e031c3994243828625ac8338dd5217a01dc6bd90691b9a05140d080ad0d361a3c3208243067a0d1c8598887085a226c0278067199a030c0548727100e1d9c02d8281007a0a4c6af488780ee050c0a28d7b1b9a25ac6ea864104861a6c347833d068e42cc0de9067217a41a40278067034202ec05680b30d2e1b6c83580a90e4e201c3b38281051a221c01c8097216a120c30083b9084e1052443cdcf1b9a1b7436d8ccd090e066c235818713450d1e0e58db502ba0e7c1a34243815a06e40e38be08287051403b80b901661a6c34b868f12d6090c6c08def02860cf46888311110e3654145802721be18046f68f910cde37a2443cdef06aa2dc432b8b6c828725ac1218def028a01dc05c80b30372071c6f586ed110e0d546ca828b028636ea443cdeb21e612dc6dd814f2081090e03b80b90166090c14580270d1e25ac0a280bb0d2e437c300873b88621052121c077048606f434d868f12160cf44b590bd028a02b439d842d1136221a4b2c641212d221e34d868f067a1b740cd888706aa25943208b7b12f62eec66d8701028d25966c48d5319ae346c188818712c1221e36b8d73198a341c69e8311030e15144b3473b837a02b434b868f081600e485a860112ca0d5489a86970d1e180436d8d891a3637f41888b6b02d6120c309842716c1090e34d868f12160cf44b5814507fa01dc05c80b30d2e072c39d827121260a2c013824321be18047c8424387fa1a5c34790df0c02090a39dc88706aa1cec4e748879b3e35cc6838311110d242e4b5814507fa01dc05680b9016606e40e3890b085a407c5b1801900720a2c4dc4b63815a016a4dcc6d713720d545b190b717c625d45f78d5296c715247f68d4f19aa19040c3897a939f1b5c5b68b670c823fb24dccd9f198a34f489b8d98921701dc0e381b912d605141fe80ad017202cc36e86d90276242c145814307560c02485c90b2176076e2a48be303b525ae855807692cb06f46cb8d3d1ae6341c24780cb2209102e36e86db090e066c4b2835502d625ac1888d831a76102c661496b9a02344c2058cb892cb365c69e8d73198a341c235818706222592485c6d90b3e1b5c6cb8d3d21ba36642c48b9d19220dc45ee470999aa353c6f8840b830e11ac4b9416b8dae2db45b3844916c50516033807701763ff4848901b028a37346bd8dd51b9641a41db85db02d63434074840b0c82363c893829d1abe00bc5d0440b8d1e35ec05d90911baa372c2ed86970c121b746498beb0a9205a46e889cd1b6a06f40cc8157028d05ae6bd80bb212237546e585db0d1e1a5c30486dd0dae049c0dc90c51a8a152464986411b1e449c8498187033626e20a2c68f00ee02ec84886970c121a6c0a28d811bde40cc5c780bb212237bc819868f0d2e182436e86d70372071c6f586ed17da32541aa81691b2a273c849819a828b05ac03b80bb212242f434786970c12406c7fe8067034202b405c80b30dba1a6c205833d175206f45ef814504e20a7484982870516066c146820b12d6242c6bf8d051a7644a46aa83b701d2061c01780c300261c2403d490b8622343c6808d031972242c2ed80c31a322e7e132873292d725ac5cf8d7f0baa242c6c34b9f92d6242c821496b8dae2dac5cf816912d5051634786970c1205144858ccf1afe35cc6c383550c8244025efc68f0d2e182436e86d71b12346c6f3890b062237f42ec8b6b173e42540b49093033625aa5d4d0cf08171a3c03b80bb212202e405986dd0d361b640dc81c717be3fa41458143066a0eac8b38b7682d71a3c03b80bb21221a5c304869b02d636046f7903308162e3e19e8d11062242bc5d4440b9bd21b640dc81c71a96167c6f585890dda32820b5c0770176424485e868f0d2e18240d086d70d3605ac19e9021037a102c03a9093171e0514667912906aa4332667c31121720d546834145828a0d5488b4b8fa036019c6c48d1b1bee354c18880e901963f7a205c68f0d2e182480d8ffd0dba1b6c243819b08162e3c6c18cc31a7611ac88c818712ca0dc44d34b8f8db6121c8708ccf171d102e6c48d1b1bee335c205831108d60d545b15021a19e05ae03b80bb212242f480d8ffd00ce02e405986dd0d361a3c36c81b9038e2f7c7f4829d0516050c19a83ab16ee15246b68df11a9e424c0b58cd49fd342846cc440b80ce37dc88990a71aa605ae23580c7005e40a203bc6db00ee01c484982c905160064810840b1a5234bc6908d371976036405f816b07fa141444290df1fd2456469984871a6a11ac37685d718c105ae03b80710592102c06c80bf204234dc6908d2f1a52424c34d86970d1e1b6c3048d2d0bb6)) (q (ReplayFast.packedGroup 6 0xe436c86dd075a1d5c0d680670192013c884849b01521ca43fa87a10db21b741d68283115e259c24d804f028922be24d804f13ca37823abc0390d361a3c6fc854917411bd636c86dd075a066c22680af12320e243ab86f5009e22bc3768d8492331b740cd8d531a9e15248688b6119b61cc601d87308eaf1b5c1c486f509360a0c66a8709830e15144c146f58dae37e466b8549030e260a0a2c6d90dba0eb42cf81451062354a0a2c389028a0a0c3398df0828b1b5c6fb81451bf115c636c86dd075a44240d680670dae35d469f827b1b62013c1418dad0ae200e4067890b009e129c2588dab1b4e1c241db85db0e521fd43d0805b082e10022b8c04f035a019c66380c301521ca43fa87a1220a34242898d42889b01c436e86db20060a1a141d109035a019c36b869b0d1e15243768b6116ee303c19e814f123207740ec857501521d5c3e4424380ee050c88481ad00ce0b741218171089a01b406780bf094e12c47fe86f506aa15c45b88727100e1d0c3b38283001a15140b94283819e00e403686db04fe0a0c1468641012e120c7cd86751bf91bd680b8d9e889b01dc0a186d90dba0eb4121819b089a0d5436d82ad0a8a2e722b8d0fd1bbd113688486d71ae634f4662804f0712061c5f08559130505c603b81430db21b741d6857112d61bd44b5910902e2076c6c242438dae27a484590c6828701dc36e86db028601c416a82870516006410c82b1048629dc22689cf1b7529de0a182d51595113636d86dd00ee050c03882d5050e0a2c10c82b10486034400c80bf096a273c8b38b608487050c16a807105160864143828d00ee44240d68067048636046d48d671a96013c1318389019245347fc424380ee050c16a8acb0db61b7403882d5050e0a2c10c82b10416008c12184b5019e02fa121c6d90dba0eb436b8a69019e02fc25484b30b3e3ff42268d831a76090c6c2444d80ce06b488488870e521fd43ad86d90dba0eb434d868f14ee0cf45bb8549089a35b4131824a94ef019c0d69109110e1ca43fa875b21de0944126830f04c604f40a78d5c94d31b5c36c8d3f1b5a033c2a480bf0952167c6d5858918162f741b58c90828742ac0a149b980ee29a43968c93137129a636e86db055a1a6c347833d0dae362c6b98d991a0e15241888b6114d22d8c4904967885a016a37ac6f51b0a15245c745718db21b7403b83ad1ae61bd414e414380ee44240d68067028636046ca804f04260d544b384b900723e9c6dd44b99b2a36a436e86d70db60ab46688291018a29f413f8a870ece201c39380a90ae237ac7c98de9090e124453c8ddd097211cc53b84271bad259e6ca83551b521b7436b86d9075a352c1c484cb019e00e44b388978dae2ed45df8deb0ade102c5db44cb9b2a36a436e86db21d9050e03b86d70286132c7c9889719262d9e5f7872d86aa01dc88481ad00ce1b7436b86db055a2d9c14880c514fa216454185490896361405482130e59324e1aa86d71f261b7436d8dad0a922d845b182a91ab229f41498cc717df00e47d948978dae3e4c88481ad1b1635cc6cc804f093215245b0889717db00e47d3489782ba1b5c7c98d9901be019c66280c501521cac3f287c9112e08042c18572912f40747d344cb828612a403b9109035a019c36e86d70db20eb45f68d731aea34ec06d83550712032444b8bbb176a11242258549176202a46c287250b0220142c184cb0e9a078c0f28185030e04fc6708cc3008201625f6c14309521b5c82686f497d7144c19e4be1835a019c36b8d8b198a34f40c380c507122f7e0f1898b13061d4c225907e94eb1cac05446f5809e1b6436e8077075a44240d6806712d600e437a835517be2e3c2a48d4f071203245dd844b01521cac3f28785215a113453a8dc0971f00e436c86dd075a1a6c3478b8e97bf00e434d868f1b5a2ea62a48b8f96c22e3c5bb46f5807201d436c86dd075a12dc34d868f1b1634f437a8ba1a29e2d845c7c33d14eb053c829496b8dba1b6c156819b12d60d545c78b9d0a92353c53a8cd4973b1b5c5da8a7d07120a4465e4b8f8dae34fc6638dad030e15244ba496b8dae362c6628d3d1b32061c1c485491305050e03b896b1ae60d540a18b8f00723e9c6bc4b8f9aea35cc6c186dd0db60ab42438cc308d60a4453c4b7b96f636120a1c96b1ae60d5403b8d750dba1b5c36c83ad028634ec067803907122ed42a489671b0925ae03b86d712d62dac5c5c4b521812dc6247904696d7013c88481ad13722dac1aa821316f637c42478b7096f726e401c85491f4e2d825b8c0d700ce36b406680a90e4e201c3a1876704fe0a348128195030633d45b6c0e702d92dae01c8d990a922d844e7c15d20a526e636e86d70db60ab424389b906aa2d9c4e78dab1be20a442a48a7c96cf1b7436d82ad0dae331c66a854914fa24845b08b63807a3e9a5b0c6dd0d361a3c36c833507522dda4e7c6d708d629e45e582910a9236b24dcc6dd0db60ab436b869b0d1e362c6628d991b2e15242358a9b1796314c4908371007a3e9c19a8b8a92d701dc88486dd0dae1b641d68143019e00e40b88967896a242e2c0840b8a46147c02c4171819e013c0d68067053a0d5410988870e4e201c3a1876704fe0a34812840b030605c40b680e921c5221e3848dab1a9a37c406490988e13123c05480cd019634fa205c039019e) (ReplayFast.packedGroup 6 0x349c69286dd0db62d8c3318d1f1a460aa4131828f13ad09ee6948d151a4a013c6998ccb0dba1b641c383a916c6347c131872d17da32ea0a2c1431a42013c697806b00ee34a48848d2502061b7436c83ad1a3a069c1c480c9028a09ec82d8d3700e2126c22582811ff20a3432a828904161cca225cd370e6a349213dcd291a42040c34d868f04f6125c2258d2d17d6453a13dc0c9034e013c03580a90e521fd43d0827b1a620a043ab472580e23e1a13dc4b50cea199469a85d30bd2218c696414580ee050c69486d90dba0eb469091091a4a34740648d2f00d6069c0278d33199602a439288050e9a0e240a282810eae416c69b807104f619c469a4757809e12a4335866505aa174c85f428181b6098c1338d1f13c634d20a2cd331a3a032469781030dae1b6436d8d310b3e162460581e5089204fc5fc9163090d050e03b81431b9a36940a281cd0eae3754140867322491d5e36b82810deb06f45c542819af637442a482811b690b7601f8f8e850336945b18d5f04c6198c6d28d5f0dba1b5c36d8d8f05520a3c4ef4145828601dc6e680671a8a068c0a2906705ba36d46d28d45019235ec02782b701521c9c40387671baa05c406d84430502016c6c7801504f50a0615b86dd04261904140828d051e0a446af8ccd007a4094829815703310b766ea8da5050719c46e9427b81b61b7436d844313c6016c00c803905620a220b8cdd51b4a19cc6e741459b6a35ec0b8814484870b543364195807a016a0b8c4b50db21b741d690a90dae1a6c34785810a461484283833d069d05166a281a30db21b741d680671ba212642a4814521d212a46d280c9009e0adc05487290fea1d6c6c78171056e013c1778fa282e3363c06d8da5056e013c36e86d70db62ed4606827915163fe4154826713c6374a0a2cd450346019c6d280c9009e0adc6e8849901521cac3f287c90a92457c6e7414380ee1b5c0a1814502e23e4c0ca8da91f8a37ba0cac14300ee1b5c0a281711f260654121827b1b7e0514331824284f7198c6d1416b82d60dac5c9424380ee050c0a281710dae3e4c12181950d361a3c13d83351b1a09fe1aa896484f706f406b8882832b44240d680671b6236246fb804f091e03340548727100e1d0c3b381950cc6371a0cac0d7035a019c6cf9095042609fc146829119ae40940ca818316da33f2121c6d90dba0ea43318067035a442436c86dd0752090c36b8f9304f620ec36b8f9316c6057424d8387035a019c8b1804f0ce6334c6b582630e5909ee16e81bd0d2e1a3c4f4908b01ae229c05f911d09621822121c3870dae3e4c0de8db11b1237dc06b8b63091e03346b886f504f6335c146828f204a367c0fc87570b0105c60a2814300ee05c46f78deb0dda090c3318dba848720945b18dba82e30a0c0a281710486198c6e042438d361a3c2a48b770f5e0cf20b8c077028a05c41218d851b322d9c5b5424380ee050c0a282830ebe15245f18b61048635ca0b8cdad02e215243318b608ebf44240d6869b0d1e36c46c48df901ae013c7f7854916c22ddc0ae8b63061e0cf46b881b9041a098c103824b0b061d7c3e687cb0ae50a0e0a2814300ee44240d680670dba1b641c383a9050636046d48deb16c6013c7f78d6704c61cb45f68cd0904b359c6d486dd0db63654154835521910a0e36c80770dba0ea40a2866305051dee00c80568e5b0a540628ff88deb35c4062829504f5198e03880d702ba2d8c02b80190072247c14442838db201dc36e83a9028a05c41218d7316ce2dea121c077028605140b8824309362fb40278077028a05c40a19109035a019c4dc872d198a031481f80a884871b7436b86db1b3e42546fc8b630a920aa46b8828f14f905c66ba8d8b19262daa0a2c14300ee442436e869b0d1e1b641d68243028a36046d48def1a96013c1c480c90dea37ac0e3833d1a222eb4188865716fd051612186d90dba01dc1d6869b0d1e05140e3833d02e109ee6c48d71009e098c7fc41718a8a2dda0a2c6d90dba01dc1d6814302e205146ba8d3f04f636c46d6804f050515c636b8bb5177615243208df884871b6436e8077075a050c88481ad00ce1b5c1218d811b5237bc6a5804f071203242b886f51bd6198c01c80cf1216123445546639b52352c06480670dba1b5c668819b089a061c05e898d1316160433185830ef51bd66a58def035a019c36e86d71fde1bb40548c0f177e1c940b48805131a1d3480e819b03c6077c0678589027e3ec46f445719b52352c1c48def0db21b741d68d9506aa2eec32b8bbe84871b6436e8077075a050c36b82430ae2051437a88251aa600e4067890b094e20c2412d1090dae209401c80cf12163624253883a904b03241c481ad00ce1b5c412849b0072033c48588ab809e01c405e84a7050e0a3415086731ff2098c6b54825871206b403386d70072033c4858757809e01c405e910d050e0a341508ff304c635c237ac56d221206b403386dd0dae066c22680bd0b02160c37a8d3b1aa6427c65e804f018a02a488287291a021fd428987a113ca352237ac1ad00ce0e2406487571986061c41286f48eaf06b4033804f0dea061c66b849b220a02a465c872921f240c237ac6d717bd051636c86dd00ee0eb40a186d70dea1d5c1c481451b1241246c2854911560a0a3abc0390db21b741d6869b0d1e2ea46a74145819e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a603b81431b9a112c06c806f0dba1b5c02b80a921260b24145802302fe067c0ab8db48153112c06c805700d635140b2906f034a08fc0b8869b0d1e0cf403191391b1e19046ea865f1b9e41ac24780a90e521fd439c8db5027e06940ab812a84cb09fc5bb41db9b1a19046e3414380ee112c06c806f0dba1b5c02b814321260b24145802302fe067c3808300828701dc11f869b0d1e0cf406c844b00b6050c85e816500c61b7436c81db075612e422082648973036425c444b8076112a132c0d9047e1b7436d8303055e418401c905300b604fc29d8264897301bc36b83010a6a02e4831444b80de1b7436b89168893454c6c9416b96ee455c224844b02d509960b88075007218cc1328d810fbe36542618def1ace37b410980692076175c5cf426582e201ac8ab8571036209943208cfd0e1e039425c4265836235cc69e8d9f1b2e355c6ce83110196175c13290108c67036402d86870d2e1a3c36d90b5087a18242e786368a6b1b74180830301720a8c265c19f1f6912e60b8806b22ae15c405487290fea1ce4094844b862235cc3208d888287197c1678077047e1a6c347833d01b20594031806f0dba1b5c36d814321260a2c24380190046015c0bf819f0e02055c5bb8dbb04ff1124685827302d5050e167807701b21b7436c86db0286076c1d582fb055e00e4829852700b509ee224816a84e70c446bc416b82d62dca0edc16301b201bc36e86d700ae1ddc00b803b1079050e0a1807682e301340278d04828741e405d909080ef01dc66f81431a5e416c0a28d2d00a2125c1db817103b634946948d2701ae337c69182bf04e605745b180571a3e005c0158039007e0a3c37a8cbb1a5633fc062846d036203ba0edccdf04e634a468e81a7028a34b40288d23057e349406480a90e521fd43d083890db21b741d682d903b6085c41c825a83b7349416c8cdf1a461b7436d8d1f05520a3c4ec866704d217ac69a4171828634bc03b8cdf20b6051469683b7092e0b646948d23057e09cc06c865f02e234c469a841d03b6347413d803900ae057469341db80a2069c06590f0828709fc6da827f00ee050c0ed8da501ae337c6c78dcd0dba1b6c0ae8b6300ae357c154803b0072407401f828f19da33342658dc883b7035c66f86dd0db6076c22582af00720a0602b815d1b6909fe384814300ee1a6c347828109721ebc19b853504fe371a29ac2d90d361a3c19b8b7720ae45a225cc0d702ba017c02b901d040614d41a842818286035c384835500ee337c14090a5035a09cc36e86d90db60e1c1d4815d16c6017c02b82a90032005c01d8039203a12e437a8633061e42b43c387850f9a1f943a487b50ed21c9c6d48cef19a224840c4893c8e4f06b436b872721963e4c2b8854521aa436a319c6970d1e0d3412e86330e5710c42ff472786aa06b486b854917c6436a37ac1b9064604f225cc0770286035c36c82810dba0ea40ae80571fa200e401d801900be105c36d8cdf16c60aa41c3870906aa42940d6827305b2051412d82590dea174c187832320ae42b43c187870f0a1fd43e687e50f421d243b490d70e4e359c10784b88e4f06b486584990a9210048724709828601dc66f82811b1a035c6ca8d8b0dba1b6c0ae8b6300ae0aa401d8039203a00fc6718cc512423644265c489031211b449f427f84fe36ea140c0770286337c36e81db0db6112c157803901ba0a02225c0dd05070b2c17f41db96c6076a140c05702be050a13dc0dd0596337c36e86db04f60e7c5b182af05f509ee06e82cb19be1b7436d844b03b71a6c347803d06fe416419b4171859617ac333414380ee337c13986dd0db6050c0ed8dcd1b4a363c13d8dd50c8205c406d828100b600ec01e8039203a0aa44908cdb128d0a066ea8da508860a0a0b8c1db1b9a01dc66f8273028605c413dc2d920ba45746a281a31b4a032466f90a5028a372c02880a90e561f943e48dcf221612d48b08dd083b71b6436e8143075a01dc66f81db1b52352c6ca84cb07120d5401c80cf177e2eec44b910f0cae37ba0edc077028609ec0ed870906aa1c9c06d82808e5b085c11d4239842e08e2384c0db0db21b741d68cdf214a362c6cf8d3d07121cb4216889b1a7a1b7436b819b0e123312396ccdf01b6364c396803905011cb624d8273035a362c69e80c900a202a439487f50f420edc1c486dd033633140c3898b229626322b8c48f093637da0edc07702861b6436e83ad19be09ec88d83550e4e076c14e86d7015a02c42c085230a3e017214ec05b0a4e015a0edc29d03b60d546d68d4f071215c213dc07705b2417413d47278dae1b6c01d8039203a00fc66d848912ea25ec224897284f701dc0a282d902861b6436e83ad035a337c8528273221602dc05880bb096a25ac14e827b14d200e444387270e52201c3fa87430ece1e84865866719be051413d85d30bd61cb420b805a8e5b1cb42008ddf0cea3792387c70f1aa50a06220805a828701dc06c82cb19be1b7436c86db06020bfc1d5814305020aba396c497091e377a37ac0511086229442c822f1ac9198e054872b0fca1f242b9444b855e0bfa140c1630eed09ee36c859f00a2364c6f08ddf1a920d542c488a0828b12cc8514143807a3f1c19f837e80ef050c0a2807704f6416c3318d2684f71b5c37a4077828a050c697806b00ee34a4690910904f6) (ReplayFast.packedGroup 6 0x29a6022847b07760fd24f4c4e309f927961b5835a93c70fac27e49df826e2766360851493af1b0419b49cf87d615c24dcc5790aa126363608137066d191e32b864692eb07e41d549738b5a00a24b5c2d30701259e08c84fc92cb16b42d58028928f138c2a7492189d2154248fc06b00d2191a48cc78f07190a661758298922f1fec3f0490b8ff61b22457c5a50c9122ae16990648f4b013c3d2900504fa4064004824c914f005c11a474f83be1d3c03d48a588be118c1dd848a9143011c11d489b8e3a1e7a3b3c04d0ece3ef40984897805a013406188830252221e13a871a9107062c03d48638d4e08ea42cc03901290bd607b82f48afb15f4421c4e90a9d20f60df80f702f120ee3278488907302c4057866a90630364412c03f1f35203627485790a9d063e07881b7031e05e2404c0c7006211cc03f4807807a1c32402c2ff017a13523fec44100bd1fd605682fe8bef02440cd45f18be217dc35147f18b3213423f7c3bf07e90e761d2839d0dd51f96253844109b11f8e21880588fbf038418047dd89261d6a2c9c593040d1f6e1cc86ea8faf036439847d584ea3fd23e8c1c5059a0e4418f837a8f9f0b3c17f47cd859a072485847c983921f223e5c3b307fd11260e284488e9f1c743a7432f865e0ca435147c985b63eb23e1c47300f91f0621d805c8f6f009c11d47b5894a134a1cac39506a11ebe1dc83f48f5b009c1fb47ab8ec21e9c20147a98eb63fd23d0c58d09b11e6601e80568f2b17643c9c3b308010aae0d580e920950a9e15586e9054d1e263dc84c48f0f0b6c1c146878d0e1c4c32f478581aa120404b470587720fe21dfc3bf077a1a8a0aac0d702aa1c123aec75d1f7604c2369c6d30c750cee360833c86670ccc34a833a8ed303a409843758ed242741ba400580d60012077c06501dd1cce02787328f07030c814478180d2421a3bbc06b21a91dbe035913e8aef12842bb476d858644123b3c49910c504a60d2812882db019c0b6424b809e092a03fc06500fd020e032808282df019c0b7417380ce05ca201c05108051006028840080f7019403d445180d611421ffc05107fd101e0288406880b01442024251809e0942126c04f0499093e027824e82630134098412d809a04b2097c04d025d113e035844e80fb019403e408180ca020222ac06b08a91d963fe87d48ebf20243b647018fea1c023adc80521851bd640286f48eaf20143d647538f2a1e4a3a1c7950f011d063ca876e8e731f443d547358fde1f8a395c7ef0fb91ca63f787a88e4f1fbc3eb4683901a1a0a387c80d0fb51c2e3c487ce8e131f943e447078fca1d4a37fc8070dfd1c0e40387988d071fc434140138e16004a380c70700251bfe38180128deb1bfc00946d586aa06b415f83748d0f013c3b2465f81d2013480544db80e2136a319c0db1f19174606f8fa0813301b404c409780da025a2e5c6a70b951176039845c88c301cc230428b80e20a2a142c07105090a1e0388286851301c414445518dae15422a9c6d70aa5155636b85548a9f1b5c2a7409580da0252049c06d0125172635385c88b9f1a9c2e845cd8d4e17322b8c6a70b9d13f635484fc8aaf1a9436a417b80de05ea0bcc06f02f105fe037817e8a6b1b5c2ab44cb80e21f02261c03d1f3912e606d89e2889700fc3e1444985b641521d7c64b0dd50e9e01c9058868f1bf437542f58372052c09e42818c9e0aa213fc2b901920e2417a42738df60d7c7c042658072033c807423f835a013c188908883b71604274855483031f343c3417d875e1b8c1d3415b8f121eda0a3c03d1f8d050e1c8815b070102a638d8077900a1d02031c1471b76018c0a38db480c701dc11f814702fa06dc0b2869b0d1e0cdc03180a919be1b5c03781810046096416c81da815301dc0b2869b0d1e08fc0a3833700c61b6405486dd075205f436b806f036e060400b8ffb0db6050c1398fb3090d05f60a38db500ee02a40a3817d0896059434d868f047e0cdc03186d90dba0ea403786d70db6099466f827f0ef205fc05c80ad04b2015c10b82a9012e05640cf427f88961a5c347802304b2097405782d900b61114395417d80ee112c36d827f015a05f213fc077089601bc36e86d70db63ed40c080f1033e033c0bec05b08820d1a0b8c065018a0a54017807a828f01dc03786d7028e06dc0c080171f4d051e03b814702c6112c36e805720a602b4265414781e2055c0a38778825303940a08128815302a403b823f00de1b5c34d868f02e206dc0c08023123a0cdc1cf908282e302a41658cdf00ee08fc36e869b0d1e1b6436d817107560cdc0be837f04f70abc069830082e302a403b8171123a00640118779015a3faa0b8c0a90596036403b844b00ae05ae19f8300825701bc0e190b0815301dc03786d7015206dc0c080230f821b5c03b806f015206dc0c0801701ba08fc34d868f067a44e414086d700de06dc0c080e3002e008c7da80dd1ff60594031823f0d0e1a5c34786db0256016c02b813f03e2050c13d81711f263e54221842d0b9212243008449047605ac48f8d671bde3344819829314dd05c60b886db090e05ac6ca8def1a2237a46688069036204a424a80c7202509ee36b806f0302038c0b28063047e1b6c167865f017e121c24684b51a2a09cc6ca8d111bd233440348fae84e709ec5bb414384e6342a095c0dd1f49)) (q (ReplayFast.packedGroup 6 0x190a31cc6550b4e190a1cdc3630c9e0244156439387b60fa4014407982460e4c37c86a506be34241cd8079072618e435c83928c7320cc29286388727208c05a812306be01e405b806d00e21fac31b864d0cd20ab415782df04560e4a41acf2b1e6a190479e4393816a007c12c839311ae224c42a88d9048e195479e439387261b1c3ff876310ca21e47b6883e8fd7208c03c87eb10a202dc05a88530cd219547b247eb904601e405b80b500e601c43f58f471ebe19a446a86411ec91fae41180b500f202dc33480b5003e096441a88411ec91d963b287ea908319544484835848e3cea411c0790c16208c41a88331082215e46b861510a920d64118835108318a43088850906b208c41a86b910a920d6315861511ae14944584823904601e405b80b5016620d435b83851082224c46e837110b62362420c0b7016a18a4420885706e2214c42dc66b0cae3d52425c5a9106f103c30248358c16048c41a861b0c52189c42788470c9a16a42e483e707c6212c2b38848906b01e430588330246215430f862b11a622cc32685a90b920f9c1f188c30ace22f2419c6f90aad20be036806f03e2065a091c123104720cc451881f1046157c2b4882e906715842ac882f913a33d444f482d9e8e397c1488f4c905318c42e44821852a391a238c22f0b790c5625e86768293007c12c412380f2048c0a4831508e2208467e8cf5111605a4038806f1dd609e444844718246052418a84711052157c0a4847119ea145c463482999ea20b403c807300e201bc41982791dd615147a2481983f60ec2238c12302920c5423880b5016620642b48385118a0dc446280b7016a01c43358b6a903323040918149062a15a423848179eee1bc2238c833016e02d40598071070a20dc335837116d50c5640f88748293052467a855910dd05262b0855919aa22fa091c12310b605242b488188293207c2b08860824733d442f855f0ab2206440f886080f334240a48d0310fe01e44338123062a20642b4847110b50c561b0831488e333d42af885e862b207c41a88610ac2216a091c35f111a0e84091888f062a20842b4855f111233d44454315803e0c52091c88d016a007c12c839f07220b7c46d8123062b33b44508876824733843278471062a048c67a856b0abe22d2238c6af105e205c41488330c36341c2d287f90ffe1f4c38a85b908e219f2670c35f00da0054038801f04760aba46dc88d07420d7c447c6a707371934375431599c20c541aa839a911b0d7c0368071055a0a9c32688cc90ef0d7c436c06d00de067203cc07910cd20d6036806f033a04541a6481f86c201b40378d048e630dc426f439b80da01bc41a831487271abc356888e80f305246818d090e6233bc03c81fb069901e61cd83a3072602d400f8259103e21b446d807890db15944464079851a005400f823500da01c468088770d4e1bac325886d00f238fc71083111c91236e13c887a8e63340c677881f11b602ac3984877907e08bc43b4d0b8b4a16ea46dcce104f202d4059838511b60c52670c07119c2342c0c381891cf9342e670806d00e238240c28e309a1302d40598073070a018a683c6290d8d34160fc819a9a0702ac00a834500ad340678e8eb906223c5a67fc06d003a00540378121033933d6039806f19e933f62b4888899eb138c2aa4cef86c201b4037819b03e20d32676c36100da01c403782a7073e066a41ac835062239bc758818b1c3d333630f885491970c0415345e18bc21a8a41ac06d00de3b8473a818b1c510526059801d027a052466a88cb199a157c41a4ce390c60aba3bfc7350efd20d62948834919714a44654ce180da01c40378e2b1dc6062c73b48db91220dc446d4cdb855a331e05a80ab060133162d486a2919b005400f823a9057169430d85ba862b01b40378cc5198d052643380b3003a04f418a8153029a052428e8ccd19b620aa18accd510ce049c4458307119a1abc18a4cc5998a3a040c48e349057156c4154cc7998e3b9a66dc16900da01bc7728e2d031639e218ac3150d921c5e38b88028247007400a812299af13642434cd580e601bc2748554919b0dc44664ccd803a02cc666813c99a70d840f8819a99a307c41d54ccf80da01bc0cd4ccd80da01bc0a4814d032d332e05a80ab05fd331e73d818b1c5d33160c281871c1d330e168821f04b532f60228096945f28bc50f83cd142d089e11282270d4532ee03482b520e132e610b825a88ab125c1db84072262115237ac04f041a1bd264ac49b076e176c2034c938bb61012607c6b10de1303606e81bb017d2fb606e81bd017d2fae1cb837a97c7035c3cc4be19cbe00b474f480b90161fda5efc61b0b7a2efe7c186c6977711ac2338e10976b19e45d6c7150ffd2ea6023812097430b5c12c4b9f81ca03a47004b9d81fa1c6242ec04d10b92e3e2e2823a9717012c0144b7f81ae057c02c4b7b8b5e1afc35140998ae2192c326809896ef127c2ea840096e702f4058825b0032016a537c4ab14dd2dc60d29013025d2db633f86ee8607145c28f83f4854b0a94069809685fb0c0c05782fc96d709e432b8f4896cf0dc47ec4b638122067a5b0cacb1402187c5a84acb8c52186c4fd4a8b859a0e12543c5a30b7529f637c86ea824b03c40bc411f824a005c08f4a778cae1bc2537c3c108290fee2dc87650fc10fce1f9801b07f5) (ReplayFast.packedGroup 6 0x15746204ee79f6e08d2772c6570c8619fc3784e2f9c5e15842ac8c6a9c5f38bc63a49c3938615942b189a29dc70eec2304c8d991a158c2ac8c50991b32342ae8c58938731642b589c29dc30d341d54eb98d7e16c43514eb196423a062ae8b3a9cf71a743498e7a992332444aa855f167532462ac856512a5314e64885590ac6314a648cc5d0aba324273ece7d17f215746054e7d8ab2158c5fb4e7b84aa18223f0c6170fc237d273ccb4b0aca25724d2ce79134a158c4e24e798ad6159462d4e779cee2fe42b589849cef158c2b2897e9ceb15ac4984e6f9cde31742b589c69cdf158c2b289a69c933924590856b12a939262b18565129d391e591856b12ad390e271804b008e13f2634cc690aba311271fcc6f0aba312a71acaa50ab22a9a718cbbf107d38be2ad856119191bbe2ad856718a51ac633086b10ddd38b61178f849c57156c2b38561189938862ad85611921387e08289089bfb1a1434485fe923b006448e470f8e1e1fda4b9c5cf0b960fbc4b94cc58d8233126fcc621108137de0eb81d311fd37d62d386610c8526ae6fa8df71332158c4d54df78aca15ac6204df58ace15842b4899c812b010c04a4df197ea15ac4c04def878616ca6f6c3c1095611726f5c5a91bd31af43514de7894613626f2c4630946122a6f0c02508c5377e1f689669bbb1aac4854dd786be29f26eac0f1023524661b489189a0334042e74dd38046009414580bd08c536fe05c80bb1b7d3746012801b0241373e2ac8c009b9b13043158676899b133405f4dcb8d660db43784dc98d7a1822682c5a70d5a34126e0c3c3077617226dfc28b004e118a6bdc6ad1af618e26ddc6270d8936d61f187ea9b63197430884de9b5b06fc07b817a9b07037c26c47e18d56360c3f04dab8ee632063f4867696c71ac45b143458cba32020f6c1ed068a0eaa6d4c4ed0d45369e276813913b1369633084de9b4713b40804d9f803608ea6cec2f9056129f63528a7c99071954641480b90161b226ccc6570c362b1a6cbc65709bd3656025848a90271cd440986f0923324647ba4cfb87de33ce119857099d733cc67586ed19f5303e32e8c0e9b270fbc2454b71809a2dc26c8c6ab1f09363e1648300922f245c3234d8d83ba2382215c42b0c1218da649c6ab0d5e2b825b3c6b316cd01ee064807a91831b9446043d3876a0f4a3b3c1b30ecd01fe017807e911b06bc446485f8d52217a606c49f19251f0e06387c291070b346064781805a220a3bbc2bf0f01126e24d87768edf125c3b74577836a15da6c5c15f1fc534ce0e18d32815300b4054489f838a227a141c0d905051e1e0e48786825301340944d8981b242d26c3c6d702fe00946ed80bb08c607040314d8585be0eb26c1c7fb0d8d2a1e0fc859e8c1f183c1178a869b03008c00b823a9aff085c12e4d7b922e1b226bac69f0c092eb633e8bad0d9535ce01e8df488070ecc201427f851e09fa6b8c4af0485160625a81c90b01222610988889ad7156c6b54d6d9ebe3d943208f469ad715a42b3899a9abb18746ae4d678c3a184c3138ca89acb1afc2d485fe943718443148a1a9abf03641804c379aba30dc3148a189abb18ac3138a469ab30f441e78a149873183430e861b187130d661b86111869355e3b286789aab054422088b09aa70834161824a90b3033c42c4d4f89c615426a5c1c3024935162d88028958f1aac56386ee9a8717a445044db843e136a49cc923127208bc4ab46678d7a17fa332c665017a199a69fc2cb04b534f61d9849110121c7c80283fe9a7700fc21e805883ff080442981fe917b176c45e407b831601ea69bcfd70ddd2276106889c9a6b14741fa4d338a9605ea698c68b0d0a145265dd0810ed632ea697c18b0e9f030c3a74d2d9f7a101a695c52309b134a6032806b1c85349e23283f49a4b0694691c0e5209534860d9904a80f70a5403d40a98316030c03e4035806a02a268fc5c90e731a7427e44218d8a1ce42104d1d8a7a346e27084fc9a332eb433b4d158d7a145203fc29500fd344e3ff86ca8fb715cc385873e87430e843ed4d1184f23dba687c2130e65343615e902a9a13202c050439987321f7a44ec2631139341636286830fed340e3d190051f764064003904a900316a42e547398e722002680c63d0c7616a42b847838a961c62303c0670f05168e2d185b88c07181c348860290c3218436549e389c2278a67ec6ab0ddd33be18882c316e133b6327809109151bce1b586f299c70edc2274a6d835629b2670c51d06a120ce35d834110652dae177838e8ebb1d741284b638cba1bba46ec36d1f9e236e1c58753102923661b18b6291ab1ccc462c011080d230e2d4860491831b9c67148bf8032096244ec2b70e6502a606381af031215243e180a9113922f6162824c916300e406780588f8300fc3e043d3891e119c22783d30f361ec2451cfb9082922862598414913f0b5c891489d81ce06240b748919fba0962446c54902e51da60d58768911713ac1e186a291130af4128457d88ae15f243fc1dd10f32464365487786c6066c0cf80f10e3121be25783c308b9219e0b2835890cb24044ab8105166121863fc87d30b71217e270885b8d821a8a429c6fb1f81214601d805c90830f3c41fc5a50b7120a6274854f14de1452411c3cd0c4216e23f5c5a91051165e370859709150fee32b85a507f6))) (q (q (ReplayFast.packedGroup 6 0xbc43b9872b0e2a247c31c86450bba177c775849900a20edc123872f042a056c682854708d2113a10ac353042a0dd48404ff9819a124c7fc47358b4a1c9c39a90c90b7536ae6d58642a1bf012c83f50dd8bb6175c7ad50db836e05e2009c3b5006e004a86bc1b31a45409e06d81c9204d435624b83b707fd43460d98130a19f02a4443812889a7110406d858d09a543361f3864d0fd5219e183886686270c1c18950cb82ca417a864d00b045609c415450c78c9a1ce42b84fa58c523e92862c2d52187089c14541ed8df207b203dc02d00f534960a08d249077024441d4a878df62a1a67dc64f19f5273e32589ce80ff031403f478181861e02850c64d214133be0278cee9fe301347f84d03809a340a860c06714d942fe17c82f7017d42f67e49046a17700ec02c50b980920fd285bc2b1055e0bdc1454d9d810a367285ac36b11b542ce0368073091142c603780730aa942be82d9062a15b1a4c34a8100a153033c04b50578b560f842e44bf7a0ae2fdc2b38bfea14f173c2e585ab07e93fde7fb8062a14b1a7c34883368bf317e435150a386c207e40cf4c27984e15842b38c1e999f1afc30244e789c6139c38c486d90da045466750a18b5a08c42e5509f836e1c625d4c19f033603c45d4509d82ee04340ce509986161c6260dccd51f7200a25d7cbaf18353fae3608feaa12f158c4f949e584f2279214bc279052d42562bc8920a0af156c2ae8bf49e7f159c4f94da987c2139427e4bcd9b522f742ae8bcc9b5315642b18bca87031af46d441bb83760e041034f1b8dc6067a410cf3f10423c6a62ed05718b9424638c819aa0ff01cc83f50878dae421a845c36b06b12a365448561151942262b18bf48c932bd45ac8b5d14ca169c13c864886770cd419d8350a10f416c42d503582ee40d283ac2c9050d216e274885a8aa71bac83a819a83b7076c2a947c380621f0a841c1c10e31229e01188a6a06f066c0cf806f20de03c481b804900c641fe1dd8028a0f30b4c1455065a0ca298a837c02700461b5c38c87ed017641ae88f806297e30b5c12d4baf97e20da45d7506986d60e327dcc4f102ee3ee4833cfb10aa93ee62a7855108ba05dc7dc4fc782ea15425bec6bf20b61a8a5b7cb6f16f9358e0ee8d629c433f1c7104381815e02b41c0506595e609e45ad50638d8236a282dc30920b51e160228784a0c30c6c351505b861600a2269c4a709a53dee16c825a9a6f1aac7bd4bbd8d5634da5becbbd06e22df282cc1770aa9415e2b085631895414e36084ed06161a8a7edc6c11fb54136048848693bf277c29e504985de27e2823c04902412dd65d9837116e92dbe1b6836b16dd410e0ba8554827704ec4ec504181e603d4351503f816202ec10343c589d60f1246ec2ef11b940ee1b58c0ea06b13c42a849b982ee13c44dc4fa18d8e02847d050338a3e18ea71fc52706991bbe3778e3ea0631af4300482395ee1694411502b965615745a1502584e24092814c657159d40962238648a04316943214d859b2e36d41b38d84a03f156c2b38c5087070b341c1501d8ab62d0a80dc6bf0c0132063e98c80a02f195c8094625879a189423844cf899e132405f4f718b4e1912716c6bd0d4635162d78d4487bb0f7427e46238b4a188a405c6ab101528ae2b08a2a99370bac7b8858b071d188e3118e2c98fb326c2b08c7c82c305842624f838d3e199a3abc7570e35344e3938d1295672acc3654cbb856a32ea644c6c515673e0c68548178ab632223f3c8170fcd2a9e559855b154d404e30f82ef1aaf355c6854e219c4231e2808c08d033d328632b8ca096db158459c455796da19121a1c3430aad38d62b08e349027204c805c5a50c891d063a08d0a8fb3195c32a8b588e831d043ec4c678ac215646335003845e239a7f9cff307151ad606b819e899b169c35a8655048e177a263c4c709993ff61e78b0a9ff7035c02f4ff58332066c02081209ef73dec3644ff38e2a1e427f7c62905de2eb255ac44715693fb617486789fd713ac3514fe9897e3f8e3148fd985d22eb26dac6571e2d1f866da87e09faf111c1e384829f473e8c2b0855916593f467d3804503393f3632b8dca9f8f15642b08c6e9f8b0bac33c4fc187d2173262ecc790ace3172650c65519413ed637083b09f6715842b18b1c98b72cbc2b38b209893316c2b085631891316e63b856718b53ec6256845c906f1af441b4faf8cce0b6412c4fad8b5217327d1cfa3165d3e9e0cc819d01a2025a19dc137067538ae32b86769b27006401383f4988338ac62085630ab230fa662c6a71989309e60e8563184d323e325808d1b251bc635986f087df192c00d808d07de3792636cc8f18d93e961748f169f47156c59d4c8f8ac2156c6474fa18d5a2d62636cc6d18ed302e2b0855b1815335e0368073015602dc66b4c6d8ab231b25d5c6ab0d5e1ab45d54f9d897e13045854f87822a3f3465e819c9d633e1c7584f9b8b4e19543224f95897e19da7c9c1bb03313e3e313862913e13e363138b109f0f158c2ac8b1e999f02ac0598207199d37966f284889f030b241424f6d878a00a27aac3bb08b93d2632b8cfc9e8b189c36548db91b61bc278ec5ad0b52228a2a0c6570ff21fdc3b98f770c8e150467e4f17976a0282775c65d0c2219da6dac61701421fdc7bb85410d6134663258db498cb34640504c4198ca) (ReplayFast.packedGroup 6 0x103c70980510e21456615982cb059a381c7078213062209443898768834f06940d38dff065a383a8abc5eb22ab386c7c5c0b1015a02bc05580db229a3e2c70b515385ae32dc65a802301fa454c35190630d7a09828a9c02305ae17cc7548260885310a470b5151886617bc5b98414a29f005403980ab0042385470d805b0886385c219848f1c25453606c80bea297060c0bc5147834e0ae43ad50d380d20afc80c4b8b877e2e2a5bbce0d064637fa3bdc40116ee174c2ec8e1d1c0e1dec7bd46038cea386a247cf6f01960144247806b2192382c81786032032069c0d481a31c1e3864700806f0ce6387441c87c8a1931114454c8a91c1940be15982b5056e0aec7048e07219238727b7c4191c2200fc20b88d19ad2017217ac6731c15087e10f8217054e385c2488051051a386c7b78e03019640bc1af82af0dc2067c17a83911c190bd610f8e0900d2082c0118e0f07560bd415f8179211a2344700502f843e085c0c682a6844332d465b8223044214226b0c49d1ac23862813c6731c2d3f2e00b8b7e9f333dbc7c5c6751c153dbe7068f6f059e035c7cc4f6f8cde387217ac1a7036206b47018dff1c020c8c17a4f518646383245fc8bf00b5247648e805a85bb054416e4ea9863a38321dac3b7076a384c70884271ef9343e0348d0e9c3f12e43388e1a9bd3099c1318e1b1c0a19cc25c8e169ad3058c7064d61892e124470a8e1700e6409a3c1c1a1034a068c6ff8e0101ee1e0a66bc05f198f053c7064bb78bb60ecc24f84068bc3179c2f04425884a350a042c363010a067a284c5090a021a8a5d7cb6f175d2de65bc8371176d32fe6b48d6108e632fa5b4c52706a124a682d89d691d723ac754846d1c2d23ae23984671c2923a61d98b7691bf1c7c80a8d248e5b1a9c39648d780361052469c0e51fe123468178776918f1a941a48dc29177217468188b5801e0ffa456ce1f12bd075e45681d691670dac1b68b68915b22b40ee81d5125122b650781d31261075e47588e903ae237a35dc1630ff9197e07e81788687036c85d416d97362f6c1b48c0881d31aec1a1407781d21c7c38d8721202a01dc383865f21a605b2454c0d91147058c02f485581b23df2427c5690ad63112426c4e11bd1048e325812290933dd47e58f6e908f01b403790e082470fac85940219092008430d86290c4e213c423864b0245212666a8021109218a4426484980421574314884883b7076c45d85591169076e2ae8563118d0086010885480f31b5c05b80b300e601bc0ed402180f2008400e8015003e22a429288a2915314a400a88a901560162454c40f00f1215e3278f8a90ab215c03c840f116618ac42a48938d4e19344294603a00a435203cc07911a2215a0a4c64b19ae048e1f190b280f301e4469860b228e359203cc60b0c0601e46638123016a02cc1c2412391a6234409181491159048e0368071024619341af82ac8293224c4548369070e02cc05b80ab016a0524305860311ae0d247a84603815602cc05b80b5029219ac3014d758d2a35d28a4ce050b6e3842469c8d311a302ac00a805b0a76015a464c8d10ab22322666c4fb07f1234e66688d2a28f02dc05a866a92e7192c4b951458cae3e928a1c64b0b911ce61f58739139d4506157912d056144fe2b48bd6a27b00942778fdb8aaa3f6c2a7513b980215944c04bbf8c422efa4d9c9b30ac227121fdc48b090e0f1c22383faa27307c408a88d8a26f193c17b90bf099e115c2434cf38c9a0fc467951358b5a08c44e745a78c3a169a899c3d1107d230600f8071002a01b44608122a2534454300412d81ca04b2893c6a70d4a18f46e1512593f22d141178a5c8f6f012c3db83f8a2470eb41a4511d831624e206ac47701aa128c26a511b856e093288cc79d0f2d3e5e2488f9721a9445e0d88d228e0b00fc38251138d4e1aa4382510d8d7e0cf21aec27906b944268188dc9081e18f23a0c741052d1cd616f8734a20f182427f8891064e1a8a448c2d7112144168208028a20315546a5854ea15f1a8c3048fdd215d1eb600c87aca15f0b5c1938258a0ef090483b4b558c9a172a100c0d704011c5e25e867c8da30ba425e8bac862742bc014424786e21abc30c82470e2e0282123c24706250e56368839493bb0bbc4ee4aef94be2bbc13c8b54a1ff16240f150fd8d5243ee36b86eaa15300e48544aa188da0a4c55050f9a0d60eec0314bbf977e37e2879c371060e0d5a878c6af1a0d43be25a9038a1db15ac03f50e98c96173a714c18b030a38a27a8cf510bb23cba654c217065a2e82525c2d50515291e00d805a948b29146548a470c1a292a872c22f16a12916314861b0c222912871cadb045e293a654c61f0c2a32a20a4c149017d0c9612f825b064a3f724a1c55d128543861b0819aa193087c2f5825aa10302b405d84d49fcb111c2a74359860e0d627edc1c302f108f6025802907c208f2682c1411c191ff606d87fc923f00f411d82350c9a17223e2c21f05a209623b2cfe5007a02bc02b418d81b20632399c03b024118e63d284010023002c00887328b5f16bc82d8fda847b012c11e45af8b5e104430243c38d3a15442aa83c31f61177e2b9816f201a1f122eec65d0c221cc22d3c4bd079a19dc3b285b888d30de40be4375867e07c40be42f18cae1aac2d380a109be2b1c78b8fa50ff21ffc0da82ef05c6)) (q (ReplayFast.packedGroup 6 0x143c3a380e300460a2c70483550a8a05ca29cc0f71c02009407d850f0e8e038c0118e190a7215de70a888d06aa10da29cc55108c5143e09a840501ee38040d682bd1c0e013c03380fb01f209cc0128a750a1e386429c84910a26384a29cc13501ee38040d6806704e60af4703804f080a29d400e8007091a0cc619880be8a1f32dc65a8493093a384c2f884291141101600e80070182029c05f84a91c2d04d607b8e01057a381c00e80071c3a04d406080a7017e385c25284a70946384c70c8e150a92101221bc28b1c11101664a87090aed04d670e80f71c0206b415e8e07009e019c13984052032401409a850b1c262edc6068e11082e41f2202c0f901ee128424f8e190a1e384a15ecf5105790e162fa85fd0d450cc606d8e16857b008c12c4273857a0acc0118259057a09cc70e82c711d509ce15e82b301c6008c20284a9096612d42578e171c26386470a838504c20c3c7b782731bfe43447de90d484e7008c15e82b3070a098465b8cb501f60cc41968e0f218a09ca1c2c4050ba612bc70a84b51c3212cc70982bd0566038c01180070516382415f8e0f070a227c18787671bfd101615e82b3003a008c00380bf22ae096a1ccc5f30bf10af670382bd1c120acc162c02305150ade1848e7b1d7109ce15f8e0884a319bc2228e1a849f12cc00382cf229a00540108d891c3509262e985d91c361114369414385b6050a122c2cf20a908fe68183fe83db09f444440079ad2001c70984310165029e0658220800f029c6ff800702a202ca093c4190f95001e0038e170922029c6ff81bf1c02019c0d081271c0e013c0dc8e030196071470782c3203240140e3c417088a10ec70d87951c2102ce056805e814f001c70b8d8b1c06032c24881271c0e013c0d080ad014e383c0e08e0100ce02cc0f690c1203240142028417038d07b60938e0701760b1415e8e1d21ce3822059c0a71c1e07047008067000e385c6c58e030922032c0938e07015a174c2ec85db1c36387424784451c2a071c5368249048a1a1a053c0071c2e362c70184910196049c70380ad058600342ec8e1b088a228c7064007800e382c22088a8800f001c70d8d8b1c06049c70381a104ce0adc06480b3082e10b421b8e131c2217641d986390f56029a059c1271c0e001c70d8267015a016c00d8017032a001c70d8ac32292017c05d80b309b242044b98a190a723572003cd8b1c06049c7038cb7196a07b470582b70192001a0f6c443017602b405c82ff0fbe13641399080800f110c0568007038f04fc02f40078886049c70381c71c32093c3818067000e38040df81c11bfe383c338831103d9071e11f81c71bfd08fe0e18e010392383c0938e07062208fc0f6c71303d9093e24e824f1c2507b670781271c0e12e4702820d088602b405c8d5304a2098c2e98e0d00be382c1cc87df03da18ea381c443024e381c02781a114ea3eec5bb87031bfd2dde0568cd68e1b053c02f47039b16380c0938e070ce22e7c0e08cef1c1d19c60d0904a853b1aec706424f8942126470e8e150782350a053c0a7024e381c2ec849d049e38640e381c91bfe0c44707425f819208866c58e02824f049c7a8825e824f02b4093915f0ce1049e12f8e1b024e384c3868b770e05049e70d825f024e3874110829c8e0719c470d825f061e362c70181271c3a37fc386812f1c16032438188eb9d52383a386c1271c3a02b400c805b08824572338c25f024e38746ff80ad017219c47098d2d0ba6096c00c870c8ce302e411085ef04b5049e09380b90ce2096c12c88eb0bd62dde70d8dff1b1604bc7018e0b1a0a1aec7cc4671815a00646b48056853b04bc338425f8172096405680190539049e05680b9024e37fc12f82590032199e663805684bf2ddc093c127015a02e412c8019201e02e412c80270032097c056805b0cce45442fd842d1c36457470e4667a156384c05c8259003202b402d87c51c1201a4111825f0342387424f82c10cce105c6c58e030886385c06588ba824f3e442e980ad024e17ac2f78e1d1c2634b48afc13f15b934b624f80ad104a38441878d8b1c0602e48af8e170886017c6968e0f0e0603247068e0b067e1f7a8afc49f0766032c20c87030802383c3d181c103923eec5cf90d11c31049e12a81271c3604bc70582691c0a00f411d85a9123e2b0c7cc4f91815a02e465c825b04be381400c805700b6111470d82691c1a382c19f818c91db0bfc70548eb8172096c2f580ad1ad2386c02b87c1007a3eb48a488ec8e131c243d1477b8a16384a381c1a1058e127c6818b7100d2069e0058e09080e174c661416b861e0962097cdff1b16380c0d380d905960c3c12d85d302d6015c02d813f082e10ec22084311c22385c70983b3092210043d18fbb025d05ae6c58e03034e03641658e1b003600ac01e803f2292383435d816b1c22386c70b841f1b16380c06c805f0862384c24883b30ef61e7c3d187030e120f5423288eb1f62118470c853f22bd2e3e10b8b8e8d0f12bc03982db017e070470086871ae23822696c2d701b6362c70181a51586016c70880190766096c2e98d2d025d291e2168a471f2145763378e168ce319c470544038ec21e9c2014f998cea385a6c5cd8b1c36057c3fe8f991c2d1d761aa8172801b06c40268311001240647ef8d7d001a0942004c00700121d72388c5d3082e) (ReplayFast.packedGroup 6 0x38c04d80a704be385c7058539059e0b240988e1d1c121cdc897812e803b007407d82d11c1201a413982cb1c16097c0278dff05ae383c0d880e3002e217409f871100b904be0308e010a6a384c29f854b0ede385207dc01d0596382c12f804f1bfe0b5c70781b105a2382403482bc803b002470c80611c0203fc07e804f1bfe09cc0718023196e32d4008801d1c3a0e640a18261061e3f7c0d891531c1d007607d80611c0203fc0278025002e00740118cb7196a096412d8b7d0bca04bc17a416b8b06131207dc0091c3200740038e17094e036c05f4011803a001c06080a7017e129c70b400980460024703801105ae05ac0048e0700220b5c0278dff036609cc07180fb1fbe01a466f8e0881f7008c0b940118012381c011801101f6097c70582cb02e706042e9825a81f7383c07d85351c26038c0278dff0022434439f87a7202a002470381b300c2380407e804d04e6008c7ef90d30016382420382d10ba6275c13040fb8a6a384c071804f1bfe0044868873f0f4e40540048e070366013413980fb1fbe434c0d340fb80c2380407f8cb7196a097c70582cb064a174c0c040118012381c187804f0a6a15b40308e0101fe008c68a825c8013013c6ff80090622071c70740098022382c29a8e1301f638742ed8173009e37fc0d9827301c606040048fde838f004470585351c2603ec70e85db02e6001c187827c82e7013c6ff80e305920b347048e0f0622126c86840fb8022382c0278dff036609cc0718007059e10140a18fdf01f60c3c1888e0317d6383a0a1c02300d210da07dc0111c160b3c202804f1bfe06cc13980e310ba3f7c68283110286383a008c04f1bfe06cc29a8e13009a09cc071801704be004470e80fb026b2174397813f0f4e071c02e40fb804603ea008c25f009e37fc0d985351c2609cc2ed8de9002103ee0348a4b1c1100463d28011080d018609a8e0f00c2382c07d85351c26358409a8e0f00c2382c07d800721ee019c0278dff03560184705825f076904d603081351c1501860308e1d003a001c1678405229a018470e804f1bfe06ac03385351c260134139848d095e12a43978e151c2e1e9c1db8f6f07fd04d607d825f02e6381c0278dff0eda14d4709801d000e0cc207dc25f00c238740b98e07009e37fc0d585351c2609cc0718025017a0b6c16a8e0f1c120c441aa81350be215da030c1731c0e013c6ff81ab00ce14d4709849f00c203ec705406180c214d470981731c0e176c0278dff0592456470440618a6a384c0b98e070bb6013c6ff80070496018412f81811c160c44707827d86f63832030c5351c26127c0b98e070bb6013c6ff81ab00ce013413990710e5e09f43d3850f1c1637a4030450f809e37fc0b98e070a1e38341888e0f0496001c1bd450f8a6a1784709424b8a6a384c24f81731c0e176c0278dff0356019c13980e3061e3f7c0c0c5351c26013c6ff80e3003a001c06080a7017e385c25384a31c321d9c70a4173804605cc0c0825f1a7e382a0c0c16502e60604011824b0aed060629a8e13009e008c24f8e1d05b206041304173804605cc16b8ea904b10b161c3878682e7143c2e98e0f058a386c2f581730a6a384c70e85e1893e15de0278dff00ce06ac1dac0e304e63f7a0b9c5351c26387424f804f1bfe06ac033804d04e6038c0128023061e0ed4705825f04b21f14846872f017a382480687a706aa05cc29f84631c2a0edc20342c582ca14d4709804f003a001c305857705b20b14198c48d09220cc2162c04f0a6a0594305857705b210146ff81ab00ce01341398a751f760b143b44577a15a3e0c2ff869d02010dee1c8837a8a6b14d4207801711a114e60278dff003a001c3e680e11c1e44541888e068a6b009439d804f1bfe09cc07180170162123425884ab094a386470a8e17036601ac053885d027e1f8a24dc71311110ed616582c5804605aa15ec27301c6008c7ef824b861e09720c0c30b1b4504d63a481810ed61d146be821306221ddc12582e70da9013e02780af002e199a07dc25f0bb6227470286731c3e385a030c8c51179013e3bd80fb1c3a018400e8007009e02fc06082bd1c0e03dc700806704e6176c24f8d8b1c06068c3d288d481f7013c3354061826a383c15e8e0700c20ed470e406181f203ec027801d196e32d415e8e070a72386c2f08668809f04d470782bd1c0e013c07b8e0100ce09cc00e80b1091a143c03082c51c260ed470e8449096a12bc2fc8e16876b37a429a42c5857a381c28782c51c121234058804f01ee38040338273096212ac2598e191c2a38740d785490e5e056c1da849a8a6b38343e88e0a80c30b1470480f71c0203ec0308e13096212ac2598e190a6a385451d8e1c80c315dc70b82bd1c0e143c1628e09091a013c07b8e0100ce09cc0308e1d096a12bc2fcce191c2a06bc7b78ffe80c3084c24680f71c0209cc00b88bd0bb61d8468787a7035e018470c83b7095a38522bbc50f058a382424680b1026a383c15e8e0701ee3804139801d094a11242538e131c3a38642ed81af1a1d143e05383c9853a385a030c48d0162100420b8060826b03dc70080e3004604d42878747079212d425785771c3117c60b984970a7e118c70a4539800e099c8a68e0a8793143c3a380f71c0206b40718025004614e42f88e1505160f24704853f0eb917c607b8e01035a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c2118b270c9e040c354850d03f214d2211c567166a14ac58b83cd084514364ad852116b6148c4828b5d02d2133405087ff0e2a19dc3298503160a21ec3548b35023e159c0828b2719e2339c675850d0699143e2668b5d02d214845ad80a10ffe1c5433e8503160a1a9c29c864d13fe040c593850f0ad6256a287c503160a148c3fe8a8682070d7c16f86eb020607e404890090a1d14e62908b5b099a29847f189fe82d314840b445038a422d6c26685028a6b0244289cba9056105a60b48b5a8a1f0b7c17483ad06be2982286c37906ee133a281cfef13fd133626685171669133625b8b5d0b3e0734290851f16b62c5c3558dbb10061d4c2b4895b03f22c148348af082d318a44ff410392b61b5c6c3810315e205a459f44b58af22cfa24dc62f1065123e32b865d19591236658865519651156325845907be1222229c4a909b105c63ac871d21da05c221bc15d00bd10be2bf8fc6885316c414544258cae320441f44078fce19da1a1c4fb068510160248ccc8807037410344018c2a13321f6c04909f63f240904009866e0ce416b80088797160c71a43c9860e1fca1dacd090b0e21e21ccc36b1faa202c40185870ea641a21bdc6611ee10d567468ef11c7a3af47938f2908d6433a186cfdd06190cc620f83308623046427d8f6c85eb0bd41888a24868701246e883f8852301d41488820866311cc2db8c20864b008c0138d9312e60fe218dcb0b06330f445864311945e0bd41e58a1885eb356451742d992b22ccc082890285ab195c80542d1867e33420ccc19b0082066215ec0470086067214ec2791f3509fe322877f06ad09f6078817a8137359c04d427382b20d0a133c03d00b9097e4b285cc84bb0fb427e42518b5218c47e0424f8632095422990f920c62e2a126cff30cf1092e2b38c4e8493009400d811a848b10bc2f78a6e81c7038c7298e3d051e392a110c6e10dd20ea2100c1b70401087e0e1871884271bec1b08974813f43bc04f41ed8caa184c33b41e38c9a15c20e3c3c7088e20ea0d3c10d11b1060631085bc82e726cc2b4856518ed05be35486ea82b7193c8264153892606d43ad414f88f63b8a09ac361075904c601d87e28007124c063846b0a9205bc3a5874702b61c84227800300f9038e0718f4305263c8a071c29505223c7a053c0cb0fb9026e61c8c3480c302bc12c40099fba096a003c0a70ba604c400380611c15001e09880a70ba6038c709809b1c3a002470d8021000e04d470b84a9158602fc70882d905aa106c1d98e071c12099c3d58d0c826b002430140a78012386c7c580e31c26002470d81351c0e176404d8e1d0042001c0308e0b0cea099c70b84a9158602fc70882d5083638242018d0c80c3038c709809b1c3a002470d80211b16380c003800d059e01841808e17017e38541c380a70922107425a83b71c3210040d485890f46401438387bd03ca131409f8bbb028700fc02b413581c6384c04d8e1d0012386c010800705b23dec09880bf0952385c10f867511d904c6004915481c7002470d809b1c3a093c70580e301b63e62071c09b1c3a093c70584b30012386c0108d8b1c06001c05f82b305b20b5416d8e071c12383c133821301c6174c1268d7d0eea09fc702867508520652071c09b1c3a093c70580091c36038c7cc412f80b62dcc46b40e381b6291a04dc3c9013600260978e1d0012384c2198d4300362342004c12f1c3a4324705902f053a385c0538d8b1c0600246ff81a5009a12442228131027e341483e8d391c22381420c81352032401407180fb0492381a09ac069108a38241318e070bd6330a098cd8b1c0600246ff829d1c2e029c8648e0b205e111424881a5026a04c445d4135a192382c81780091bfe0a7470b84911b16380c0d280a7088a002c11f8131883238446b4907c825f4324705829d204d00260048e170886036c66b40099b16380c00481a91c32144c709848f0f063852004c0091b16380c70a848f0ef500260048e0b1b16380c8a7800700c238740048e0b01b209440a8805e80c312bc167914c801300240038cb7196a01847098e0d0866053c386813d00ba02c4288831b003617b2030c0611c2200fc21e8e0d029e0172030c491205e362c70180a708320ecc2838e190b1238340288d8b1c060024003814f1982383c1ff83890f464014383901903c6019c03040fb892210643c940e38922017c3e0805d015e384400c84190766096c2e98400813719bc70d4061a2963802027c5e90cd100760a9813d0a061434830401187721092006c0e10489002601285351c2601847008009091a127424b8e191c2a152c2314009844200340a180091c32004400e8e070a6a384c0278dff009a09cc0718017034a04d2006c01d1c0e14d4709804f1bfe09cc07d809b025e38742ed800d1c1e0b341698e0b1c1237a43398d0d1c2e1d843d38c95176e385422d8e10813702f400e8e070012386429a8e13009e37fc071809b014e097c70b8e0b0a720b3c16481311c3a382439e85db03d904be00e8e07009e37fc13980e305b60b547078e0903620c448ad40fb803a381c0048e1900c238040278dff04e6038c2a58e1500d603ec0978e1d05b6383c0d89102825f03ec0308e01001238642a58e150a7e007470385351c26013c6ff82730bb6003422a8e0f0c820b4c70440fb817a002470c804f1bfe) (ReplayFast.packedGroup 6 0x32e421d8217086617ac2f9891e886710cc09787da88671d9401e8057015e32e410b843304751f6e01e8057015e32e421d82170bea247a3e8c2171aca08ea3e6c9e705d6284a3d5c28d1ae51e963ef80bd091d027e04f80628f271b1c3fc877308460a3c322478f808608ea3c1c5631ce910ce3188d64825f10cc8a885ef004e04bc057825a8eef02b405d84d88c87119c321476f9eea3de46e5476d9ebe397c7a38f591e4a35b4550476b835206cc75b4761892612847b4406180c2016a3aec03b2209198e45b86628eb3280c3a5c22f14c91d262b5856713211d1e7b290dd1e75123e07084d8891b123c24647138e0644c486a46178122193c6f245ed895e11721adc27106b5177625f867c82ff035c0ca417382fe376c0e0898c81670d8c0598173192115de3188800871b0dac1c645258ac62682123c24712bd0ed61778cd8871b0e343c780a0873322b459c437d8ad223821a5c34b0ad2156c4de434b98de157c4da4245869623820ecc61b186d05ce29180b306c6145c0e781d902e6148428b80b3048a23f42ad88fa848b074c122837d0ab62ba21bec1d30abe15dc5a04245966e15dc57341d98a2e02cc0ec85690abe31ba0ecc51701660d8c0e7c9530ab625420b9c51701660d7c1b181cf1306156c4c040b386c60d7c0b980b31296145c0e7c56915f502ce05981730a460d8c2c1853f048a23844af8949103a206c7ea836b0e9215dc4018d370942073c0ec87530cc60aec66c42458a2e09141a5c56911f5091628b8245048f15a459c424583a615dc3b640b386c614940b985170a46147c84a883d0af20d7c2748245048e1b044ec882906a202ca180c90712ba041459b40b3907a1d1c059865e848f047c1be834b16de241c41e87591f96436a0b9c3630a4a05cc35e86c1048e39e418085dd0bda15941cc896112f20db41da86170a3225c22f6c5dd06020d7c1b1852502e61b0473c85ed0ec215944b145dd86020d8c29281730d8239e435e85dc848f14941af8363048e15943ae45dd968e2bac2ee8ad8848f0d8c123913f12ed091e0b986c10a4a0d8c35e87770e2615a44e289c112d2091c498471382e61b0429283630d7a1ddc63b8c73172a091c51646f38ac230220b9c17306030d8c3b8417382e60c022f6c56512dd05ce2f6817306be0d8c2b2894a8bdb05cc1af8afe82e713a40b985510ada0d7c1b185ed0de620443bf87fb165e14647c680a08bdb0d8c1cc8565129105ce1b181730ada352c18085ed0a4a0d7c1b187130aca0d7c3798ddd10211c4e4aa86ab09d2158c389897f0ed6147428c84fd13c61d2c1e389870c4238c44c547138ac225244a887130a3a23822f6c3010dce1b74274836302e615fc32f86a30b42352c737876f138e15844da851909fa278c4cb83c713961884430430186c6149473c424593a615a4643417389d20d8c41e851508621e4c274854f06c620f428a83c1095605941af86e70dba0c0430585ed048a0c140b986cb0ff21df43b8878315d6422c57f41738a4a0d8c1af8ce102e50c061b1883d10521e4c27485150a4a0d7c180874702c60d42301ca370ac2290a180c4e906c620f428a854f1bda1e4c37386dd1052180c1e090b10cbe03f482d8729017202b4047830109d214542a784ab09b11d764ae878312bd0c061af86e906011d1e37386dd0eb90c06245830121be0a9a122c3c1095620f412285ed0e8e0cca3caced31d7616dc76645f98b1217e23c9c3630a4a39e43c98b4d15b21d84575479386c61de41b1835f0f0715944a483991295149629083630a4a146c4d5477f8ad215844aa477b92a2159459747698d3e0022292c5290a4a1da23bcc56512bd1dde3bb89b50aca31e23bbc5690ac2271a3bac9230ad227d23b8c95f0edf15945a6476d8ad22b9a3b5d13b0ad215844c2474b932e25f44ca874b0aee25c23b4c6e90ecf22c483e87fd09151d86359837110161b242b687f912421df4865475d870a0ce23acce991dfa050476542c385860afc795474b91c625f40ee89928e930dac40547478382197a379caeb15fe1bcc5a64745a10205e239ed0950af2436c2cf473b98fe15a44e5472f8d2a1a3434d86a121851ca634f86950d361a841138cdf149618020bfc0fd02fd1c4e0ee85768e231aa4426470d88b244f22c9c1bd0b25198601186608e130d846ce4703892e338a37bc0e108a5049e24881268dab036448e413182b204c2369c06d224109ce22082728d0f06fc3b844b38d1e1a5c332860509661b5c7e1903900c519c63bc80f10dba361c037802520d6220c0cf82cd225510ae215863c8cd3106469e466786be42da330c0171f71190636e90368c731b5c42d46138b563c72301c3091d7117e63ed8d228be312ac5378501070a17b481845e1808e3f4a2edc8b10a3a29a22dec2cb17d9106e20d88e88b0f04640888d448aef41a43c78fd48a7337b44a34535a0b638b2287c219149514363d380fa85a30d8416845038a0a12d62d488c3221e17fa081c103169212d459a84e10a32158c2b28b2712b614746ef805c83a3074407744cd84aa08a225ac1030ac22d22211cbb50d8d040e28b8b350ab612d408141698b52273a081c1030df62c144ff82ef0dee2d745ad86ab1a0e200c3a98cd915e1040e4ff850f169e13345ae81690a422d6c05087ff0e2a19f416f87290a062c142918fe314c2)) (q (ReplayFast.packedGroup 6 0xe3a1aac5690ace263a198c3d30ced0bd63278dd6854f193c04882ae851f1c5439a867884c32f042ad8bc284af427c0cf40dd81ba363a11fc2552035085e37d83612059072e32a8fc4836312441ff41ab85ca0636308818c834315e4414418d8d5a1954211417f86c6024432782b082e7195433b412f8c960fac68f40e981fe3e9a030c659097619da01ac6430ced00562d682170b95001e0b1813f0bf603ec0d8812f1f5a2b04030825701d203640c682ff00b60e1c419828d06be005400b803b03b205440af80070176129425584b1033e05e40d58034800f057c0a8835f051a0c3c09f90bf0a4614140d083790c66072c003823f075609843b08f1b02e614fc0bf828f101238dc2fc8e24851f1c7c38d9015041204b42b985891d6d03a60af815901d109a60ec8dc281d301841478ac102c606c409780fb01d2036c2528d2a81d30cb42fd80a5064e0c3c2fa80e904d23d3472f8e9f1da63c0414a889684d335bc2f8835481d30cb42fd80a5064e0c3c2fa8fad03b21a9407485330be21b843718f1b090a0ac426d82a704d23c847458eef1d760a4444b42699272125417a833104d23d2a24aceff03163a6a153ce5d0cde3982147c15f01f604bc0d885fb0bfa17d40b1806104aa0c3c560813f1f5a104c09b852913ae127c34684950a461414319872903b20a9c0718007051e122c6f6876c851f1ba4328819f08ca0a3c49c84a19cbe062c780449580761d74055805a80c301842fe81630daa12542fd849f02be14040be88910dbe1b9c1d840618daa2b0409780fb0f8a06c47d681630a520764071813f0942018412c802b00760b5c7a68e5f1d3e3d4c0a8815f0a0a3b4c7808f6303660e2469744a1825e03ec0d88fad02c6125429481d9118e17ec36a849f15821f1415385fd00323f7402d84e901b63f0c242876c893f02948354495817a02c445f4007800e019411f8ea11d5e39cc74484a1058e030c5b8428f9de23a3475e90cf1c7907660ec8d5d186e187c50e42619cc63c2c44b8ed4847f3b7c78a8e6d112e3ab211cc0a500c506c601f84270362058c02e41b18a16109c01f83b9025e03ec0d8823f0472105405b80bd04c21474192424f851e38ea11cc23f084e00fc09780fb0772147411c423f884e41f211cc3f907ea192c40041b1807e109c02d83b9084e1b0401f9113015602c482d8415066e09542fa87fa81f700f410b872d0866016c0308267015602bc0588cb90d7e03ec09785f50bd60ee482d80290266093c1898fe1125103ee01e843300b603ec058910a82ff39a476d88971e2103ee219826702b203ec2198ac104ce05fc0b18e5882ff08e407d87dd047e00f4219805b015e32e413380ab042e01843e885e5027e0c3c060817f0e5a019424f8e851e1e352407284951fe206c43f18f04893f08e407d87dd009a00f42198ac1042e0184133805b015e32e43e88b8f047e04fc18780c1034a127c7538ea3092a11cc01887ab01dd127e0d2806501ca433c7f884950e9d08e607d87dd007a10cc02d8267042e018418780db02fe2b047328f0d02b23a943d5889681f710cc1338163007a10cc02d80af1972099c10b80610fa22b040bf80db047e2e3c3ee80fb02b2397411c8d4d007a10cc02d80af1972099c055821700c21f44396817f0182036c18785e5047e2e3c3ee80fb02b204fc03282391d0e3c4c072849f1fe21f8c3ed423980ca10cc133817f027e085c01e8061061e016c06d80c1158208e424f87ab0fcd08e60d28ff101ca3a7207dc7dd047e00f4219805b015e32e4133821700c2174c06084c302fe2b0428682390fe603ec3d18fbb02b20c3c00381290ce638e23f9c23908662b0413381631cad08e610b8433007a0184133817f00b603040578cb90ba608fc3ee84910fa2179435f813f061e1cb4032823902b2058c3f98d471d0603947f881b103663c0c8838f088fe712440d28ff101ca3a6a11cc0fb10361e7c2da871d04720a34404450d807a056409f830f047616d43f980071c66394428681288fe71244032881b1df23a540d288d28fbb00f4219805b015e32e4133821700c21f442e980db098605fc56087f30fba202c75a8e231d8e056411d8e710b8a062c76287c3113603ea405c03d0866016c0578cb9042e01843e887f30fba174c06d8ac1047616d42e2880b1dba389c76b881b88e600c420c83b301f644641ea480b807a10cc02d826702c61f7406d86731da11fee7f083128fe710cc13387dd02c63b3a11fc23f1ae51436286873e8fcf3c4c7358159112e3aaa11fccdf047d1f8e1938312847f0a3401e843304ce085c030830f098605fc56087e302a208fa3f1c7e305820aec77a8e45112e056474847e38fc60ad47268ef702b2225c74947e39caa3bec0ac88971d2d08fe21984c3047e3b0c15a8ec88fbb00f4219821700c204dc133423f8866130c16382c105763b046548f40801722ec005823e8fb706940d88f068e9f3d9c2398e6683573bb47ac8f011cbe06ac01881870e9d17ce514861f18bd0c4e7f58312886710ec10b84330fb617cc2f58217007a35fc12d8133047602d44b2891e8be71f6c21985f31afe085c5f8843b02c6429448f45f38be61f6e2198055100d1d9636b86a309df13c427780288be710ec10b85eb807a08ec2d4891e806b3b5476d8e251d6639cc76f80351db110ce01e8057015e) (ReplayFast.packedGroup 6 0x15744d148798abe15ac628486183f2428c07890e081d31b6c351904101d1216e2b08b44828b0514565484f86e229da426c9150ad223923b7c6570edd212e84b89f88ec302b43b047498e9228b42b18a1e909332145ed8c091a222ac2422c10316063f345ac41459f1e14640a2462993e615744fb41459f1e051468c862910673cfc4fa481d83922a2a40cc55f187d1f9e3f388191255206e2ac899c9033157449747e78ad6157c51047d18fce213c3e8480b901625442b3894e901715a42b58b1c901320244d88567134520262b4856b188d2006499856b14491fee63d856913911fce32b8caa8aff103c85085a91f5e15fa3c7cc110ac2300a2d7c5af0f1d1f8e34e87e312c91e3e3c789ac8fcf213c4d747ab9a222f9a3c2caa30ac62afa3c1cfb318b51dfe5c9856717351bce3798b8d0ace2e523bdcba50ac22e62379c5630ac22e22319c6f3182917f62fe89b50ace269a2fec5690ad6312a2f0cdf10ad2159c4bf45c78f06288c2b2892a8b5f15a42b3899e8aff1af4425412f87d604ba281c55d0ac6322a04ac0950551034606882ac89db1b0c13044d79e92191c2b68632896b13842a785550e6a15fc32f44b3808a428a254c4810c8208fa230c4e91c59114e13c884888672bfc2b18af8881b159c2ae8aa487970f2c553435587be450a0e0ccc30381010e0218047033d0c4e3bf877a828b18a40a2425f8222046412f42db87d6450a097c60b0c9604bc87481110fcd095635386390b5a306a11fc6fb1f1104063d58c570ace31ca00ac0150a2e040211ac56d1fc9040631482350202147c00a4235802a147c11a423d8dae223a11ac23d04ce08d211ec523002908d656580210c1620047d686db046a09441ed905b0b521afc35380210c16103c1898255118503d607a9046846b08f4361823506a22b2c30588010c963eb435f8015217a0b6c2d48b551f5a428c0fc878506a908d6565860b1f5a200436d85a90d4e008411a825107b6416c11f831286ab200437085030b3d08d611a8aca85b7189c1aa423d8a4e08f2151c2a3143e15ac49642a38ad2159c495423f8d7e095411f840d05b60cd211ecacb0c16200411ac64b0c4e285c2b38a14828b18444fe4015802a040428c81448383096c16582a8828b00543148611147a158451841018c4e286a00acacb002a16a435f80210c16103c461825502020e4c25a8da6820310cc2e64015802a2b2c05981450d4e182c2d48b5504660084326905709c22df484385c907d6118403190a1005204e482d86bf09f6140c276810113b2070420986712072029430041458d8614f40b18137002a2b2c30585a916aa08cc32685c9046a1afc36180210b5e08f434c869b0dae275c28189df1f86051405282a30822121c254423d8c162b2c2d4801516aa0084119864d0b924284353905300520f7c26b4015959616a435f86a70042182c25988a7158a114c27085e10b8e012c11e8b7d002a17f22f0c6a70042182c2e486db0bc1114e22987118d8614f2259cacb0b52008430585cb1f5a1b6c3f983e10e220c2425947f3959616a430587f30b95114e28e845315961fce32584d78c4e309a259c5a907e21ca2229cacb0c1620042d485c908a62b14254c04b1a69114e565860b1002229c0108acb0d4e182c2d485c91002012c1ef905b0d7e00a400a823f118612cc2844235959616a430582350c9a2b0c2e442358c162b2c22982351a32135c41c840f1ac9114e25284a91ac908d630584d10c9620042d49143009608d411f883908a51f9e30590570d4e00842e4869d0d2e1a442f047e3822213f23eecaeb06d62bfa213c139067903ee21380fb1185149629289c10ad6315a292c5650a49025604a82ac8fb7416c42f43378d3e1a4419c87db066d13b682d8029062613b46c381008fb700545f847d18ace26823d5c5610ac631123c7c56b18851db66a784ad0e9d1d860f4836102ea066404b90e0885f13a4217475d83d20eaa3a7c4e322011d262b0856714451cd635486d709c61a8a396c56316991ca63548f7316f91b8e350832b0a2919be05982ae8ca318b432846598ab615845ee46518c422922321c56b0aba26a22f0c5e109f918ce22389468bfb12cc11f45fb84aa333a206c6bf0c02333c206866a8beb159458844eb89d638b21aac3550e9230722f5c2df0bd517c632b8f948bd70d9c09a454386c617da130c26116310d661b88f77208a3f3c2b6835902ca353a130c1d904c22b945698b1b06e217ac68487f90ada1df482f81651a9e34241ac8543161d04d637d81f9026909861308bc7170a30f41b886b3185217ec61785f50e8617c22fdc55b185117e637d881884c32b945898ad304c2186c58d83710d56028468487f90ada1df482f81650aa213741e485a502050986589861b04c117d640a8a77187517c682f81650ac2425461945e58cae0a3a130c5e504c217d41b885f1185517d635786c50ff21df41ac85f5185630942a18b668beb1abc36287f71eee17c42ad8a77185917c62ad8c308bd71b1c05086af170d17965c0855b170514361568fb70f1d1406113828889771aa47c444b1896215ac2b28c1e8963264c2b1898e895712ac23584671cad12ae7ab84731cb5095e12b819c893f1c6487044959622158c58544859566040a153c363054d09ee13d82a887a72c2c2ae8b0e838307047c941d383a6))) (q (q (ReplayFast.packedGroup 6 0x157c2b28c4c921b197464f47f38caa1fca1d2c3a521c11dde4e189a51b6a39ba2f1c6d70db6018c87c890c8a7312043bb90908a13141429c44eb8bc614221c0c38109d600a2476c6bd11da14521fcc02507f112fe61184bf1865176648784bf1221175e26084bd122517562ea85d70bb23d722eacf330baa3cf248ccf611eb211cc72f491580920fe2486c48b08bd0476012801b023920160708804880f195c20341ff8c9e07fa482c655204523c605e903c91db43bc85747f587620eac54582cd0fe923a617782eb13b523964b287da90330fc408c89e88fc7048c1f587e28a07140c627855918ad15762b1855d0ad626da321c64310322662470c9410ad62a62469c8d30ad6250a469c93f0abe2a6a0e7c1cf0ad2157c59648d18fa61dcc41f8fd72041230e27181d70776155245bc70d20b514d65bd85348d6305fc15382c9218508d66fa82350d6122b60bb80288edf2e6c2b4896c83a7074c291876e90b70bbc78b411794ce1584535410f82461ce44e7810f022e25923b7c76f03a614744698ad6852f0ba414b481ba03e206a3d5c8d10ace1eaa424c07100da336a3d5c56118b11dbe081876f0a46074a3b7c1d30a3a1dbc45686af028a1b1c3fb8f770ff21df44248fcd0ac21eaa424c6af028a1b1c3fb8f770ff21df47e688488edf22b40e9876f0a3a216c29180b30dae223c36186fc90b71abc0a286c70fee3ddc42d8fcd1671216e7e6901c8edf1dbc0e9852311851dbe3b781d3028a1abc45b851d0a46216a46bc07100da0aba461c51d0625216e42d8b30916f1b1c3fc87730fa61982456c1d30a46074c28e887b95f6158457f46618b4a38c43308d0a8edf074c29181d30a3a21ec3b78c5c90f7074c28e884d909a15842b38bf8909b4224600481790f6319c40b41db99ea076a422c6c30c751cae52c856114b91b8e560883105611866573856115d517d62fa894c8843195c18a434f86e2365a0ebc4e320ce353a0e9c103028a075c0e989eb15c20bbc6da4245940e158450241d795a2074e0e9824511e9074e37181d3028a0d3c0a281d30dc6145c35786c510061d4c0eb861916d5075e0eb891911d2249a136ccf300b909163b789088483171467641d3828a1abc36287f90efa1b8c0e9876f14ca344457a41d38dc61dbc0e981450d5e1b143ff87150e56280c17784011fde19e432984b7028a1abc3628a0305de1fdc7bb87ff0ec621142d486bd048a2c6c25e826d165609046768609078e0ff421046e3828a2c246cb837115c515fe4fc856113e90e3e5078561141903760bf80dd054d0916318857e840712f424a41d587ce41f20e9c20303aa0e3c42681450d5e1b144018753160227ec17781d312ad0756101838f048a0e3c0a2820303aa0d3e35786c510061d4c3ba82ef03a622da0eac38f028a1abc36287f90fa6075457d8df90a3e13b2101c8ad028a1abc36287f90fa6342c1018773069e0e3c3b7874b0dc6208e59c84538ace2caa1c7c51703a90d3e10181d5028a1abc36287f90efa145c472883284072c040a286af0d8a1fe43e9883f078e342c11585a50ee6235c45e8af90ace208c28c8afa83ab0e3c0ea88e10aca23fa0eac6c3028a0d3c1c7820308a6075436186191185075608f820315fe252c0ea8afb020a39fa229c145071e114c361834f0406186478088eb8a3218f2461cf011177111431e44539296159457f438f8d8623ac229838f0a7a021445d46b580be22c442886b488a7051435786c510061d4c3fc877311ce230c311845311dd230e48d8fef0b162daa229c6e311fe158c47c438f91d6051435786c50ff21f4c4768519071e114c68588c30ac244921c7c1450d5e1b14401875305de0e3c0ee88f110b631c2478c6c50ff21dcc3718c5a91db23ac0a286af0d8a1fe43be85190e92239647286af0d8a1fe43b986e313f5021602f885101ae0212475c1450d5e1b143fc87d311ae1dcc58086e3086523a62b289f891cb275468889ec917f0464088896488a7051435786c510061d4c3fc877d117e114c5408a0b1ac62f92471cced20fe056a411c82315f1235e5808d0b11ab27bc1178a5291a7158456c48d1988e158c63a48c789822a723d5c7ab157d0a765448c05053a2eca462c4c102e521fe2b08bf88fbb1f745a6445388a60da443f8ab89187051435786c50ff21df452c8d1115cd22fe4788d11121922ee0a286af0d8a1fe43be88bf0a2e22ec52e8d1115d522ee0a286af0d8a200c3a981dd12320e3c1758a509037311c2ae8c6a8dc732242d28e310cc308ac1e388bc8c3337dc45d45df9036266a192c6950dc5007e00f8324857f032c15f44f986aa25ca07ac4f901e9164e06f859289cb009433043558b560d521eec4e507b913de36e86db09970ac426582ae862313dc1884077835a01da0d7c1af0bbd0a4616f8290864b006419240c98192451a053c1a9014d000e0d78002857f06a487f401380d6004a10ac2bf04290bc630c82f0917f23bc68888f2917b0a9c812883a917736344aa48b792961dbc4af48ad96a62b6c3b78b008edb3d647ad84191ec11d3e3a7845d017604943b648a9814217943ff48a38d460efc27c90b89143169471884f50d05118636b8cd508c1227e65185611909227663f8561193922465cb8561174522361758cd891130dac6cb488397aa15645eb487b98ce31c243cc8791376) (ReplayFast.packedGroup 6 0x1ddc28b80e305be05144048db50bf903de28b82a281c703dc1b080e30c9a2b0415840e381ee084c071817d042e0d842d486a70d86068408a8d010db61b8411083b106ee0de40fa81db017e1384209832f11d9045607b817d20fa0d8408a81f12152067a0d0c0f70426038c0be82170d861a9c19f81db20fa340436d86e103420a240fa805e85130d8435f85a90d4e0eb418b8379063a0a2210bc6bf0b52085c09a831706f21cd485483c2851324a466284e7033105f607180f706c2084c361817d1a021b8414482b7062a0ec215bc0f70d86084c071817d1a020cdc144c6db06c216a4353821703f204d42fc831706f233147bf8ff50c721c620bec0e301ee084c35f85a90d4e1b0c14482b702fa0c560f8853c82fb0d8435f846902fa0ec436c8321033e0c5485e4321997a011441c83f5077a0ee485743159f92364c1b086bf033e438408988a3217201bc38c907f09de0c9c1dc854f21de182215bc0f70d4e084c07186bf093e0a267e48361042e07e409a85f91fea0c5c82387ed033e01143f740f781ee19341af88590561097e4e18d971cdd03de0a280f70d8612c436589c31cde1ddc2e387ff0cae0ba438a83150b65092612489e881ef145c07b41fd8a0e0cca07bc9ab0426097c37d80f70dd217e40fe83b084bf26ac109833f01c61bec07b86db0dd241f47d6825f075a0c5c1bb831d0426331437d86bf0b521a9c144905d09d61822144c4ff0b3d097e109833f03fb07f402f424b86121332114c38100521a84208851483431afc11b84db05121c942808225056e144488640f78df6038c2d485711f92176432140e384261b0c071824b06c203dc32682a90562022c038882507c2416c66f863b16aa4284348870920f2109a099cc8d18a6369428140f78b9e092c361821301c60d84353863b04be1b8436c8d010b9606841f8869d0d3e1a442808133098e044407b8fd082670fc41b086a7022a0dd47c38133105e0cb4114868684bf1b0c12580e306c218ec10983210966076c2e0825e8b9f092c361821301c60c8419f863b03b6097c1f885c10b96131c2728eb08b831b6c1f083f10b821f6a190c3610df6085c40f8135062e0c8418e82370c7612cc2e7825f8b9a1a7412f84fc8b9f1b6c35383f10b8224a2125c24b1c9112ce35385cb0d2e1baa125c51701c71b0c109824b0966038c31d871106c204dc0f88fb5034112ce0718213093f1b0c19bc33f0a790c7e31d8d01008a429a125c0e31355068619b85ca81c7084c0718217026a0c8418f81a1026a0d9c3778db104950f0e0fc8861093d038e36184b30b9e0f0c2e686910d4e1b6c326869d0a0218ec827814501c6234a1e1c6c30966173434883c3107a06822e7c4b3108a173a259c2130d4e3f241518361042e07e409a85f91fea0c5c19090470fda12cc3f745f9867e17e22ecd0950e8a1cf2229c1f90df60d843fa42138426114c56a856315b1114e28b82130de6084c49681d306c21bec0fc81450efe36142ec421388a6084c4254949945a156c51c488d93de27544f6888d1405114e28b84529267040c6c28a0288a7051449681d306c21bec0fc8103128e3614229482583c622fc86347098c9a16b44b2808b0ccd100655685611575084e357892d028a074c081894904261c2436387ff0e2a20945908b2b0802195c5928dcd219a2c2a412c1450d5e24b44a481d304261b1c3ff87150e12040c200894b219a2094499494b828a1b1c3ff8715040619dc2b1874f8cae2d32109c9490426040c0a2874f14ae2c847ec84011f3a2c944a0c3e712611d3e4a48213020610043a783e7126224cc7f48a5e8e9f05142b1874e842724b40e983610206051436186fb03f21474295834d0426085c1b38805150e15b4684894114ca1b444a14949925a074c4a487090f0520962f88b588e13193438486a7047e1a5c0f1882516a925263c1892d028a074c0fc86fb02060d844a08567128f361459c49439b0a2c6a4a0ca57228a2caa3a7c74f162124b6496880a926710045a349318c623eb2497c0d9056124b628b8e488e9f29743688b20849309243a748c78b0a19da2d9c5b3153909ee33b8fc5118d094e661825304f524ae177818c92371bac0cf81f30df9072e5518bfd18c2072c63147d1976229e45e78fc4853b1b2c3fb8f770ffe1c543fc877312360a72263c4c712c9173631d85cc8f9b1bec87d42a38fa217f415182f110111d963ef854d02b51c3e38787cc898f02ac02b422992ca08a43b2425b898e122a111c22312ca02d412d492992521a8a465c07100da02ac05a88ca925308a47b9491fa2c6051c156470f85de1c3a1ebc3d71f3d0d76183835c8e1f0ba454845d99732159c5c84401a1e21c3c20045b38aca158c49f4179817605e2267c4cf090d024e00c8092824b440422e8fb1017604942a843bf8f5a0efc2d945d78bae1762321cd6b0c85092e634855b049520a63608579212a20f428f882882e705cc55a8d7a923b19747e2429d853a301a48dc3451f8a29ec555903b1561245633b88d1896e234243fc87f17e922ce2b08be486d30da44598b78823b13ec08e89149223379c244490d84ae025c05687188c1b0d142b08ca1121a227a1a2c9110cae0d12147c60d051d0da65f38c1506d22e9a489c01b004e01cc3b2845e9223320c642416d82da2dd41b5836d16c912fe7b584be921f)) (q (ReplayFast.packedGroup 6 0xe6c09a82d3099d07ee0fc88d904e62a1a0bec1cb03f21bec1b086c30b6a324c081817d0fea2efc0fd834c8443009c6cf4217806e084e115848483fb042c01b41fb8a6e13b20e5c1d30c3607ec0e5877083f7145c12381cb8142040c0e5835f0ffe24b432785e48397072c05087f71eee1aac2b4855f03b607ec528884f149d07ee5418ab714e20d6455641db81421fe43e981030b4a342c35586570f25072e05087f90fa616d449c81ab9a16040a0d0c0b306c9063e47085670ad224fa07dc43d01f5040641f85a3195d03de32b88c71e9103a66858bd0806f00dc595872d01ee00de00e86c316c2040405087f90ffe1f4c3b9871501d2040c41f8d0b006e1e0c279818f13e62c846cc86570ade37341989020831f02843fc87d3107e1dcc2d287ff0e2a00d2074c0e90202063c72480a10ffe1c543fc87d306be1bec40581030b4a20fc1e381a1129e157c6c28b1f03f609220d0c773006b195c01a4101803a2b2c074801d164604040e5818f86be063637d81f9022b36140814101803a391a074c0e916561cb407480f78a2e208a074c0f7022a005405087ff0ec603a400e818d031e06844f9822f02010686425801501421fe43e986ab045e183c3128f850b42146400a86c3162a18f435f82e91f4a41dc135418f8a2e03da0c6ca570a2e07f207bc11501d203dc00a8833014208bc3ff876302030ba413740e9822a0074074810113f6076c295801516461b4458940e981d22aa454f8517035504560a28115109604540d08785169a06343ff8b2b0e2a063a0d0c01d022a06841098217164214647ce8fd8842f076c05087f90fa618942b185191621084e52b811503fb158c52e41db9646072e2b18b448357158c55c41a1822a1e0a0c7c2e90bb9045608a85171065045628b8115003a2d4c3a581a1031e11c459c83d1165506865398aa315621abc1e88bde831f1c9c3ff818d99261b1a08ac517003a02843fc87d301ee0404238851f022a3ff458e41158c4a0c62080cb230ace2cc207bca590ace295a074c567153d0076045801d0b52078c326857716aa02cc37140e386c608f200ec08b003a250407184e120fa214427e40e38a3a0076045801d087624c200ec01d0116051407185a904261a9c07481151f5a03dc31c880d0af237b40808dc91072017a08ac145003a022c10986a70b5203a40c68639101a15e408a8ded064a35d20c6c0e30e21045640685791bda0eec22e8101095e3722080c5ef064903de3a481a105de2132074c6ef17ee206c6da82eb081a23a2071c5230f05022e07b801d022a03a4080836301160f9c4368824811703dc08083630c9a03a400e82130d4e1b0c0c781e3119606ac34f86910b5a149c1a880e3066a04e483c896501160aba080c0e90a32007408a81cb0f5604043a482e90319063e074811501ee084c0c78c4083971eac080874912562a32099c139001103a608a80f7003a1b0c37e8217003a04540a280e9179a04cc73e836b18a503a60a280f7022a084c00e81fd09ca076c40c896509c61b5c36587f71eee1ffc38a87f90ee6217c04b830913d214241888447086619240e580e8842f19341b1863b096507f63618115003a051407b86fd03fa0d8c11e8c4083fb0a7436587ff0c1a159c613871504f621fa0e5c103046a10845f988891789045628b81148357094c0e041158a3e03dc00e81450d8604543268d010c9a06ac1b18fc90a46411c18f825683570d8c326880d047a148c2cd8d0107da29a40cf4115853a159c2ad811517ee1bbc80f8889179504562b386cb0fee3ddc3ff87150ff21dcc27481cb0fa22c9411a903b17f503de151851901ee00740a281150d861b2c3fb8f770ffe1c542588e77138639bc3bb825f0a4a23140d58b6300c20bcc1b787e11172198a08ac0f7028a1b2c3ff8715096239bc21089c281eb243c2ef40e386a2038a074ca57123a2c92069c13f20f90076109801d01a60d8408a85a9126218c412885770d7e0f9c5aa80f5046e092c074806f00da334c67f40e987b61a9c82d80e9072503d637086db07b60f9c35f85a906c21a9c1688cff16fa416c07a80e91fa211844864115803a146408a41998d3a22fc27e418f80f2063a08ac01d0a3e04520c7c3e907b6088208ac7ab18ba1d24178810081c71a7434b876881a7007428c89ab0a3e007204bc3f107c2239200ec0e30d86085c36181150332038c1099111003a117c0c780d3197a025c08c8d1a831f436488886a7031e07f434384e7213219c466286c1001107f686c911119960d8435383a521c206740fa83971fee04640888f8905fe44544b282cf066617042858dc90b99063e1b0839f21c2067c0888718803b332c40c822907c234041528ccb22221d8411484e307c2139440c89650a120f142e686bf1a021b846d486d720ea0d84353801d03fa063c2a583ab065e14520fed0e112420e5c2de81fc84532064110d05b04a90076272881912ca138c36b86a7073e0e8487085c10b9a1afc1258b7d003a1424114854b0789066636180e30332085e32682f91efa34020ccc0e305be05140d080e3022a201488881990b522a1c28285790af60f0c06986d30f9e37220ccc0e305be05140cc81a18f5636d462e419981c61b0c08a863b100a0d8437d81f9150e12cc2bc857b07860a9400b8719033105f64a38102822b038c16f81450d86) (ReplayFast.packedGroup 6 0x23641b185f701e2008c0bf80ab02fe0b241b180250bee018436c80230d4e1d9486140618db2009446c83630bee03c403786a70d261a543488cfb00c213e40f186cd07c638b431d40d182b604ac2a740aba1361c62030c061004a23641b185f701e201bc048820d07be115441d8dbf0e31018601288d906c617dc078806f00460244013c2a70736083484d84550e310096011809106c6193401281e7004e323c6768487065a0f7c055819d01ba08c4106817700c2374c05e8723073502ae012864d004e33b41ef832d021a0342013c02503e6052401180270156009c01281f3029242841698025004e03cc0f3802301220d8c32686a7021a067407f817701fa132c186861708b6018c2e183af0d9e1a8a079c02701e600940f98149004602441b1864d0d4e0b4c086819d02ee185c1f18d830f4a02f41cd844d123503ce011802503e6052401380ab81ba02441b185c5041a427430b4027804a07bc0f980910c9a0d541ef80f2804b02ac0898027004a006c2cc88e2822702ac04883630c9a1a9c08984c90b3a41b483541138122193424380ab065a044c05e86a706c6008c190839b089a166c1d7411383ee07ac1b1864d0d4e229487d8595206a08348a040f3846a0942055c023207e044c04886a701561bf442b81bb223e178c1aa8235063902ae011903f022603cc1aa80aa8227056c06f8374815705240688023207e118c88f80aa81e7008c31a8d8304820372068c023041a0372055c02301220d8c353817709e240d40ce8593037a03cc35c8ced08061a8c2e1817e80c3018422a88ac8047008c0d385c5097233b2011c1a701561a9c04883630c9a0a9c0bf82a3004623642fb80f101a2044c4b2857107c60f7c3208029047e0bd4112863b08c21c6429c8dbf090d03461b18091026a034416b402386c6193435381f1073a1a6434786970d3613dc83783670046411c0ce41a78156024432690a1034e199a055c073015602dc40f8374834f0d541b182d3034e236407885f6834f069c5f1437582b620ec1f184d8834f07c40d3436f948a3d921b3c6a70ae21b6c35143658206210412d435d81ae10da1acc75700f906be2a481ae8687042c6b78337866e2802070d09301c2121a19bd0e514c50cd618389ea866708ac01b4331828a3642182c1451b69098e1828a1105d22a3a106c233046200a20b8c20d02e2098c88d419b833e066c0788732865f235458040fb81f61faa12dc25b13e10cb60368073090d0a3e32a828e864f18ac38b432584ea1e7424e88b51a410c8605e90f4863f005c1fc431da07e360a045c08b06330fac87443178e72022a18acf33093a3ce2188c01509bd0b661cc865d05b10c364b5908505590c1617782eb13c10bfe3ef839a85db0d8c28941a786aa069c16942d78c9a132a169d0a1005208cc27c42d18c9a0064119808f0ccd04ce360905b026600a215bc64d04660fc468040d18c9a16b41188570812b034404a42a58dae0bd2151c3eb104905ce36287ff0e2a05ca14ec4e30dae1aa47218ee6851316fc0cc427b8c96154a137d07f090d09ae17e81d90c7a3c8a12fca410ac228d212dc22f14a9095e4a485591455071e21281c71b550956153817f078e0b243ef8cec84a727dc1178a5a84a32444268424ba00623ba11bcca50ac2321a10bc36106f21d720fac3cf163907a65a58561166d044e1b081f1022503d62ae80f483b72afc2b08ab08203302c08041cb8852337c66741ad9582016c01f848a835741e466f833482fb195c48a408d811a365209ac09106c6236409a819a824300140e941118686067a080cdcf17fd001630d8004814b195c53b840711a2203a030cde10e3100160e58361042e0484354800522720244327806103f2214c0fa852b0c82021a030c6cb0ff21f4c05283c700c102960e58121042e0014676883b0946146424784d9073605fc0579000800b02940908d1b0242001428c8fbe81db11fc25440058d86001409081cb0a5a0d342294087810e0162002c005014b1b2c1e387f90fa6018641f8102800b072c09088470202085c68d8587022214642da84ed06c207d4354846503061b2c3fc87ff0efa1dcc38a80a503562b845a6810303d21abc2d2853f08c2299457a830502fa1304030827907920d7432d8bad115e0d5c07681ad05da00120d5c1db0205029635e84e10d523f9c8288237014a06aa11bc77d06ce41446e48505046e2b840f48d4f10ce2bd211bc4df0453195c081410184520f1c6898100845304840e582170a3214741b081f504521b0c5d581cb042e048428e86c50ffe1c54081836103b63b84370817316b108a67f3805883eb046480841db8396085c1b0865702f904062d1883f0202076c56441e9969a15645a140a585ae0bfc05241ab861a1a8a09ac0f1208d04860e58361042e04840f88cff03ea07a4114864f012204d4361853d0d961fe40d582f704b60f9402b41ab82fe08ac3e981aa8243072c10b82290122193c46c90e101e20d8411b8120847b42ac00690eb02b508de0ac88d882432ea40908019099508d621c843f19d908a609a810303f6076c528834f022d07ee5b68b4c82fb1fe43e9883f078e1ffc38a8773204219dc33c8447096e0b7c24186e10759021e06d80868227044c8084135839607e410b817d012243840fd81c310ee07e404890e10386193c40f91370a96)))) (q (q (q (ReplayFast.packedGroup 6 0x124c00880d91e5a0ad479580dd0f7a1eec802871d00fe435479a407f81b63cdc071807f0a1e3c62071c46508e617b41dd8f3081bb004406d8f37018202c46bb84c50cea11942358f3b1e6a21bc2f68d710bce244a069cf551e61013e027808d81b23cb2027c0db1e6e19cc33a8f3d009e3cea026c6731e79004606d8f3700223cec06c86751e590046046841701b63cdc0588091002217a4285850514de3afc79c80d9019e035c2558d29009a3cb47208ef301721c6c05382b504863caa048c0911e7903460c587d51a49024606d8f3701b219cc796408d882e036c79b80c11e66036406780d700a2124420c841d1e5a39047798f311e760194046871b0e3a02ac79e82bb211a029c04840ab81b23cb402880db1e6e124406b8ef3019e3904032808d0e36032479780ab21de3ce2055c0d71de606a405540bb81b63cdc058846508d63d5479a408d807e02e4232846b1e6a0eec04683f509f63a3a05cc07f01523c6474781591a7102ae01f80cf1c82019406b8ef301b23cb406d8f370922014406080ab1e6a0eec83e813f02b205447478ebf03160394046871f0e361c8480a80c90e0e04a46908f2f03be0c3c1628f38811b023403d85c51e3102ae06d8f370922014406980cf1c82036c79b846b00ca035c77980d91e5a03040558f19005e01fc14a871b0e4203bc06487071e5e43bc79c858905ca0792055cd390b8a18f429987b6809f02c4057804e8123069479c85071d7d02361fb840508ca02a4747407999f233dc37540238b4a02441fd84b7038d000e30c8313004602340c180ab0c060e3c1b582eb07161e343c8878b0ebe1df43b987151eee01e413c865713ca3b9404482990aae19ec0758002815702ac081802305ce008c13c81fb0cae0dac044868111b502ae43d808d8afe023401181fb014b4514081409984f20222046c1e90f060c4c1b08fa30dae29f432586190046040c046856113f2010c5a2408d9662010c4fa40898cae0d5c13f87430cfe03ca03cca3f0ac228ca025c1f100b1010e174822f0c3e1d02011cfa30626037404487830e56193c011809900f2010c34586df0d0a1a24025833f014a0e6c0bf80ab19be086411d808d017210ac3068a451bf502e63449108814b0244327836105f20bdc1cf85f7175205d406884572281012e048864f06c2085c025857d217d012e80383a8808701e418980dd01121b5c3c1872b0122193c011836121f60294025869d0d3e1a443588fb703560e6c17b83a5073a03440bb80430a6a37ba025c7830afa0c4c044872b0f06193c04880dd0dae0d8487d80a500f202e401180990096116427486c1085e421c35890bf011a0e6c66f9109085618341b740a5867e0e841d182ec809701e406e872b0f060224189804b0d261a8427880a502fe02ec85f40a58f061cac189883b0dae02245c58219017642fc1cd404b9076056c03c86d70a9e410c85f86c10c720e6c0bf82270e5e012c05783d70149037606e808906261e0c3958023013231b4002881681bb022418987830e56008c04c80dd113a001411b40dd8112037400280e281e7205453b40e3813207a206ec08906261e0c3958023013231f444881450d561b143fc877d01ba22cc5ec40dd8dae193c1b083711a1215b4879905f04e205941cd85f70aa21a2c1ce40998e561e0c04482a51f4502263c1809903d203f404c808901e6037410980dd0ac22bec189817f05be038a07ec09903d22bfc30c809901120c4c06e8b4d06c602841c6836b0ff2200c0e6877d0ea617dc07e838a81e70c4c01280f3168903f616f816506b60e6a079c313004a158459840e3975a03862c587b281bb0c4c0a28c49004a31f40a2861f04bd029627790590051022604c80a501122a340ed836b01ba045c18886570801037618781d2814b2abc2b08abc81331cac18980990f0601e404880dd004a360411080a50052012c32783630086023406f8251057a05d429d8206814b0c4c3c1802500f203746c082210456029435280190432087410d839b05be03843069087112209143bd861f1aad0386352846081bb1b5c352864f06c60372052c3130f061b5c352864f06c6029406ec0dd054e05fc2fb8321213644b4070854d0d721ac2052c313061e038c11583690c9e0094079878f071e18cc609861f0d660292079c1fb020627e480b8b4481c707ec359856101e60c3c0b6864f01c60e3c30f80a5180d038e2b080f3061e038c4fa40f38626009459840e385de187c189856102da41cc3c687910fa61c54071867d0b4a161446e889e81c716ec2dc822b04a902ee2178312813304041e583131882388404c836b004a205c1b180910c9e38bc32b80bb04e20abc115901304ad02ee2d288130d0209fa05cc0ab059e08f2055c17f0a1e0e6a04cc6591105022653d856114fd009e34b8cfb0c9a009c2e483e315821b7402d8855015e113415640278c9a022404c85c50542009a04cc6dd0d361a5c34786990c9a0d9c1f186e281131a5c67d86dd004a193404482af013220c414040898c9a17140138089100d01860a98788804f12e424540258d4e0d8c0488023004a23642fb80f1004e215c071827b210641bc05c80bb0bc60a2c17f4027804a23641b185f701e201bc0118091004e018436c802511b20d8c2fb80f100de024435380ab041a0f7c22a883b111636fc5ce40ab804a) (ReplayFast.packedGroup 6 0x3c0468e411582013c74780e500163cd424c8011082e10b40488f3280cb0b7421a800b1e6a000401f80ad1c82120420584d0801f3ce40078067005f019401740679e72003c00084a70f4101960278e8f031602ea01cc0c3005f2b04720400f8a0a3ccc0058f35009e3a3c20b850721aa037475f400b801639040178ef3009e3a3c0c580bb00ca02aa005c02f1de6002c79c81a901aa11dc79b802f1de6002c79c85890926034c065847d08ca00440008d771af2003c0c181e5070e033c3dc84c5082e00e482788b1081602cc29483468017002c05c400f805e3bcc06580111e72034c2c481e0801700bc77980d508ee3cdc0278e8f0022002c774806703460614077800f0192038c0398001056602fc0e48f2f05860ae4796829f01260a12007c04f1d1e00bc779800b1dd206140d180670192038c06a84771e6e003c0398011000233b407782b3017e072479782c705861c9479e40ef89220144065858b0f51002e06480e301aa11dc79b800f1e621064248802f1de6032c03980110002070c05f82b30a0e3afc0d2800a8193035423b8f37001e3cc420c8491005e3bcc06584651e72162406440e381aa11dc79b800f1e621064248802f1de6032c232804f1d1e004425684571e72034c0d4858903c213140c181850f723ba41928dad1d7d03560558f37005e3bcc0078f31009e3a3c06a85050a0e3ccc75f849108321f2c06ecfbd1a4903560178ef301563cdc06580111e7206a42c480d303c2060c42c40d3819e1d32017c15f005d033e0078f310f3a09d409380cf1e6500be017800f1e62013c747815f00ae3ccc0698f370176031c2398127092210640c18189200a3ba43de816b0401015e000805681a7057c3fe40919a421cfc3d387ca801f02440078e40819f141403f8f388177033c79b804f1d1e112c3e08ef302a23afc05d80c7005a034a067cf371e6203540678f3281ab03743e140d388d63494443807c819f031c0278e8f005a004421885050a163ce475f807f01ca1cdc38e81670f8601f40848f3108ca13cc01f87ae8177003c79a407f809e3a3c008850b00fd024623d804507760044181843b14d2147406a8090801f10ec1dd804f1d1e004400785050a163ce475f81b31a461cdc38e803f08961f04779851d1a4e02a2007c00f1e6e11d4055400f801e14743e0400f94d2390405d83bb1e661244000803f00b20fd4232804f1d1e004422581511de63afc05481a5001e1c6a05dc3bb009e3a3c20b803f0bb6112c3e0851d07ea3904779815108ca02a446f8ebe815b3afc046c04f1d1e349439b871d08de02a2032c04f1d1e11dc0468e410e3e1c7403280c3202a033c77480ad0a1602ea067c01105563afc0a887fc815b013c74780ad0a0e02ee6928ebe815b3ccc028804f1d1e00440008f39062a06a48468d2305663afc0df84088157128c000844109a902360278e8f08ca11dc0548e4080ff435c75f40578862057c02f404f811a013c2918056809f01fc720804102b2013a03fc07f01563cc203fc0ad018601fa056c183011a160c0008273026202b479b8f33082e1244075400f8f3a09d41ff800f209502b60ac90ba811b023400140a788ca1ed2048c5d71e6d023628c851d000242ea008c0111e6e04fc3fe407f82aa3bca02bc517023d00c642c81ff209d00461328001027e00440a18f30802304fc0008011082e017a008ce4100ae00f478c807f1e7616dc0088031010310c47994011827e0042018c47300620ecc1ea80d30f2d01fe09f800115b9015e09f804f8002015a026c0011a763cc428584451a7241ec79988b11e323cb472082950cd100be8b18e408023017c000c001019e3902000c04d1e72035c77981a901b63cdc2c48493002203040328091098a1eec3dc87bf0e3a1c1c02782bf03c201f409f8001005e029c78c81471e5a0b84040404f811a3a3c06b8ef3009e02b40c1818700fd024606d8f3708e602ec798408d81b63cdc0268f3901ae3bcc2c4849300220304016818b01d63cc405d816100f9013e026804f0d4214fc2a8808d0306013c056865e811b02440678e4101b63cdc0268f390926013c00880c1015a16240d4808d1e5e038c75f80eb1e6215cc3e390151a4a02ac74740eb88e605843e1408d809a3ce406d8f3701d60afc1c4808c81d7013479c81a901b63cdc2c484930e9a08242ba86ed10723cf2071c0f903520ca409e8573027e1c2c3aa81e0815710ec0ac8850809b02e40558f31019e013472040ab81b63cdc05584910173141479940ab8a0a141c75f80ab1e66004406080b1015e036406b8f2d1de6069400582bb0cd63cf2055c13f0f8101fe13e8ee8809f013c03f8f33019e39040558f31009b036c79b80d91e5a013402880db1e6e124423980b91e5e004406080eb0b02160c064c0e3098902e606b8ef301b23cb403280db1e6e032438d867501723cea075c0db1e6e11cc2488051002214fc0758ee90a961c4c79a40eb8062036c79b847301ae3bcc06c8f2d0c0e0ae48778f2e815710ec06c8f2d01b63cdc03f8f330ce63cf433a80ab1e75037606e871e81c71ef406ed005024d034e3ce812680ff1414027c04f1e72036c79b85890121013e79c804f1e66033c720807f0123035c779407f80ca014406d8f370926004406080b100fe029c3dc84c508ca11ac23980d31e6901fe04880db1e6e)) (q (ReplayFast.packedGroup 6 0x2d2c1a086651b8e375a055cb4713f2185400580c70d5a02d2007c00f16962b640a28b4d0cae1cc4575400f8006002c37c80c7019e2d14326835f001e2c84013816e801f031c0678b450c9a002c1af86f921fa3a02005c00b168a040c06580aa80172bfc0818b4d13f20bbc1828b4b001e03245a3810315fe27e41778b4d060a2d2c31786b70b52195c0658b2110ea2c4410184d10c563d3c7b4909b0642002c33540cb93f2032c0648b470c56187c5888d191689033e01c81211695032e5a681030cae2bfc06587dd0499032e8248afe8193032430a89f88193174c01c8b4b1f421fdc7bb8b4d15fe40ec57540c7817e00e45a540c5801e2c4205fc103169a29748a289f881770dc404c40b9802a1b2a05bc9f915d600545a680a110061d4c05b83b515fd02de2d48875016e25542b5855f16422cec00182d10dae1c3489a8728816f00545a680a10ffe1c5435f864d004a2c8400e8103084203ec58840b595d60e1c36387f71eee1ffc38a828d10e221cc5a38b4d16c6303c32e81b506e6108c7758ff905e2040a056cb4b002a2d3405087f90fa6000c5908b4b0a322c441e68333030102ae590874f0b4a169c0098b10814b187c4fc40a385de0c9a04ec65d0c223c5a049c7d90cf10246271855508f2230a046c0c701d5020e4e7801c81031aac36287f71eee1ffc38a80f6801b146c0064031813a241c048809d120e00c4480808d08ca0fac32580811a02020c05180a511fa156404940a589c615444f48e431ba9028e04e890712121aac4738d070fee3ddc2b68f490205027628d808c81230244046c8fb011a159c47c40838106239a046c00d08ca23ec484890700621aac480808111ee36ec3ff87150206195c046837c8073146c00140318c361b0c08180310b4a242401c833106be08ac454864f006d00c6484890711ea040c0908657006100e648386ab007223ba049c51711fd0246048851911ed02467a287ff0e2a23e4313810308422422046c02511de189c7e2867711ea13041b088ff031a2422041c02511de0294484408191f2192c0408d1907c6240c35681730205020631386110c3623dc4818d19120101fe05a80b70cd901ce5428acf06d62a42038c5d50e8d01be3538dea80cf438c4f540658eb22d4a02bc3371e49008e32b864f0045013e16d83eb02460662026c8b10335012e32b8c64808301040788193023500e6081862311cd00ce14e89ce806323cc017c36b062100b617e810b005a00bc01882eb05d227ba017c02d02160bf44ea8033005e058c7904033805a275408582fd06a23c84017c2ef14a500b6019802d005e0cbc01c82eb0096449436587f90a3e145c3e9836513b9012e2c1832f00720bac019802f002618f412d84c10ac2277428e835104963d840ee831d1e0100e6016802f175a0cbc17e803901c2449201cc51f0a4618f41a88f4c8067098c01782fd00660d4445d8f4c8067098c01782fd02c63d34293863c80633c845b4826a805f0514016c70f02160cdc17e826b1e420d4429b82fd02161c3c19b8f2106a209ac29880028027146400140118a3e000a007c52f001b1484001400b815e0b3c89440018002003402b8ef280030034779800f0002052c3fe4001800200347798183017639041d3800e8003003c0068ef31f56004479b800d1de6003c0dc8f3300163cd40008d771af2160c0a580311c82031c2358f97083a013479d4011801a3bcc2cc800d1de6003c0dc80011f51003e007804f1d1e3afc072800b1e6a3ccc1db849700a20034779806b005e43540098737225e1c7438184510a7e004479c85491dd200cc0c181911c8200b403e80c501061bfc796828d041609dc7c08f2a8067003477981b7082e3f2c0bd40119e66002c79a8ebf001e00bc0098737225e1c0c86a84170002065478c80110a8a3ba2008c00b1e6a013c74780e5001a3bcc0de912f0e0614fc20b8001007200442c882048023013c747803302ce00440c181068073427c6ed80170095004e0058f351e663afc007802f21aa105c1db8497009e3a3c072805100d60044000812d1a420aac88b830f1e723ba479781951e3200cc00984510f621c0410788ab1e55004e000806f0f92002c009402f809e3a3c072800b1e6a0edc24b801100021e7c3d1912f1f7611440968d210556445c1878f391dd23cbc03787c9002722ac41a400f80163cd40078f3700263cc42368e41001a2fbc7794013801e3cdc232800d1de610d43f8400f80163cd40068ef308ce112c798400d801e0034017400f8102105c007843b1e61003e0058f35076e003c0068f370b12032c24c8467098a1ef480281b0801b11040328f31001e002c79a804f1d1e2b04720846d01521c7c38e9015001a01fc799400d801a002c79a800f093206a4035805100724232006c44100ce3afc007856d0016013c747800d01ce3ba44218686801b019c75f80731e5a130c78c80a3013a0194798800f0352002c79a804f1d1e0044000800d1e560b0c160820f1e5e3cf400984490dee1c1c037806d0b0638a40f0400d80ce3afc0398f2d05660194798800b1e6a013c7478071001a3cf41638f2f038a22147998d5502a2390483d846d1e7602a444d841a801b002c79a800f0932013c747800d0dee06fc2c18ee9030a06ba039c00105720ad415d8f2f1e563cf4038844880cf002c79a80651e62) (ReplayFast.packedGroup 6 0x1a9c3268363004a040c4f883d316361f340678af680d301a4589806b0bea009424a406b963201ac05c87f90ebe000c0348b130d4e21ac0078a55020617d424a855907d62c3c5728199103209e44e7822b210e0a6c03a845480d72c640a28ad30d5e1b1c3ff87f70e2a3ddc007807f163501a658c806b024202e43fb8f770ffe1c542da8071028a2a5403480f7152501ae0358120802f208400b824f1c9d015e0858056814f360401b405580aa0d32042c4e3158a229c042817903ad022e04582890105029645b8460812f009c449408f9406299414b8af4811b099c83e857080fb27dc067810280f708cc67d801c80ef02ac3f54069962601c454b40618fce451443c405380d20182028c6751b7900ae18d83cd03e9006e18b810f10a1006600e83ef0fc6020a00bc82105220a4c79040018002056400b800100a6035c78080d91582397c74f807d0f021c7c80a81511a4a3b4a000c02b002e035c78080d91e9a02c40578ac11cbe37146e1805d04ce214400c801b1e4a3a7c20a807b0ba61c7c0b890150002349412c8ed3065614441c2402b802e035c78080d91e9a036c7b080c11582397c7ad8051092201dc02e826710a241f40158f251d3e3d6448c876d052a128401889f1011a0b8c0e8407780d2005c029813f01b63d84248805101ae3c0406c8f4d01822b0472f815102b23b4c74f81a500ee3d8c03e808f112e1e041c38389061e1c6c7a9875b0f0e0aec7b2407d9e9a397c1468295105a423c7924077834a1624068401780d22b0472f805f00b6065409f803b1e4a3a7c00b8f6300ee3d6c24e80a50e3e1d440a8815f1da61dac78084a101ca030c03d878103be21747a6828d070e0acc17d4077802e3d8c02d803b1d3e017c5608e5f02a2057c769876b1e02030c09f85231a4a034439b85890e3a3d8405380a8802f01f402f8ac11efa016c00b803b015a01dc04b8f6102be134c0cb901103861ba438c854b091102b674f815f094101de03b807d8a0a3d6a03bc05b1efa3d64015801700be2b0472f83b302be3c0406180771dda070c0bd8d330a7e3d7c24b846d06b2113a03bc0691582397c02f805b00323df47ac803b1d3e025c7b0815f1e02030c1d981951e4a00ac09f80e702a2134c7698465219e01f4187871b00ee1bd47a98ba10001029609f901502a2435c769409780d23df47ac83b300a2016c01d8e9f032a3c94015805f1582397c23987c308321c7c4f8879b07aa05443ca822d01ca1c02047c13f1582056472f8be11a5e3a7a042cac5114e0352020c5970b1e01046a7406b8052000a034c085011e01a435786ab112901a604286c90ff2040c3b9806900d6191c440408f82062204042806b00d2245c0524085810a148443e4085807221f2038c071051a048400a8759090901c60388005051a02fc05287f71eee1ffc38a801500fd01c60908015014a1ffc3fb87151eee01c4065807f81ee040a038c433000601c400a85b50d86188428c826080e31aac36388030ea61ffc38a8c9b001d01be361802c80db146428b84d080b3147428c88508093146428e8084808f143415440298a3200a4022c51d04cd00a628e8519008e0024014885109c21aa402286db0c9e2dec27e803f07ed011628d88510a2e3474059804511620ac2022c8b109c20114023851700121b04354866f0592430c33782c90d2e1b5c27b8cdf039640c43d68fc30dee121a023c85101661384023864f04ba0162023c851001200a436084e10d52011c05984e10db613f401f8058808f217c1df84fc808b002428d863c8013011428c851d008e193405988d7001204e404b8048801302cc3268029008a217c28e8047001216b4270806f0d82223c0e083950679012628d8d00808f146413340098a32011405986a900521384037885f0b5a16ac326851b056e002409988931091002635486c100521384022806f001204e442f85ad0b56146c31d82b7026602b43098cf5119201fc03840458a3a146434b826c8053146401480b3008e147435a4029808a0c2c18480290091011e28e80450a2e092407a40298c9e42cc023851d1a3600a408d83c11075012628e8045011e0c2c184869f09c2193c85980471a3600a408d83c50a861164071404586160c24022804900da00a41ec851d1161012628b8309008a023c05984fb033e012407589e307ba233482d40eb86120c2c022907f0d3e1b0404780b309f6067c25a80f48093132c327892c808b023c18480b3008e0124022819f1259023e075803f061203ac077804781661384327808f04ba011c26540ef81d6145c00d84e109fa046409280f481d714645bf40e38616087c09d871880b322c4497805881570fa41ed905b0d4e103c31885a901560e02070cce719d21baa06ed1630f320ac206ac45d1fb5034e415810280c305140508657060a1ffc2b284df158e0ae42b5871500c219da067c2ef060903361b886f08193160c00140c593ea041449140b7863205a428c863a816b186c33b40ad8b52088a055c5b10bf502060a2808080c303342498060814b0054050400f8206003c5a58b4d0cae02ac5a285a5014a2c842d380c4814b002c063800f16962d340558b45014a0a940118c90801f02ac5a2800f018e002c1af86c3028a02b432788a9169902ae007800b0156126c5a580b7018d02ae063864d001e002c5a386550156))) (q (q (ReplayFast.packedGroup 6 0x400e801b007e020c18c8123051100fe000801b0006001c0e98361003a192c11f81f90f9a1a6434786970d3600441b3864101da156c0a78a8700c6027c2829051103a0d1411c86088037000400e803f02d2006a01fc001003a040c01f804b03a615a4001876f124a025c8a2893a8097000401f8103000600740a281d3012e15a4025895f228a0d3c49e404b926e0d3c493403f820600fc5028a370d5e242c32b8811019a282201fc001003a040c0e9803f17364514001809714cd00fe000810303a62ce400e8145228a0d3c001809714f5000600081d2807b1564008403b8abe0042000c00516a600ac4fd862d0d8618f4000803b03e200f400784c10096040a01ec3610df6045201dc00512ae00ec2b48b30807700144fd86c30c7a1474000c02b0c5a1b0c1a68000806302347fd80308023003400840318dd20132008cb431682004403e8afc8043001405c87f90fa600546858023066500465a08031000a004405c87f90fa6094c0694011968200c40028015168600440818023004100c659e8b41168605140088361031a040c5a08b43028a02843fb8f770ffe1c5432b803101ee28e2018cb411686051405087ff0e2a00c47f68a5a80630044012802196822d0c0a280a10fee3ddc3ff87150d5600440818b1f0be236d453b85eb001d007e2da806e8023073c28b8c90800f1a9c3528007002218f2003c007088200840188021086201aa003c00700421a9c37386df0d4a1aa437281511162142c6fe809b1bf6378c133801f04e600fc03c819f05b1001e00380210d4e1a9401d80ab1bfa00f45228021006300c402a403d81b616343f2403b8a0a001e00387fd02c6001c22080ad000e036c22184b900be2b0402d803b02c61b9401886e705621a9c36f8d5b01c233240af8d41033e4472003c6a70d4a00f445d80210d121a1436f86a50d520144698806508221804003853d1ff6167a032c02100621a9c352809b00ab37ec6d786731be5014601086a70d4a10c46f18dfd148900f61fe8d3080431b9437380210d4e042c01e8863043202bc48f402180aa008402880310d4e1b9c35286e502c6110421d844522c60ac424580a9066e32fc032405580a2058c02a802100a200c435386e70d4a1aa43728267116201341588301016201a202ac35d00a10086028802102ba035c01886a70dce1a94372805501ba458c0a1835103fa1104245405580a20d74010c6a90ca601d42b680bf00422b1c057806707310086060807500a200c437386df0d4a008400a80550f92448a060c0750ada194c353802b01822ef432840c1817e01d42b680510ca62b1c0b186e70d5201341cc40bf80a21a9c37386df0d4a1b9405f802b0182055c313863d00f1030637386a90dca01343b3892c817f0144354844102c6111405f8067023d02fe01886df0dca1b9c05f40678dce1aa403340bf99ca33c433a807881631aa40ab811e80eb01d402886df0d76167a028c6a70d5202c46de8051005602fc20f841d1b6e1c146dc40bfa24e014602884451b8501460188da100a202c622086a70d4a18f4056c6a50d4e09a2035c6a70d121a1435285ff148900fe35286a90b3200fc0a6853c807f037c2e8859909b21294698401f80561a9c35486e51be610646ec83f3063e007c01f826e80cf458c0cd40658d4e1a942f9403180ce019409b803100d61a24342850b20f61812032c03100ce019403586850d1a0ce41c8910c806300c4055c6a70d4a22ea018c06700ca02ac1cf833f064602b46a88d1700621b9c36f86e502821f5c03c40ad8d4a1a9c00881d881571a9c3528b611b85019e032806b0d4e1a2435288c100ce43648888283229a0b3c884406780ce0046354801080cf019c03282f90d4e1a9431e81d91b860d34055852309b237cc25f86e5035902ae03586890d0a02c2033c06500d61a9c352800500ce00dc05680ab0c7a370c057834c8163104c36a8604815f1aa42918002815702bc0328067006e00143528527069a08d405540af80d601940028067006e02b43528e3f1b8502b635386a503b202b43e28527054e0d34055406780ca0014033806b0d4e1a24352837f2212194c05684df15b60dc457640ad8d4e1a24352860b106e0762033c0650d4e019c0028b5280cf1a945af406580ce02b403283210dca1b9c424909b059a4532033c0ad0d4a0d246d981d3175d019684d86a506921a9c0858d5b065e019c1c1806506da36ca056c6850d1a1a946af82cd05960cea035c6a70d4a18dc03540ab8d4e1b9c36f86a90dca219408f80e081531a9c352834280d71a943538a4500d61a94332848d1bf501d6354800280d705143328dfb00ea01ac0a286651bf61a9c05487f3194d02a60a282710d5219946fd834505be1b9409080b90ff21f4c3b98103107e44cc45783c70152111c849848880eb05143328dfb05be366c03581030d4e1fcc3548345028a048405c87f90fa644cc0548075028a18fc09080b90ff21f4c2dd822b107e0f1c3b988bd15dd02a61828c6080eb15a4482406b8caa040a034c33719b900e617590b4805700ac01c852100572c64034814500d62c4c09080b90ff21f4c3b980d31636040c355883f0a2e2c340158569129a19841b2406b963201a4434810300d625340298b1a80d7040c0a2806b0df60d840fc894280d701ac52a810315ee0bac1828b1a80d7) (ReplayFast.packedGroup 6 0xfc00a8569005100fe28b803e800300045a8404f8002015a026c00100e5011e0008b56808b0004832403f800239e201dc0010e1d00de0008b28806b0004583403180022bca017c00115bd00a60008b36804f0004526401f80022af200ec0011521006e0008b5e803300044f3401580022572005c001140100260008a12800f00048148acc800b00041148b5e8003001c00a801100020012003c001000500162ac800e8003001c00286c3003200040e986fb06c207e429b80448003000400480191a32001400f8145001602e43ff87150035006600c80088037299408182e90125001e28b801f048d001600380090002025c0e98005003e0094414834a800f0024000809703a6009c002801f004a192c2d4807b00aa068442480070695002600f800100521b5c00d801d112600c401780090bf900c600080290dae0074449801b01721ffc38a801f00162cac28f802b014612f460c81ed182d0076000801f0036007405c87f90ebe08ac04781028037147c00d4029a056007e01b801f00620004005801d0052021403088d2805300d40c7401f8002007c04b864d06be016c01b8879000200dc326801f012e0514050835f00b6004437d83051b0a0b7c04a82710a81007e0008037028a028440187530016074c01f84f30ad2156c01d801f002200a4067870d0b52209c03d8050807f002c08180cf0a2e2bea014c03f0ad200a417780cf013a273201fc14515f60d1442d403b9012033c2f04037801600c428f802b00d6051408180a10ffe1c54067842115f100d68a288088063147c00cc523003100a64c582f113110066000864b0ecd005600080050a3200fc360829d002a0062002c519001200fa000c029006e001400089450016272c8a289c8805300a40028565006a00a4000800b000a145c01840358a2e3272018cc99228a2ae2014c00b000200a400580370002001439d8569139245144a24029800a2aa463f914518f5000600080370052001439d4001806e001400087fb005300a40374001801600dc01a851f016600040a28005060a033c16f8031130e1bec6c285f91ff500c618282df000a00dc00580350a3e051405980010abe004436b80310df6016c02680a71b0a17e42d790db0122092201ac081028a00dc002800b119e00d44df835f0076000420b8052807702843fb8f7700160c1400282f1192e0b7c3fc87730d7e157c2b5801118aa000c36b864f09ae138c1388046806f00dc01d806b028a02843fb8f770ffe1c5403f800e807700145a94037800a2d4c0058031806e074c05c88030ea60bbc66c8030806f00145804035800a32640678c10806300145f480cf17710086014802c80331b0c05b892c802b006400e816919ea022a005c00b0d86008400a8031006a0094325851907d6013c01f8d010c761afc2ac829d002100d684b800a8063248c2b2800a80430324005c00f0a2e002c3ba4015800a27ea005c00513f6003c00a8021004a18a40108363001e1934012801d1092002c361802f0c9a26e42bc8843041a40cc6e0402f8c9a0d8c42486d70b5201dc28b85230061008600580b910061d4c446401586c21bec0fc81451265002e00589eb140627544f683350176040a005c1d30d86005400780210002002c02685370a32047c1a6806519d100861af864d012e016c3f3401583a601ac007400b9002001601d8121004202e43fc87d3001600540178035006e16e427a80050b76159c3fb8f770ffe1c543b9828d17a61aac341821117a2226403a8bb0806f159c00585a517a100d60108567001600dc005801501721fe43e9802f045603a2017c021001600bc01a856700ce005405c87f90d561fdc7bb8773114229dc1a982d480cf02e4401875317f60dac8398a26806b002c01080350ace318a01ac00b002a02e43fc87d3004244cc595402f8016010449640218016001401a8c4b1792311c32b802f125a008457d404180d6000a01ac0b90ff21ffc38a8015167200d4081403b800a00a4090401f926a27444bd83b51315002e005801f024202e43fc87d301a608ac3b98103000a169400a883f078e22f432788a912be010402d803a808302e40818005002a1fe43e9883f078e034c11587730b4a22f43b8400b803e048405c87f90fa6034c1158773020600142d28015107e0f1c45e864f0082002c45487788083007c09080b90ff21f4c069822b0ee6040c00285a5002a20fc1e388bd0ffe193c3e987150b6a05f4147895f16b215a42af86bf16720044033804121f9007e0598005803e001405c87f71eee1fe43b987d3002a0c3c1c380710206169468587590d56195c6cc82d514ee40842b681b5042a111c34184dd0a8e01e62a7801080e301c400f800501721fe43e980d304521d62038c071003e001405c87ff0e2a00547f68a0280e3007c002801501721fdc7bb87ff0e2a33f42b68fed016a12dc00f8071150e248c2b4851713e901d63558db51b3238ac53b82d505e606d42498cba80cf138c67a89e907ba09741e3905b00ce16e2037c519000101ae28f852300d30d8435a40418a3214b408e804080cf168439a404d8c9e0132032c0c511cd00d63b987d30b4a00d441f4007800e0292023c007008d017e00380ec80b7001c3e64055800e414a028c007210d013600388528097001c1ce4045869a1fd200dc52304ce006a01fc0450037)) (q (ReplayFast.packedGroup 4 0x934001851f0025002600480270032195c019400b8a36009428c81d90a36003c012810b0a36002c007c0490029002e28d851900220084012800b0036003a005c52d0c7a002a008c51b002a00ac014851b004a146401084e100921474016802f004600442408475006a360c2e880bd11e201e414380630976012c1d18559002e007a01ac3610221008e017851d09c2377c011402f88fe09cc68d402d8a360094024802c805701b4014c51d0a3600841a68f610a3623ac012c0590a3a13840ea84fc8047146404340218a36147428c805d004213841f889670029008628d8021002a146428e806880170d340274005800a002a00dc4c10055004e315802a802307e402f4001802a008c0158013002a040c00d80110002145c014856700a600da011c10300360044000861d00a2008c01b4011802200dc01285670051009628b800f0022158c01b4011804a0052005c02f0036040c0188029006600d400580430ace000401b864b002a000c2ad8361002100be28b80c7007a00bc081403380720dac3408098805f0114063801b000a00c402a802f002a158c01b8519007e00ac26086770fd21dcc16a837b0c8a000402385a10d7e00ca02ac30706e20222008c05b0021014e5b0802280a3187425e801b079a1094081403f8a3200ac0978d5c802b) (ReplayFast.packedGroup 0 0x1a002c00a80410002040c018803b0012001400e804d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29945 : (runProg 6 (evenMask 217) (s29945,get4 s29945 0) p29945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h56 h64 h68 h84 h90 h93 h107 h108 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s29945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z806,(R (R (R Z5086 u26 26) u84 84) u90 90),Z806,Z806⟩,⟨Z1788,Z5610,Z1788,Z1788⟩,⟨Z2661,Z6885,Z2661,Z2661⟩⟩,⟨⟨Z271,(R (R (R Z4311 u26 26) u90 90) u127 127),Z271,Z271⟩,⟨Z1046,(R Z5229 u93 93),Z1046,Z1046⟩,⟨Z1963,(R Z5779 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z7073,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R (R Z4793 u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5346 u26 26) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6176,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3318,(R Z7451 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),Z4981,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5444,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6428,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5140 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1842 u4 4) u44 44),Z5657,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2680,Z6905,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z311 7),(R Z4393 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1108,(R Z5264 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5846 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7143,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4904 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1374,(R (R Z5366 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6244,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3376,(R Z7512 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z705,Z5007,Z705,Z705⟩,⟨Z1650,(R Z5487 u127 127),Z1650,Z1650⟩,⟨Z2507,(R Z6494 u28 28),Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5176 u84 84),Z917,Z917⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5710,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2735,(R Z6961 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4576 u117 117),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),Z6048,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7227,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z547,Z4927,Z547,Z547⟩,⟨Z1427,(R (R Z5395 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u46 Z2297 46),(R Z6310 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3441,Z7634,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),Z5037,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5522 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2592,(R Z6560 u28 28),Z2592,Z2592⟩,Z3696⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),Z4228,(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨(R Z969 u67 67),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1922 u117 117),(R Z5746 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2836,(R Z7000 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4735 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1184,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6120,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3201 126),Z7294,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4952 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 Z1542 126),(R Z5419 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6370,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3506,(R Z7761 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z780,(R Z5067 u84 84),Z780,Z780⟩,⟨Z1746,(R (R Z5562 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2640,Z6644,Z2640,Z2640⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z810,(R (R Z5105 u84 84) u93 93),Z810,Z810⟩,⟨Z1794,(R Z5616 u127 127),Z1794,Z1794⟩,⟨Z2665,Z6889,Z2665,Z2665⟩⟩,⟨⟨Z289,Z4332,Z289,Z289⟩,⟨(R (R Z1074 u93 93) u117 117),Z5237,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1975 u110 110),Z5817,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),Z7080,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R (R (R Z4798 u26 26) u90 90) u127 127),Z462,Z462⟩,⟨(R u121 Z1276 121),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6192,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3322,Z7465,Z3322,Z3322⟩⟩,⟨⟨Z657,Z4986,Z657,Z657⟩,⟨Z1614,Z5454,Z1614,Z1614⟩,⟨Z2463,Z6448,Z2463,Z2463⟩,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4080,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z859,(R Z5146 u84 84),Z859,Z859⟩,⟨(R u108 Z1849 108),Z5670,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2684 56),Z6919,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4416 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z5271,Z1124,Z1124⟩,⟨(R u71 Z2013 71),Z5855,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7158,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,(R Z4908 u84 84),Z514,Z514⟩,⟨Z1379,(R (R Z5371 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6260,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z5013,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5499 u117 117),Z1654,Z1654⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R (R Z5182 u84 84) u127 127),Z935,Z935⟩,⟨Z1879,Z5715,Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6973,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4632,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5303 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z6062 u28 28),Z2058,Z2058⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7247,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z6324,Z2310,Z2310⟩,⟨Z3447,Z7659,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R Z5043 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R Z5532 u93 93),Z1720,Z1720⟩,⟨Z2607,Z6572,Z2607,Z2607⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4265 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z5214,Z983,Z983⟩,⟨(R u46 Z1926 46),Z5763,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7029,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4755 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1195 56),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6132 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3208 126),(R Z7322 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,Z4959,Z609,Z609⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6382,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3522,Z7848,Z3522,Z3522⟩⟩,⟨⟨Z787,(R (R Z5072 u84 84) u127 127),Z787,Z787⟩,⟨Z1754,(R (R Z5573 u93 93) u117 117),Z1754,Z1754⟩,⟨Z2645,Z6656,Z2645,Z2645⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R Z5121 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1805 107),Z5632,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2671 56),Z6893,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z293,(R Z4356 u117 117),Z293,Z293⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z5822 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7107,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,Z4842,Z473,Z473⟩,⟨Z1358,(R (R Z5356 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2230 107),Z6212,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,Z7481,Z3328,Z3328⟩⟩,⟨⟨Z680,Z4992,Z680,Z680⟩,⟨Z1637,(R Z5460 u117 117),Z1637,Z1637⟩,⟨(R u108 Z2487 108),Z6464,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4105 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5686 u127 127),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2695,Z6934,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),Z4496,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,(R Z5276 u127 127),Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R Z5868 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z7173,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4914 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1387,(R (R Z5376 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u108 Z2283 108),Z6276,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z5017 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5510 u93 93),Z1658,Z1658⟩,⟨(R u121 Z2548 121),Z6532,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R (R Z5194 u26 26) u90 90) u93 93),Z943,Z943⟩,⟨Z1894,(R Z5728 u117 117),Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),Z6984,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4656,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),Z6080,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u108 Z3116 108),(R Z7252 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R Z4942 u26 26) u90 90),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5406 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2344 u110 110),Z6342,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z765,(R (R Z5053 u117 117) u127 127),Z765,Z765⟩,⟨Z1729,(R (R Z5538 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2612,Z6592,Z2612,Z2612⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4285 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5218 u117 117),Z1023,Z1023⟩,⟨(R u46 Z1935 46),Z5768,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 Z2885 56),Z7042,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1201 56),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7409,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z623,(R Z4967 u93 93),Z623,Z623⟩,⟨Z1566,(R (R Z5430 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2415,Z6400,Z2415,Z2415⟩,Z3545⟩,⟨⟨Z796,(R (R (R Z5076 u26 26) u84 84) u90 90),Z796,Z796⟩,⟨Z1758,(R (R Z5586 u93 93) u127 127),Z1758,Z1758⟩,⟨Z2651,Z6680,Z2651,Z2651⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5132 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R (R Z5649 u117 117) u127 127),Z1819,Z1819⟩,⟨Z2675,Z6898,Z2675,Z2675⟩⟩,⟨⟨Z298,(R Z4377 u93 93),Z298,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),Z5258,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5839 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z7128 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z484,(R Z4882 u127 127),Z484,Z484⟩,⟨Z1369,(R (R Z5361 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6228,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z701 u110 110),Z5002,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1643,(R Z5469 u117 117),Z1643,Z1643⟩,⟨(R u108 Z2498 108),Z6484,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4121 u84 84),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z913 u84 84),(R Z5165 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1858 108),Z5700,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6945,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4527,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,Z6036,Z2031,Z2031⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7203,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4921 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1391,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1391,Z1391⟩,⟨(R u108 Z2287 108),Z6296,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),Z5031,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5515 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6542 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z4197 u93 93),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5198 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1902,(R Z5734 u117 117),Z1902,Z1902⟩,⟨(R u56 Z2828 56),(R Z6994 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4716 u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z6108,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3195 126),Z7281,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z4947 u26 26) u90 90),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5411 u26 26) u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6360,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3500,(R Z7746 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z775,(R Z5060 u84 84),Z775,Z775⟩,⟨Z1740,(R Z5545 u93 93),Z1740,Z1740⟩,⟨Z2623,Z6622,Z2623,Z2623⟩,Z3783⟩⟩,⟨⟨⟨Z267,(R (R Z4296 u26 26) u90 90),Z267,Z267⟩,⟨Z1032,(R Z5224 u93 93),Z1032,Z1032⟩,⟨Z1956,(R Z5773 u127 127),Z1956,Z1956⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7058 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4788 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5341 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨(R u126 Z3303 126),Z7436,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4974 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,Z5436,Z1585,Z1585⟩,⟨(R u107 Z2428 107),(R Z6412 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3579⟩,⟨⟨Z800,(R (R (R Z5081 u26 26) u84 84) u90 90),Z800,Z800⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨Z2657,Z6708,Z2657,Z2657⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z807,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z807,Z807⟩,⟨(R Z1789 u43 43),Z5611,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2662,Z6886,Z2662,Z2662⟩⟩,⟨⟨Z272,(R Z4313 u93 93),Z272,Z272⟩,⟨Z1049,(R (R Z5231 u93 93) u117 117),Z1049,Z1049⟩,⟨(R Z1971 u110 110),(R Z5782 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7074,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R (R Z4794 u26 26) u90 90),Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5347 u26 26) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6180,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3319,Z7453,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4983,Z652,Z652⟩,⟨(R Z1604 u127 127),Z5446,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z6432,Z2454,Z2454⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z5141 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5661,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2681,Z6906,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z312 7),(R Z4396 u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R Z5267 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),Z7145,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R (R Z5367 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6248,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3380,Z7520,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,Z5488,Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R Z6496 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4133 u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z919,(R (R Z5177 u84 84) u127 127),Z919,Z919⟩,⟨(R u68 Z1863 68),Z5711,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6965,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5299 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z3071,Z7237,Z3071,Z3071⟩⟩,⟨⟨Z573,Z4929,Z573,Z573⟩,⟨Z1430,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1430,Z1430⟩,⟨(R u46 Z2299 46),(R Z6312 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,Z7641,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R Z5038 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5524 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6562 u28 28),Z2596,Z2596⟩,Z3750⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),Z194,Z194⟩,⟨Z971,(R (R Z5206 u26 26) u90 90),Z971,Z971⟩,⟨(R Z1923 u117 117),(R (R Z5749 u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z7014,Z2839,Z2839⟩⟩,⟨⟨Z387,Z4739,Z387,Z387⟩,⟨(R u56 Z1189 56),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2115 121),Z6124,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3203 126),Z7295,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z4953,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R u126 Z1546 126),(R Z5420 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6372,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3512,(R Z7766 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z782,(R Z5068 u84 84),Z782,Z782⟩,⟨Z1750,(R (R Z5565 u93 93) u127 127),Z1750,Z1750⟩,⟨Z2642,Z6646,Z2642,Z2642⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z5109 u84 84) u93 93),Z811,Z811⟩,⟨(R u107 Z1796 107),Z5625,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2666,Z6890,Z2666,Z2666⟩⟩,⟨⟨Z290,Z4340,Z290,Z290⟩,⟨(R (R Z1075 u93 93) u117 117),Z5239,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1976 u110 110),Z5818,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2952 121),(R Z7085 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4818 u93 93),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u121 Z1277 121),(R (R Z5352 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6196 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3323,Z7466,Z3323,Z3323⟩⟩,⟨⟨Z663,(R Z4987 u117 117),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),Z6452,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨Z864,(R Z5149 u84 84),Z864,Z864⟩,⟨Z1850,(R Z5671 u127 127),Z1850,Z1850⟩,⟨(R u56 Z2685 56),Z6920,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4437,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z5272,Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R Z5856 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z7166,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4910 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1381,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1381,Z1381⟩,⟨(R u108 Z2279 108),Z6264,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5502 u127 127),Z1655,Z1655⟩,⟨(R u121 Z2541 121),Z6516,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,(R Z5185 u84 84),Z938,Z938⟩,⟨Z1885,(R Z5716 u127 127),Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6980,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4644,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5306 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R Z6064 u28 28),Z2067,Z2067⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7248 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4939 u26 26) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1443 u90 90),(R (R Z5401 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2336,Z6328,Z2336,Z2336⟩,⟨Z3449,(R Z7692 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z754,(R Z5046 u127 127),Z754,Z754⟩,⟨Z1723,(R Z5534 u93 93),Z1723,Z1723⟩,⟨Z2608,Z6576,Z2608,Z2608⟩,Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4268 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),Z5215,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7030,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4761 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u56 Z1197 56),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6134,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7333 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z615,Z4961,Z615,Z615⟩,⟨Z1557,(R Z5426 u93 93),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6384,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3524⟩,⟨⟨Z788,(R (R (R Z5073 u26 26) u84 84) u90 90),Z788,Z788⟩,⟨Z1755,(R (R Z5577 u93 93) u117 117),Z1755,Z1755⟩,⟨Z2646,Z6664,Z2646,Z2646⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),(R Z5634 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2672 56),Z6894,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z294,Z4364,Z294,Z294⟩,⟨Z1082,Z5251,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5828 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7117,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,Z4852,Z477,Z477⟩,⟨(R Z1363 u28 28),(R (R Z5357 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2233 107),Z6216,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3331,Z7482,Z3331,Z3331⟩⟩,⟨⟨Z683,Z4995,Z683,Z683⟩,⟨Z1638,(R Z5463 u127 127),Z1638,Z1638⟩,⟨Z2489,Z6468,Z2489,Z2489⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R Z5153 u84 84) u117 117),Z909,Z909⟩,⟨(R u68 Z1854 68),Z5691,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z6935,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),Z4508,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z7186,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z522,(R Z4915 u84 84),Z522,Z522⟩,⟨Z1388,(R (R Z5377 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u108 Z2284 108),Z6284,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5511 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R Z6534 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3666⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4176 u84 84) u117 117),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z954,(R (R Z5195 u26 26) u90 90),Z954,Z954⟩,⟨Z1895,(R Z5731 u127 127),Z1895,Z1895⟩,⟨Z2825,Z6990,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,Z6084,Z2078,Z2078⟩,⟨(R u108 Z3117 108),(R Z7255 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4944 u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1458,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1458,Z1458⟩,⟨(R Z2345 u110 110),Z6348,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3472,(R Z7739 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z770,(R Z5056 u127 127),Z770,Z770⟩,⟨Z1734,(R (R Z5541 u93 93) u127 127),Z1734,Z1734⟩,⟨Z2613,Z6596,Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4287 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5221 u127 127),Z1025,Z1025⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,⟨(R u56 Z2888 56),Z7051,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1202 56),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7413 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z625,(R Z4968 u93 93),Z625,Z625⟩,⟨Z1568,Z5432,Z1568,Z1568⟩,⟨(R Z2423 u43 43),Z6404,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3546⟩,⟨⟨Z797,(R (R (R Z5077 u26 26) u84 84) u90 90),Z797,Z797⟩,⟨Z1759,Z5593,Z1759,Z1759⟩,⟨Z2652,Z6682,Z2652,Z2652⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4057 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5133 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5652 u127 127),Z1821,Z1821⟩,⟨(R u56 Z2677 56),Z6899,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4380 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5260,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z7129 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4883,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1370,(R (R (R Z5362 u26 26) u90 90) u127 127),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6232,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3372,(R Z7502 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z702 u110 110),Z5004,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1644,(R Z5472 u127 127),Z1644,Z1644⟩,⟨(R u108 Z2499 108),Z6486,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4123 u84 84),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5168 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5703 u117 117),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6949 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4528,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5294 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),Z6040,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3048 121),(R Z7205 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4922,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1392,(R (R Z5390 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u108 Z2288 108),Z6300,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3427,(R Z7595 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R Z5032 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6548 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4216,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5200 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1919,Z5736,Z1919,Z1919⟩,⟨(R u56 Z2829 56),(R Z6995 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4720 u117 117) u127 127),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),Z6112,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3197 126),Z7285,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6362 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3501,(R Z7752 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z776,(R Z5062 u84 84),Z776,Z776⟩,⟨Z1741,(R (R Z5550 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2632,Z6628,Z2632,Z2632⟩,Z3784⟩⟩,⟨⟨⟨Z268,(R (R (R Z4300 u26 26) u90 90) u117 117),Z268,Z268⟩,⟨Z1038,(R Z5225 u93 93),Z1038,Z1038⟩,⟨Z1957,(R Z5775 u117 117),Z1957,Z1957⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7059,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4789 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R (R Z5342 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2177 108),Z6166,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3306 126),Z7443,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,(R (R Z4975 u93 93) u117 117),Z647,Z647⟩,⟨(R Z1600 u93 93),(R Z5439 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2434 107),Z6416,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3589⟩,⟨⟨Z803,(R (R (R Z5082 u26 26) u84 84) u90 90),Z803,Z803⟩,⟨Z1764,(R Z5604 u117 117),Z1764,Z1764⟩,⟨Z2658,Z6710,Z2658,Z2658⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z808,(R Z5092 u84 84),Z808,Z808⟩,⟨(R Z1790 u43 43),Z5612,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2663,Z6887,Z2663,Z2663⟩⟩,⟨⟨Z287,(R Z4316 u93 93),Z287,Z287⟩,⟨(R Z1072 u117 117),(R Z5233 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1972 u110 110),(R (R Z5785 u117 117) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2949 121),Z7075,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R (R (R Z4795 u26 26) u90 90) u117 117),Z453,Z453⟩,⟨Z1235,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6184,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3320,Z7454,Z3320,Z3320⟩⟩,⟨⟨Z653,Z4984,Z653,Z653⟩,⟨(R (R Z1605 u93 93) u127 127),Z5452,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u46 Z2456 46),Z6440,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5142 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,Z5664,Z1847,Z1847⟩,⟨Z2682,Z6915,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z314 7),(R Z4397 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z5269,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5852 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7153,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4906 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1376,(R (R Z5368 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6252,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3382,(R Z7529 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,(R Z5490 u117 117),Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z6500,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4143 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,(R Z5178 u84 84),Z924,Z924⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5712,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6971,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4588 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z6056,Z2052,Z2052⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7240,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4931,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1439,(R (R Z5397 u26 26) u90 90),Z1439,Z1439⟩,⟨(R u46 Z2304 46),Z6316,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,(R Z7646 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5527 u93 93),Z1706,Z1706⟩,⟨Z2602,(R Z6564 u28 28),Z2602,Z2602⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4256 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R (R (R Z5207 u26 26) u90 90) u127 127),Z974,Z974⟩,⟨Z1924,Z5761,Z1924,Z1924⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7017,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1191 56),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),(R Z7297 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5421 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6376,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,(R Z7768 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z783,(R (R Z5069 u84 84) u117 117),Z783,Z783⟩,⟨Z1751,(R Z5566 u93 93),Z1751,Z1751⟩,⟨Z2643,Z6648,Z2643,Z2643⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5117 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5628 u117 117),Z1797,Z1797⟩,⟨(R u56 Z2667 56),(R Z6891 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z291,Z4344,Z291,Z291⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨Z1977,(R Z5819 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7093,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R Z4820 u93 93),Z467,Z467⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5353 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6200,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3324,Z7469,Z3324,Z3324⟩⟩,⟨⟨(R u46 Z665 46),(R Z4990 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R Z6456 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z868,(R Z5150 u84 84),Z868,Z868⟩,⟨(R u68 Z1851 68),(R Z5683 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2686,(R Z6922 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),Z4464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,(R Z5273 u117 117),Z1126,Z1126⟩,⟨(R u71 Z2018 71),(R Z5864 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7170,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4911 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1384,(R (R Z5374 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u108 Z2281 108),Z6268,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R (R Z5505 u117 117) u127 127),Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z6524,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R Z5192 u84 84) u127 127),Z940,Z940⟩,⟨Z1888,Z5725,Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z6981,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4648 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5308 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z6068,Z2069,Z2069⟩,⟨Z3102,(R Z7249 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4940 u26 26) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5402 u26 26) u90 90) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2339,Z6332,Z2339,Z2339⟩,⟨Z3469,(R Z7695 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z758,(R Z5047 u117 117),Z758,Z758⟩,⟨Z1724,(R Z5535 u93 93),Z1724,Z1724⟩,⟨Z2610,Z6580,Z2610,Z2610⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4272 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z995 u4 4) u28 28),Z5216,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),Z7034,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4762 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1198 56),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6136,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,(R Z7360 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z620,(R Z4965 u127 127),Z620,Z620⟩,⟨Z1560,(R (R Z5427 u93 93) u117 117),Z1560,Z1560⟩,⟨Z2401,Z6392,Z2401,Z2401⟩,Z3528⟩,⟨⟨Z790,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z790,Z790⟩,⟨Z1756,(R (R Z5580 u93 93) u127 127),Z1756,Z1756⟩,⟨Z2647,Z6668,Z2647,Z2647⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R Z5127 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1814 u67 67),(R Z5637 u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2673 56),Z6895,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z295,(R Z4367 u127 127),Z295,Z295⟩,⟨Z1088,(R Z5254 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5831 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7120,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨(R Z1364 u28 28),(R (R Z5358 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),Z6224,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3335,Z7486,Z3335,Z3335⟩⟩,⟨⟨Z689,Z5000,Z689,Z689⟩,⟨Z1639,Z5466,Z1639,Z1639⟩,⟨Z2490,Z6472,Z2490,Z2490⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1855 108),Z5693,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2706,Z6937,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z325 71),Z4524,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7191,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4917 u84 84) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1389,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1389,Z1389⟩,⟨(R u108 Z2285 108),Z6288,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z5020 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5513 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6536 u28 28),Z2560,Z2560⟩,Z3668⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4184 u84 84),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z958,(R (R Z5196 u26 26) u90 90),Z958,Z958⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨(R u56 Z2826 56),Z6991,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4696 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),Z6092,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3119,Z7270,Z3119,Z3119⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4945 u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1461,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1461,Z1461⟩,⟨(R Z2346 u110 110),Z6352,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3475,(R Z7740 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z771,(R (R (R Z5057 u26 26) u84 84) u90 90),Z771,Z771⟩,⟨Z1735,(R Z5543 u93 93),Z1735,Z1735⟩,⟨Z2619,Z6600,Z2619,Z2619⟩,Z3778⟩⟩,⟨⟨⟨Z247,(R (R Z4288 u26 26) u90 90),Z247,Z247⟩,⟨Z1027,(R Z5222 u93 93),Z1027,Z1027⟩,⟨Z1951,(R Z5770 u117 117),Z1951,Z1951⟩,⟨(R u56 Z2897 56),Z7055,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4786 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),Z1203,Z1203⟩,⟨(R u46 Z2141 46),Z6160,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7423,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4971 u93 93),Z629,Z629⟩,⟨Z1574,Z5433,Z1574,Z1574⟩,⟨Z2425,Z6408,Z2425,Z2425⟩,Z3547⟩,⟨⟨Z798,(R (R (R Z5078 u26 26) u84 84) u90 90),Z798,Z798⟩,⟨Z1760,Z5598,Z1760,Z1760⟩,⟨Z2655,Z6684,Z2655,Z2655⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4059 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5136 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,Z5653,Z1824,Z1824⟩,⟨(R u56 Z2678 56),Z6900,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4384 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z5261,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5842 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z488,(R Z4885 u117 117),Z488,Z488⟩,⟨Z1372,(R (R Z5363 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6236,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u110 110),Z5005,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1646,Z5481,Z1646,Z1646⟩,⟨Z2500,Z6488,Z2500,Z2500⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4124 u84 84),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z915 u90 90),(R Z5173 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1860 68),(R Z5707 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6957,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),Z6044,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7213,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4923 u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1393,(R (R Z5391 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u108 Z2294 108),Z6304,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R Z5035 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5519 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6550 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z4221,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5201 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1920 u117 117),(R Z5737 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2830 56),(R Z6996 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4732 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1177,Z1177⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z7286,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4950 u26 26) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6364 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,(R Z7753 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z777,(R Z5063 u84 84),Z777,Z777⟩,⟨Z1743,(R Z5559 u93 93),Z1743,Z1743⟩,⟨Z2634,Z6632,Z2634,Z2634⟩,Z3789⟩⟩,⟨⟨⟨Z269,(R (R Z4307 u26 26) u90 90),Z269,Z269⟩,⟨Z1041,(R Z5227 u93 93),Z1041,Z1041⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7070,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4791 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5344 u26 26) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),Z6168,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7444 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z649 u93 93),Z4979,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5441,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u107 Z2438 107),Z6420,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3591⟩,⟨⟨Z804,(R (R (R Z5083 u26 26) u84 84) u90 90),Z804,Z804⟩,⟨Z1765,(R Z5607 u127 127),Z1765,Z1765⟩,⟨Z2659,Z6712,Z2659,Z2659⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z809,(R Z5095 u84 84),Z809,Z809⟩,⟨(R Z1791 u43 43),(R Z5613 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2664,Z6888,Z2664,Z2664⟩⟩,⟨⟨Z288,Z4328,Z288,Z288⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5234 u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u110 110),(R Z5788 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2950 121),Z7077,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4797 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1248 57),(R (R Z5350 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6188,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3321,Z7456,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨Z1606,(R Z5453 u127 127),Z1606,Z1606⟩,⟨(R u46 Z2458 46),Z6444,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5144 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1848 68),Z5665,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2683 56),Z6916,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4408 u93 93) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z5270,Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R Z5853 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7157,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4907 u84 84) u93 93),Z493,Z493⟩,⟨Z1378,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6256 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3384,Z7555,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z5011 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R Z5493 u127 127),Z1653,Z1653⟩,⟨(R u57 Z2518 57),Z6508,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨Z1871,(R Z5713 u117 117),Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6972 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4624,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5302 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,Z6060,Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7243,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z575,(R Z4933 u117 117),Z575,Z575⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2306,Z6320,Z2306,Z2306⟩,⟨Z3446,(R Z7650 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R Z5041 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5530 u93 93),Z1712,Z1712⟩,⟨Z2605,(R Z6568 u28 28),Z2605,Z2605⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,Z5212,Z977,Z977⟩,⟨Z1925,Z5762,Z1925,Z1925⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7021,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),Z7298,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z602,Z4958,Z602,Z602⟩,⟨Z1553,(R Z5423 u93 93),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6380,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3519,Z7802,Z3519,Z3519⟩⟩,⟨⟨Z785,(R Z5071 u84 84),Z785,Z785⟩,⟨Z1752,(R (R Z5571 u93 93) u127 127),Z1752,Z1752⟩,⟨Z2644,Z6652,Z2644,Z2644⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5120 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),(R Z5631 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2670,Z6892,Z2670,Z2670⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨Z1077,Z5241,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z7097 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z470,Z4838,Z470,Z470⟩,⟨Z1341,(R (R Z5355 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6208,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,Z7473,Z3326,Z3326⟩⟩,⟨⟨Z679,Z4991,Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5459,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2486 108),Z6460,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z877,(R Z5151 u84 84),Z877,Z877⟩,⟨(R u108 Z1852 108),Z5685,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2694,Z6923,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R Z4465 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R (R Z5865 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z7172,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4913 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,(R (R Z5375 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u108 Z2282 108),Z6272,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3390,(R Z7588 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z5016,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,(R Z5508 u127 127),Z1657,Z1657⟩,⟨(R u121 Z2547 121),Z6526,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R (R Z5193 u26 26) u90 90),Z942,Z942⟩,⟨Z1893,Z5727,Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R Z6982 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4649,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1165 71),(R Z5312 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6076,Z2071,Z2071⟩,⟨(R u108 Z3103 108),(R Z7250 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4941 u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1445 u84 84),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2342 u110 110),Z6340,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3470,Z7725,Z3470,Z3470⟩⟩,⟨⟨Z764,(R Z5050 u127 127),Z764,Z764⟩,⟨Z1726,(R Z5537 u93 93),Z1726,Z1726⟩,⟨Z2611,Z6584,Z2611,Z2611⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z996 u4 4) u28 28),Z5217,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u46 Z1933 46),(R Z5767 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u56 Z2884 56),Z7037,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4768 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1200 56),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7401 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4966 u93 93),Z621,Z621⟩,⟨Z1563,(R Z5429 u93 93),Z1563,Z1563⟩,⟨Z2404,Z6394,Z2404,Z2404⟩,Z3534⟩,⟨⟨Z795,(R (R (R Z5075 u26 26) u84 84) u90 90),Z795,Z795⟩,⟨Z1757,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1757,Z1757⟩,⟨Z2649,Z6672,Z2649,Z2649⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5128 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5646 u127 127),Z1818,Z1818⟩,⟨Z2674,Z6896,Z2674,Z2674⟩⟩,⟨⟨Z296,(R Z4369 u93 93),Z296,Z296⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5257 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z7127,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z481,(R Z4879 u117 117),Z481,Z481⟩,⟨Z1368,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6226,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3339,Z7489,Z3339,Z3339⟩⟩,⟨⟨(R Z700 u110 110),(R Z5001 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,Z5467,Z1640,Z1640⟩,⟨(R u108 Z2497 108),Z6476,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u68 Z1857 68),Z5696,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6944,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4525,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5288 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6032,Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z7200,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4920 u84 84) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1390,(R (R Z5380 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u108 Z2286 108),Z6292,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3424,(R Z7592 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z5029,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5514 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩,Z3670⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R Z4188 u84 84) u127 127),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z961,(R (R Z5197 u26 26) u90 90),Z961,Z961⟩,⟨Z1899,Z5733,Z1899,Z1899⟩,⟨(R u56 Z2827 56),(R Z6993 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4704,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),Z6100,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7271,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4946 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5410 u26 26) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z6356,Z2347,Z2347⟩,⟨Z3498,(R Z7742 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z774,(R (R Z5059 u84 84) u93 93),Z774,Z774⟩,⟨Z1739,(R Z5544 u93 93),Z1739,Z1739⟩,⟨Z2620,Z6608,Z2620,Z2620⟩,Z3780⟩⟩,⟨⟨⟨Z259,(R (R Z4292 u26 26) u90 90),Z259,Z259⟩,⟨Z1030,(R Z5223 u93 93),Z1030,Z1030⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7056,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4787 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R (R Z5340 u26 26) u90 90),Z1210,Z1210⟩,⟨(R u108 Z2166 108),Z6162,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3302 126),Z7433,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,(R Z4972 u93 93),Z632,Z632⟩,⟨Z1584,Z5435,Z1584,Z1584⟩,⟨(R Z2427 u43 43),(R Z6410 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3548⟩,⟨⟨Z799,(R (R (R Z5080 u26 26) u84 84) u90 90),Z799,Z799⟩,⟨Z1761,Z5600,Z1761,Z1761⟩,⟨Z2656,Z6688,Z2656,Z2656⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4060 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z5656,Z1830,Z1830⟩,⟨(R u56 Z2679 56),Z6901,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4392 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5843 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z7135 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4900 u117 117) u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1373,(R (R Z5365 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6240,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3375,Z7510,Z3375,Z3375⟩⟩,⟨⟨(R Z704 u110 110),Z5006,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1649,Z5483,Z1649,Z1649⟩,⟨(R Z2504 u110 110),Z6492,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1861 108),Z5709,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2732,Z6959,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4560,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1143 7),(R Z5297 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),Z6046,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,Z4926,Z546,Z546⟩,⟨Z1426,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1426,Z1426⟩,⟨Z2295,Z6308,Z2295,Z2295⟩,⟨Z3430,(R Z7633 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z6552 u28 28),Z2589,Z2589⟩,Z3692⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z4224,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5203 u26 26) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1921 u117 117),Z5741,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2833 56),(R Z6999 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4733 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5325 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6116,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),Z7290,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨(R u126 Z1541 126),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6368,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z7757 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z779,(R Z5065 u84 84),Z779,Z779⟩,⟨Z1744,(R Z5561 u93 93),Z1744,Z1744⟩,⟨Z2635,Z6636,Z2635,Z2635⟩,Z3803⟩⟩,⟨⟨⟨Z270,(R (R Z4308 u26 26) u90 90),Z270,Z270⟩,⟨Z1044,(R Z5228 u93 93),Z1044,Z1044⟩,⟨Z1962,(R Z5778 u127 127),Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R Z7072 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4792 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5345 u26 26) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6172,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3317,(R Z7445 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),Z4980,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5442 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u107 Z2440 107),Z6424,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3594⟩,⟨⟨Z805,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z805,Z805⟩,⟨(R Z1787 u43 43),Z5609,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2660,Z6884,Z2660,Z2660⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29945 ok29945)
