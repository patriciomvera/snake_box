import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s41968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 8191237162221244547104) (lf 90117)) (node (lf 53330676293657) (lf 1117004867103031372) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027619828400288) (lf 100062672109620) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 106993846205060452603936802) (lf 1103486372645683226) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 79791760605869320014209030) (lf 3375461) (lf 891809490222497840) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 1026904284635398168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 8412697182392592056374) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 1103503967247908926) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187981) (lf 900803497686532120) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 864785690750451752) (lf 7449600047) (lf 7449600047)) (node (lf 1008919579920498832) (lf 9371954905720602493000) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349911) (lf 136348502523956) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 1144040757645852712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 16443179131) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 76972793987084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 3350935) (lf 101166076461092) (lf 1138823)) (node (lf 15101075617) (lf 1144034160575987723) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 109958276907060) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 1103475378200330276) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1269899) (lf 3506539) (lf 111063023157322) (lf 1269899)) (node (lf 57727112241161) (lf 918817891967991832) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 1116992771199942710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833839) (lf 134706147213416) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 100064618266664) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681310224) (lf 126450682724392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241689621) (lf 8412724216084984234060) (lf 6241689621) (lf 6241689621)) (node (lf 206716307046488) (lf 8781541966586139164680) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302683) (lf 1116992771199516679) (lf 1302683) (lf 1302683)) (node (lf 12752142506) (lf 7527091331768779194412) (lf 12752142506) (lf 12752142506)) (node (lf 53332690034719) (lf 134699301928968) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 792714905257377812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 909828290939273254) (lf 1409392645)) (node (lf 12013838499) (lf 1035953265466703883) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 1035951066443415604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 1103486373450989606) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3424633) (lf 999906875724726340) (lf 253969)) (node (lf 11611234467) (lf 9371810764144247308312) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 2105521) (lf 7231799291609604079624) (lf 2105521) (lf 2105521))) (node (node (lf 10256524826167014998022) (lf 136347495235595) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388643) (lf 918844280247222312) (lf 12282388643) (lf 12282388643)) (node (lf 135254024700054) (lf 9150593986731289870426) (lf 135254024700054) (lf 135254024700054)) (node (lf 2089087) (lf 7305577262904345001996) (lf 2089087) (lf 2089087))) (node (node (lf 14832377997) (lf 1116998268757737483) (lf 14832377997) (lf 14832377997)) (node (lf 12953575583) (lf 8043699245025388494892) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862863) (lf 134699570364428) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162395) (lf 720658409657204758) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3391835) (lf 882806693443436586) (lf 1105927)) (node (lf 55528894341157) (lf 1144040757645852683) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 7527172402059630149686) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 1103486374122078256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 3408255) (lf 130849266532440) (lf 1433735)) (node (lf 97318390243469) (lf 9150566928849641881624) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214409) (lf 8265060189303468556360) (lf 13893214409) (lf 13893214409)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 1144008872681259052) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 1026940568519524392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067257) (lf 855785093665898508) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 1117002666804314119) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 9371954890327439704108) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323098144) (lf 134700107366420) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309863) (lf 8781559988681230073878) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 6494001601647080685604) (lf 155659)) (node (lf 87046201075363972919787536) (lf 1026940568519524363) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6644342851) (lf 981890277923356724) (lf 6644342851) (lf 6644342851)) (node (lf 15504007363) (lf 1103473178908606496) (lf 15504007363) (lf 15504007363))) (node (node (lf 110511187435657) (lf 3506533) (lf 909831590682116158) (lf 110511187435657)) (node (lf 127005875298467) (lf 1143997876691861528) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 9371927874227233570870) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176133265261412394) (lf 134703328460868) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11879587985) (lf 1026904286984699928) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1026915279751708712) (lf 16040468655) (lf 16040468655)) (node (lf 679955) (lf 9371972920119112007752) (lf 679955) (lf 679955)) (node (lf 2040055) (lf 101164197281800) (lf 2040055) (lf 2040055))) (node (node (lf 101715094446217) (lf 864791193073483830) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184567) (lf 819749693805723692) (lf 136902151184567) (lf 136902151184567)) (node (lf 794717) (lf 1103464381204840456) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3506497) (lf 909817290588504100) (lf 1204363)) (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1008918473160097844) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370116) (lf 1103489671851704356) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 42334217707533) (lf 3285391) (lf 12348883032) (lf 42334217707533)) (node (lf 57727649128457) (lf 1035911484024455192) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601153092) (lf 8265042170506912530496) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438291503) (lf 6272523563778688778248) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 105562444922920) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 900819985864507432) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531274456344330260) (lf 9371954907919625748556) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 136905708437688) (lf 1071931485487562760) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1794203) (lf 1144014369366392839) (lf 1794203) (lf 1794203)) (node (lf 104465551409306) (lf 819749697295401004) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451359) (lf 1103463281961631756) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 8191237155624174780436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1071957877524906022) (lf 4630683653)) (node (lf 15235080355) (lf 125353654567012) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878649892996) (lf 125351439925300) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143526567) (lf 1103503965637296166) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3539321) (lf 909835983359918150) (lf 647199)) (node (lf 26941055131685) (lf 8412616101106624823320) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8486511185782886891584) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 6125012661583527231496) (lf 974931) (lf 974931))) (node (node (lf 87421443301523) (lf 94561490010119) (lf 87421443301523) (lf 87421443301523)) (node (lf 29140480991253) (lf 1035937872303685672) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 9150612001129799385178) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529086) (lf 666609717644263436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120957017735308) (lf 981894678989979720) (lf 120957017735308) (lf 120957017735308)) (node (lf 140200686117047) (lf 918828889097732140) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 1103464382010146836) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 7453232285785140805654) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3539291) (lf 855777393594843178) (lf 581639)) (node (lf 125905692565637) (lf 136348770959466) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 8486403093894271664182) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500754985) (lf 1103503966308384816) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (node (lf 95119165653132) (lf 1008889886529028120) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695945) (lf 9150503904843137646664) (lf 1695945) (lf 1695945)) (node (lf 1859795) (lf 7453232278088559411208) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 119855827861556) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 1144034160575987752) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357895706) (lf 9372063005305799114848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 101164465848332) (lf 2105593) (lf 2105593))) (node (node (lf 12819112095) (lf 1144024265575612488) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 9371972904725949218860) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 1103475377260806166) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522857) (lf 765696604954247194) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 7453250307880231714852) (lf 548883)) (node (lf 106113677910169) (lf 1035947770391609434) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 105560230330420) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520133) (lf 1103486373048336416) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 900803497552822404) (lf 3457383) (lf 909834889216999492) (lf 900803497552822404)) (node (lf 1035927981061849222) (lf 8264916047727113371672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 134703462678598) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675923) (lf 1116976279532273688) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 1144008871808172072) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1117002666804592712) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 855758701897170952) (lf 17114783927) (lf 17114783927))) (node (node (lf 828750302635278484) (lf 918834384642424839) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136352328261814) (lf 981879282806980652) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 1103473177297993736) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 720657310145576980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1071946878650482724) (lf 1597587)) (node (lf 6644080675) (lf 123154631311456) (lf 6644080675) (lf 6644080675)) (node (lf 6778560517) (lf 1144026463994478644) (lf 6778560517) (lf 6778560517)) (node (lf 1892455) (lf 90168208588836) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3359091) (lf 882809986475393086) (lf 9887797121270128132100)) (node (lf 1400875) (lf 7379517368183718068248) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 9371846814931498893376) (lf 13758980293) (lf 13758980293)) (node (lf 17114718439) (lf 630578720528236552) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556974613) (lf 119856096297000) (lf 3556974613) (lf 3556974613)) (node (lf 864788446912544912) (lf 1116992771199516712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161600663) (lf 9150621000632472748108) (lf 14161600663) (lf 14161600663)) (node (lf 1007707) (lf 5903624713299868942348) (lf 1007707) (lf 1007707))) (node (node (lf 10805797013) (lf 1008911878707740736) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956063) (lf 8412580083304722071596) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357382577569822) (lf 1103472078054785036) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162391) (lf 8781541973183208931348) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 891803991590617126) (lf 11074084997)) (node (lf 1351717) (lf 1144039658134208523) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 1117019159478976564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 1103478677137915946) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3391869) (lf 1071965570348023878) (lf 1187975)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827023) (lf 1026926275271098432) (lf 1827023) (lf 1827023)) (node (lf 1007667) (lf 6125057697579801018376) (lf 1007667) (lf 1007667))) (node (node (lf 10671562903) (lf 1035922479140667403) (lf 10671562903) (lf 10671562903)) (node (lf 169328347742228) (lf 981896874993221672) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120901657) (lf 1117012562409242714) (lf 8120901657) (lf 8120901657)) (node (lf 141304358887615) (lf 738667310608580620) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846491) (lf 1008916274136809483) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 8412697176895033917484) (lf 12819292319) (lf 12819292319)) (node (lf 9371954918371161129118) (lf 1103473178103300116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244321) (lf 101165136936982) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3318163) (lf 909820590197129258) (lf 1630343)) (node (lf 125355399856260) (lf 774702701744554008) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 8043699250522946633782) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139051561) (lf 134703329247300) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2214731789) (lf 83572212170776) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1026904285038542872) (lf 3288719399) (lf 3288719399)) (node (lf 13758963857) (lf 8486484168583169130568) (lf 13758963857) (lf 13758963857)) (node (lf 2040053) (lf 8781397851398063046664) (lf 2040053) (lf 2040053))) (node (node (lf 48929945329673) (lf 125353386082356) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 1117015860944044072) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 1144039658134257764) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105537) (lf 8191237151226128269324) (lf 2105537) (lf 2105537))) (node (node (lf 14966579355) (lf 1026932871938015243) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1144008871808679980) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 1103489670912180246) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 891797394520850458) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 792723700276658212) (lf 1138821)) (node (lf 12953329817) (lf 1117012563415990362) (lf 12953329817) (lf 12953329817)) (node (lf 15235342531) (lf 981894675969933364) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1103503965234642976) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 221195) (lf 3359083) (lf 1071964475802632260) (lf 221195)) (node (lf 22542605918217) (lf 9371720692151699734552) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 9371972910223507357750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 134703731245130) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 1143997876691730443) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 112155286732840) (lf 35737416622125) (lf 35737416622125)) (node (lf 5570600981) (lf 8412697194487219961932) (lf 5570600981) (lf 5570600981)) (node (lf 2039929) (lf 7453376393276635529224) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1035927976698888203) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 94565113954348) (lf 12819259563) (lf 12819259563)) (node (lf 1810637) (lf 1103486371437723656) (lf 1810637) (lf 1810637)) (node (lf 3326217) (lf 7305658332095684329492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3260743) (lf 792724800862027814) (lf 872488965)) (node (lf 6644129827) (lf 1117015862219309152) (lf 6644129827) (lf 6644129827)) (node (lf 125907840344261) (lf 119853881704500) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 1103478676869480486) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988677) (lf 3162487) (lf 891820484265033796) (lf 11610988677)) (node (lf 10994736874783114616842) (lf 8043645190834743672856) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13758931085) (lf 9150503900445091135552) (lf 13758931085) (lf 13758931085)) (node (lf 17114718383) (lf 666607517547266056) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268876933) (lf 126452897726504) (lf 10268876933) (lf 10268876933)) (node (lf 3557187603) (lf 1008911876090232872) (lf 3557187603) (lf 3557187603)) (node (lf 16577519767) (lf 9372062994310682837068) (lf 16577519767) (lf 16577519767)) (node (lf 2105589) (lf 6493920523659648335884) (lf 2105589) (lf 2105589))) (node (node (lf 14832328853) (lf 1035933474257109003) (lf 14832328853) (lf 14832328853)) (node (lf 96114251527134608588390430) (lf 8412616112101741101100) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 1103486371706159116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 999880488116797460) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 8781559997477323096102) (lf 13221601413)) (node (lf 29140078370853) (lf 1117019159478976519) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 1144050653250650164) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 93466743472170) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 3506557) (lf 111057654448202) (lf 1302667)) (node (lf 11068532859376786243596) (lf 9150503878454858579992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 9371981922920320254016) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 7305649318299359805448) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12282159251) (lf 94567328989228) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 112157300195368) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1026943867457142880) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153061708850118846) (lf 828755799320117260) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2080595991) (lf 1026930675532202056) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833775) (lf 8412724198492798189612) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457348696) (lf 1103486372243030036) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 8191246163922941165590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 101166881636400) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 900803493189976088) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259970569) (lf 918834386655871030) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 134705074077790) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3288604689) (lf 83572212269080) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1116976278525526040) (lf 4228243499) (lf 4228243499)) (node (lf 1843401) (lf 8412724213885960978504) (lf 1843401) (lf 1843401)) (node (lf 8121147495) (lf 828759097586614280) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 7113965575) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 1117018059967332392) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 9372063008604333998182) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 891789699013197836) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 112157300195339) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 981884780365135924) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806307) (lf 1103469879971020826) (lf 6778806307) (lf 6778806307)) (node (lf 3440941) (lf 747685504979615776) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 891800693055733792) (lf 155653)) (node (lf 53330676293649) (lf 1144026463994478603) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 1116992771199516724) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1103492969715548186) (lf 15504023779) (lf 15504023779))) (node (node (lf 84122371432581) (lf 3391845) (lf 909823887658270768) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 1035911484024356888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 8486484158687564480566) (lf 13490495625) (lf 13490495625)) (node (lf 58830516477995) (lf 134702925938750) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715081) (lf 918817895927611416) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 900814488306286632) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 13798732086666477748278) (lf 882806691161735176) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 101715094462601) (lf 136347495333899) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 136347495776296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 134703328747588) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3375425) (lf 855774095059959844) (lf 1204359)) (node (lf 106113677861009) (lf 1144034161448697946) (lf 106113677861009) (lf 106113677861009)) (node (lf 5167947843) (lf 1117002666804314164) (lf 5167947843) (lf 5167947843)) (node (lf 13134568224772871192612) (lf 1103478676735262756) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1400971) (lf 3162479) (lf 999910180299456586) (lf 1400971)) (node (lf 26940786647049) (lf 981868287690702872) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1144014369366818870) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 5460866824533992112136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403111059) (lf 100064886702120) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 7113965608) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531274456747098180) (lf 8486511192379956658252) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 140754200477940) (lf 909801897425715208) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698143899) (lf 1116992772206690358) (lf 14698143899) (lf 14698143899)) (node (lf 12752142490) (lf 8043600165833586163756) (lf 12752142490) (lf 12752142490)) (node (lf 69825498701903) (lf 1103503963624030216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 891813891221798932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 101166210547750) (lf 2483134469)) (node (lf 15235063971) (lf 125351439925255) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 123152416636980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108202919607636519910162470) (lf 1103489671985922086) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 385041) (lf 3449251) (lf 107759119564868) (lf 385041)) (node (lf 11745452195) (lf 7527172385566955733016) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 9150566950839874437184) (lf 6375989323) (lf 6375989323)) (node (lf 17181819056) (lf 7453160220494521352200) (lf 17181819056) (lf 17181819056))) (node (node (lf 10256632912558071889926) (lf 136348770959400) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 981894675969933352) (lf 12282388627) (lf 12282388627)) (node (lf 135254830006422) (lf 9371954915616207143002) (lf 135254830006422) (lf 135254830006422)) (node (lf 69826975227999) (lf 7453151215494289850380) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14832279693) (lf 1116998270033264704) (lf 14832279693) (lf 14832279693)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 1103503963892465676) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 7305649325995941199894) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3440987) (lf 101166478983210) (lf 73735)) (node (lf 88253503491431971867082756) (lf 136347495776263) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 8043681236124437119030) (lf 15503843527) (lf 15503843527)) (node (lf 57731273498697) (lf 1103489672657010736) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (node (lf 96768634470564) (lf 9371927857734559154200) (lf 96768634470564) (lf 96768634470564)) (node (lf 15101190349) (lf 8412634141893413404744) (lf 15101190349) (lf 15101190349)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 100064618266676) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 1035947767908483112) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 50033349713947) (lf 9371981940512506298464) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105599) (lf 891813890684928012) (lf 2105599) (lf 2105599))) (node (node (lf 6375858207) (lf 1117002667811340360) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 8486529189186280128556) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 1103469879702585366) (lf 15101321437) (lf 15101321437)) (node (lf 3326247) (lf 82470352125974) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 828753601907441700) (lf 286731)) (node (lf 10805829785) (lf 1026940571136852058) (lf 10805829785) (lf 10805829785)) (node (lf 5033746499) (lf 1008911876090232884) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103475377931894816) (lf 15504007331) (lf 15504007331))) (node (node (lf 684626317392527492) (lf 3539301) (lf 104465953390654) (lf 684626317392527492)) (node (lf 127005875364007) (lf 774702702281457688) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 8412724203990356328502) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 1103503967650562116) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1319057) (lf 1035911486239457304) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 1035922479140667432) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 1035937872572366920) (lf 1794259) (lf 1794259)) (node (lf 16712130743) (lf 999900281473581064) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349897) (lf 900819985864507399) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 864785690750517292) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321741) (lf 1103466580228128776) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 8781325800401094754324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3522881) (lf 999889283538681892) (lf 1335435)) (node (lf 2617548835) (lf 1035951066443415563) (lf 2617548835) (lf 2617548835)) (node (lf 6778593349) (lf 1026932871938015284) (lf 6778593349) (lf 6778593349)) (node (lf 134155788370084) (lf 1103490771363348516) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 130854232637528) (lf 9887652990688889487364)) (node (lf 10920688686960707141640) (lf 83569997676568) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12249124504285601153036) (lf 8412616123096857378880) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503516619794991923246) (lf 6493884492663606050824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7748434236364146507923) (lf 109960223064104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 981884780365135912) (lf 12953460909) (lf 12953460909)) (node (lf 1531274456746983444) (lf 1026932872340865100) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 140754200461496) (lf 1071931485487693832) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10671579283) (lf 900825487650652224) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 1103464381473275916) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 882786897804951572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 855775194571587622) (lf 4630814725)) (node (lf 12013887651) (lf 1117018060974129252) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1117018059967332404) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 134701315325990) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3187075) (lf 8781560015069509140550) (lf 647215)) (node (lf 26941055131661) (lf 8486403077401597247512) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1008911876761583680) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7305604282303086018568) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 94561490010123) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 109958276907048) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288921) (lf 9371972930014716657754) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 8781316788803793485836) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120956615032972) (lf 981894679258415176) (lf 120956615032972) (lf 120956615032972)) (node (lf 140200686117039) (lf 9150503889449974857772) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 1103466581033435156) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 7305676347593705472022) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3162463) (lf 882798991359115306) (lf 1122439)) (node (lf 94569074278532) (lf 139646433312779) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 900819988146356278) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 134701986414640) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7600842271574581133446) (lf 83571943604235) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634421388) (lf 9150593950447406153752) (lf 96768634421388) (lf 96768634421388)) (node (lf 1843407) (lf 9371864833728054919240) (lf 1843407) (lf 1843407)) (node (lf 1859763) (lf 747672310840082440) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 119856096297012) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 1026943867054456872) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 9150621013826612281444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018081) (lf 7231979437793722482700) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966595743) (lf 1144024264971190283) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 1035922479409578028) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304993) (lf 1103478675795738646) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 882806692369694746) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 765702102512386084) (lf 548899)) (node (lf 123705863954585) (lf 119853881704459) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 1116998268757737524) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520101) (lf 1103489671583268896) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 900803498022609030) (lf 3211625) (lf 107764488273988) (lf 900803498022609030)) (node (lf 1035927981531652230) (lf 8412490000317058220056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 9371954895824997842998) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 134703462809670) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812111379) (lf 1116976278524854283) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 100059182432296) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1144024264971468872) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 7305793433487435923464) (lf 2023655) (lf 2023655))) (node (node (lf 828746454143238280) (lf 918834384642424843) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136351858475160) (lf 1008900880973856812) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810651) (lf 1103475376321282056) (lf 1810651) (lf 1810651)) (node (lf 3227913) (lf 738671708655091732) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3162439) (lf 828755801064947750) (lf 1597603)) (node (lf 2886000675) (lf 1117015860944044039) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1008926169741606964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273482311) (lf 134701181108260) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11611021453) (lf 3391859) (lf 909831584239665214) (lf 11611021453)) (node (lf 58826892337187) (lf 8264961083723387158552) (lf 58826892337187) (lf 58826892337187)) (node (lf 14832738507) (lf 8043699256020504772672) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 6124985639985762959368) (lf 16040911055) (lf 16040911055))) (node (node (lf 3556941829) (lf 123154362794024) (lf 3556941829) (lf 3556941829)) (node (lf 1466419) (lf 1144014369366392872) (lf 1466419) (lf 1466419)) (node (lf 16577716423) (lf 9371981929517390020684) (lf 16577716423) (lf 16577716423)) (node (lf 1007725) (lf 6051198665889813790732) (lf 1007725) (lf 1007725))) (node (node (lf 10805797005) (lf 1008911876090232843) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672815) (lf 9150449846254446313516) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 1103475376589717516) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 909808494495481876) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 891803992664358950) (lf 13221568645)) (node (lf 29139809902627) (lf 126452897759334) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736546106405347334) (lf 1144040757645852724) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805189808295) (lf 134702523826218) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3416479) (lf 999907975907491910) (lf 1302673)) (node (lf 11068262641749675245580) (lf 8265060162915189489688) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1958095) (lf 9150611986836148224064) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 6272631650169745866760) (lf 811091) (lf 811091))) (node (node (lf 12282175639) (lf 1035922481624170540) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1144034160576118874) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310257855) (lf 828753600296828940) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846487) (lf 1008916277022687304) (lf 2214846487) (lf 2214846487)) (node (lf 17114325175) (lf 981879283881033772) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1103475377126588436) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7305793441184017317910) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3342687) (lf 93465468403754) (lf 1122313)) (node (lf 1026915284114751620) (lf 83566373699608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 134703463465030) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473613) (lf 774702708119928856) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 9150611964845915668504) (lf 4228259887) (lf 4228259887)) (node (lf 1843405) (lf 981894677043822664) (lf 1843405) (lf 1843405)) (node (lf 2007269) (lf 6494019600652427411464) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233353) (lf 125353654517812) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841255) (lf 1144037459110920232) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 9372063007504822370404) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 8781532961585907662860) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095703) (lf 1026932874555457612) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744801) (lf 9372062976718496792620) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 1103490770423824406) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 909811793030365210) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 792723701350400036) (lf 1204357)) (node (lf 15100813465) (lf 1117012562409111563) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 1008916274136809524) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 134700912672800) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 352267) (lf 3391851) (lf 108863999901766) (lf 352267)) (node (lf 57727112241189) (lf 819738698689445912) (lf 57727112241189) (lf 57727112241189)) (node (lf 927853687049044106) (lf 1035927976967716918) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 134705073340504) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 94560953106443) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605737) (lf 119852807651368) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241853509) (lf 981896876067078220) (lf 6241853509) (lf 6241853509)) (node (lf 1693419988264484952) (lf 891787498916200456) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1270031589404983306) (lf 1035927979182309430) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819259547) (lf 1116987273641361452) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 1103489669972656136) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 747678908983590932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 855785095410728998) (lf 1409359877)) (node (lf 87650737709102135901454371) (lf 1144037459110920199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125907571875973) (lf 1117012562409111604) (lf 125907571875973) (lf 125907571875973)) (node (lf 65428391780423) (lf 792724802137096230) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 13758472325) (lf 3252619) (lf 891820485338775620) (lf 13758472325)) (node (lf 10994736873683535806474) (lf 8265006119719660945432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14832738445) (lf 9371864829330008408128) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712428351662) (lf 666607518621007880) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83572884127876) (lf 126453166161960) (lf 83572884127876) (lf 83572884127876)) (node (lf 3691405347) (lf 1026926274868150312) (lf 3691405347) (lf 3691405347)) (node (lf 135254830104774) (lf 8412724223781565628506) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105565) (lf 828743704692031500) (lf 2105565) (lf 2105565))) (node (node (lf 14832328845) (lf 1035933476740448320) (lf 14832328845) (lf 14832328845)) (node (lf 11732696719070564040734) (lf 900814490588217388) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321423) (lf 1103489670241091596) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 1071938082557460500) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 91266445148198) (lf 11074183301)) (node (lf 55528357437477) (lf 1117019160485757030) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 1108012517094375590) (lf 134701583761450) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 3539325) (lf 1071967769371279434) (lf 1433739)) (node (lf 97318390292645) (lf 9371864807339775852568) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1116998268758081600) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 738665112659066888) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 1116987274648551468) (lf 12282224791) (lf 12282224791)) (node (lf 11437260579116744491030) (lf 1117004865827602472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 765688908372852748) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112411) (lf 1035937874518523976) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833759) (lf 8486511174787770613804) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517664) (lf 1103489670777962516) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 891795196571336726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 999900284157935664) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 918817891967893528) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 9150503894947532996662) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 16443179112) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 9731940489) (lf 819738704125280280) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1143997876692402200) (lf 7449468971) (lf 7449468971)) (node (lf 15101141137) (lf 8486511190180933402696) (lf 15101141137) (lf 15101141137)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 9060565044) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 1144039658134208552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253801626) (lf 1144050653250650218) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 112159515033676) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 1008906378532012084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181492323) (lf 1103473178505953306) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 765699903489130528) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 891800694129475616) (lf 286725)) (node (lf 10625612834976808763408) (lf 1008926172358901850) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4765294659) (lf 1144014369366392884) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1071941381964808218) (lf 15369789635) (lf 15369789635))) (node (node (lf 110510650499205) (lf 3424613) (lf 96764003287088) (lf 110510650499205)) (node (lf 88859811120685952419553286) (lf 83569997578264) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514207752328) (lf 981884781439172662) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261609034) (lf 1071961173174108222) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11879456905) (lf 981868290710913048) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 918828887084204072) (lf 11879702695) (lf 11879702695)) (node (lf 745555) (lf 1026930673317609544) (lf 745555) (lf 745555)) (node (lf 17114800375) (lf 891813890416492552) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954912905) (lf 136348770959412) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 139646433312808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761947) (lf 1103458883646619656) (lf 761947) (lf 761947)) (node (lf 3416479) (lf 7010438369321756573716) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3408193) (lf 882795693897973796) (lf 1335431)) (node (lf 123708011454617) (lf 1026943869403299936) (lf 123708011454617) (lf 123708011454617)) (node (lf 6778560579) (lf 1144024264971190324) (lf 6778560579) (lf 6778560579)) (node (lf 13134568226422339960868) (lf 134702523777060) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 1663115) (lf 3211631) (lf 111063023288394) (lf 1663115)) (node (lf 57727649128485) (lf 1008889885857579032) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324271) (lf 5534653800828964536328) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 105562176487464) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 136347495333928) (lf 11879702701) (lf 11879702701)) (node (lf 1531274456747098132) (lf 1008918473831350348) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1153058410315284664) (lf 999873890375893000) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269907) (lf 1116992771199516683) (lf 1269907) (lf 1269907)) (node (lf 12752076954) (lf 8264961094718503436332) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701855) (lf 134699302060040) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 101165002588180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 999900283486847014) (lf 4630618117)) (node (lf 11476983971) (lf 125353386131556) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1117015860944044084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118569510) (lf 1103490771497566246) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647185) (lf 3473785) (lf 1071964470836396100) (lf 647185)) (node (lf 783720904639398026) (lf 8043681219631762702360) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9371927879724791709760) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 675614716802023432) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856673923078) (lf 139646432772107) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1466531) (lf 1008916274136809512) (lf 1466531) (lf 1466531)) (node (lf 1108007568218308758) (lf 8486529214475047567450) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 69826438225983) (lf 666609716570521612) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87971266199692) (lf 1144019867529101376) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691372719) (lf 8412634126500250615852) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 134699570495500) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3473755) (lf 999900283755282474) (lf 188423)) (node (lf 88255274414891845003001860) (lf 136348502524010) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 8265042165009354391606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 134701986283568) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 8412724187497681911832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695949) (lf 8486421118188385828936) (lf 1695949) (lf 1695949)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 105557411659787) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 119853881704488) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1117015860944126048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067233) (lf 101164465717260) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805829787) (lf 1117002666804314123) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 1026915280154820652) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 1103472078725873686) (lf 17248821471) (lf 17248821471)) (node (lf 3408169) (lf 828753601236353050) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 747687705076613156) (lf 548875)) (node (lf 12953329823) (lf 1035947770123173978) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 1026926274868150324) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1103478676466827296) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3359079) (lf 104465953521726) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 7379472332187444281368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 8486511180285328752694) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176132714901618730) (lf 134703328591940) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1450129) (lf 83571944275992) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 94565113888808) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 9150620998433449492552) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 101164197412872) (lf 17114783975) (lf 17114783975))) (node (node (lf 6789122479188201341064) (lf 900819990092513334) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184537) (lf 900814488306352172) (lf 136902151184537) (lf 136902151184537)) (node (lf 761933) (lf 1103469878763061256) (lf 761933) (lf 761933)) (node (lf 3383707) (lf 828750302298767380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3547567) (lf 90166933520420) (lf 1597579)) (node (lf 2885984291) (lf 123154362876000) (lf 2885984291) (lf 2885984291)) (node (lf 6778626117) (lf 112157300195380) (lf 6778626117) (lf 6778626117)) (node (lf 1099004218327990436) (lf 1103492970386636836) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887797105876965343236) (lf 3342703) (lf 122058139566174) (lf 9887797105876965343236)) (node (lf 10920940892388331929636) (lf 1116976278525083672) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939107644646129676) (lf 900825485704495168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538449985582) (lf 828739306377019400) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1220629) (lf 109960491499560) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1008906378532012072) (lf 11879686289) (lf 11879686289)) (node (lf 14967005383) (lf 9150611993433217990732) (lf 14967005383) (lf 14967005383)) (node (lf 1040507) (lf 5534689831825006821388) (lf 1040507) (lf 1040507))) (node (node (lf 14698143899) (lf 918839886160166976) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 9371765739143089799212) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932669026334) (lf 1103466580496564236) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3195157) (lf 891794095985967124) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 15235113123) (lf 1117018059967332363) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 1144039658134208564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726941383) (lf 1103512761730449446) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 999907975236354118) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 900803495471939608) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 9150593972437638709312) (lf 1695947) (lf 1695947)) (node (lf 1007715) (lf 828750301493461000) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 1008900883591462956) (lf 10268893331) (lf 10268893331)) (node (lf 169328347856916) (lf 1117002666804314152) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120901705) (lf 9150621008329054142554) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544365527102) (lf 7305586270103599759372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120957017686156) (lf 1008916274136809479) (lf 120957017686156) (lf 120957017686156)) (node (lf 140200686117023) (lf 9371864818334892130348) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 1103469879568367636) (lf 17114587343) (lf 17114587343)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3244383) (lf 891806190613872682) (lf 1237127)) (node (lf 125355869642914) (lf 1144050653250650123) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1071953476592713776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 126452897726475) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 9371954879332323426328) (lf 1433647) (lf 1433647)) (node (lf 15101173961) (lf 8265123239698251857992) (lf 15101173961) (lf 15101173961)) (node (lf 1728691) (lf 8191102041038283653128) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 123154362794036) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505339063) (lf 1035951066443415592) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825607806998102042) (lf 9371981942711529554020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018049) (lf 7305793435686459179020) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579287) (lf 981896878281670732) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 9150620983040286703660) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821409) (lf 134702523662358) (lf 17248821409) (lf 17248821409)) (node (lf 3195179) (lf 999900282681540634) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 828759099465662500) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 119856096428122) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 1144019866924613684) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971973) (lf 1103492970118201376) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1138699) (lf 3309929) (lf 999906881764573252) (lf 1138699)) (node (lf 8486322024707295297670) (lf 774702705905336344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 1026920777712959542) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 1103512763877933126) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 1116976279800709144) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 105557411659816) (lf 16040583343) (lf 16040583343)) (node (lf 5973368853) (lf 9372062992111659581512) (lf 5973368853) (lf 5973368853)) (node (lf 16577781943) (lf 882780299661443080) (lf 16577781943) (lf 16577781943))) (node (node (lf 828750302635278472) (lf 1008906381149601846) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1116998273120780440) (lf 1026915279751774252) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305037) (lf 1103478674856214536) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 6494001592850987663380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 1117015861950873696) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 1026940568519524404) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1103512761596231716) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13758505101) (lf 3424627) (lf 104460584681534) (lf 13758505101)) (node (lf 10994466657705893576714) (lf 9150404799263056248856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980237) (lf 8412634137495366893632) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 6493920521460625080328) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 125351036780555) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 900825483422728232) (lf 3691421747) (lf 3691421747)) (node (lf 14966907031) (lf 1117004865827848268) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 6124985642184786214924) (lf 893021) (lf 893021))) (node (node (lf 14832378011) (lf 1026926274868150283) (lf 14832378011) (lf 14832378011)) (node (lf 69823216672799) (lf 7527172396562072010796) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 1103478675124649996) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 909808495569223700) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 909818390100131878) (lf 10000375941)) (node (lf 55528088969251) (lf 126450951569419) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106338197510) (lf 136347495776308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720846534) (lf 1103489672254357546) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 3441021) (lf 1071965570348154950) (lf 1433745)) (node (lf 11068532859376786292772) (lf 8412634115505134338072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 1035933474525855808) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 94565113888775) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680295) (lf 1026932871938015272) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287234073) (lf 9372063002007264231514) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203773386943) (lf 7305658327697637818380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 4228128799) (lf 4228128799)) (node (lf 17114325167) (lf 9150566939844758159404) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 1103478675661520916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424547) (lf 8191237156723686408214) (lf 3424547) (lf 3424547)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 855785096081817648) (lf 22541129293829)) (node (lf 125355869642884) (lf 819738698689347608) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745221) (lf 8412634131997808754742) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 134703731900490) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214731785) (lf 83566373568519) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9371972893730832941080) (lf 7449485359) (lf 7449485359)) (node (lf 15101173905) (lf 9150566955237920948296) (lf 15101173905) (lf 15101173905)) (node (lf 2023543) (lf 828755799051681800) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454868) (lf 126450682724363) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642841239) (lf 1035953265466703912) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1117019159479009382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1035940071326973963) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 900819985864507444) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 134700241453078) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 84669375381530) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 855785095276511268) (lf 1335429)) (node (lf 12953329809) (lf 1117012563684425818) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1026930672914726964) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422340206660) (lf 1103512761327796256) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 614411) (lf 3441003) (lf 108864000032838) (lf 614411)) (node (lf 26940786663433) (lf 864774695634239512) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 9150620988537844842550) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 16442523736) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 94567328481320) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 123151745187880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241853461) (lf 9150566957436944203852) (lf 6241853461) (lf 6241853461)) (node (lf 206716307161192) (lf 8191246156226359771144) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10404368998033136959498) (lf 100064618692662) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 1144008871808237612) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034767) (lf 1103490769484300296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 765693306419363860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 882806693175001126) (lf 2483101701)) (node (lf 11208532131) (lf 1144037459715145824) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1144034160575987764) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13758734477) (lf 3375481) (lf 8781541999571487998020) (lf 13758734477)) (node (lf 10994736874783047434250) (lf 8412580072309605793816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990904631520952460) (lf 8265123235300205346880) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105583) (lf 6124994647185017716744) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 9329000488) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 105560230330408) (lf 3691405331) (lf 3691405331)) (node (lf 122059885166742) (lf 8486511200076538052698) (lf 122059885166742) (lf 122059885166742)) (node (lf 2007261) (lf 7010429357724455305228) (lf 2007261) (lf 2007261))) (node (node (lf 10805747853) (lf 105560230330379) (lf 10805747853) (lf 10805747853)) (node (lf 12953575607) (lf 9150485875051465343020) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1103490769752735756) (lf 17114603743) (lf 17114603743)) (node (lf 3408153) (lf 828750302432985110) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 1071947978162110502) (lf 13221666949)) (node (lf 55528894308389) (lf 1117019159478976523) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 8412580088802280210486) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 1071950178057830442) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 3359103) (lf 1071967769371410506) (lf 1695883)) (node (lf 97318390292621) (lf 8265123213309972791320) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 9372062987713613070400) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8781388844198808289288) (lf 2007267) (lf 2007267))) (node (node (lf 6715326495144419672198) (lf 1116987273641295883) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 1144026463994478632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 9371972933313251541088) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153061708313116862) (lf 7305703363693911605260) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375596059) (lf 1035937872303685643) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588483047582) (lf 1008900881645305900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348640) (lf 1103490770289606676) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 8781541974282720559126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 101166881767472) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 981868287690604568) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 9371864823832450269238) (lf 13490512069) (lf 13490512069)) (node (lf 59930565173323) (lf 1103489673596534846) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 10805715085) (lf 864774700667502616) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 9372062965723380514840) (lf 4228243495) (lf 4228243495)) (node (lf 1646737) (lf 1008916274808094792) (lf 1646737) (lf 1646737)) (node (lf 8523800679) (lf 792708307113869320) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094462613) (lf 7113965579) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 126450951569448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 134700912828448) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3252619) (lf 909804096448970764) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 1117004866834595916) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231119008) (lf 1026920777309929524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181459523) (lf 1103475377529241626) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 909828290536620064) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 909815091565248544) (lf 548869)) (node (lf 10625756950164884619280) (lf 1008926172627337306) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 900825483422728244) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603))) (node (node (lf 110511187370117) (lf 3457381) (lf 1071953475720118320) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 1116976278524985368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9150566945342316298294) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 1103490773510832196) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187977) (lf 1008889888475185176) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 1008900880973791272) (lf 12819243183) (lf 12819243183)) (node (lf 680003) (lf 9150611991234194735176) (lf 680003) (lf 680003)) (node (lf 16712130791) (lf 909828288926007304) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349909) (lf 139646432870411) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719513) (lf 1144050653250650152) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869901) (lf 1103463281693196296) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 675621313871790100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3440961) (lf 891802892078989348) (lf 1597575)) (node (lf 8265006124671624741008) (lf 1026943869671735392) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5167980613) (lf 981896874993221684) (lf 5167980613) (lf 5167980613)) (node (lf 125909316706469) (lf 1103486373316771876) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3244399) (lf 122058139484248) (lf 1155085)) (node (lf 57727112224777) (lf 1026904284635496472) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 6051162634893771505672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 105557411561483) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 139646432870440) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257321074708) (lf 9150593979034708475980) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1153058410315284664) (lf 74773770731528) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 1116992772475125814) (lf 14698111123) (lf 14698111123)) (node (lf 11946770586) (lf 8412535047308448284716) (lf 11946770586) (lf 11946770586)) (node (lf 69825364451407) (lf 1103512759717183496) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 7305793440084505690132) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 101166210678822) (lf 2483200005)) (node (lf 12013854883) (lf 125351439925259) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 1144037459110920244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 134701315194918) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3506553) (lf 909835982286176326) (lf 385055)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8412724209487914467392) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 675614717875765256) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 139647305891880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466515) (lf 1026930672914726952) (lf 1466515) (lf 1466515)) (node (lf 6510288969) (lf 1026940568922259546) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 8191020978444014092300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120957017735316) (lf 1144019866924613643) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691372703) (lf 8486421102795223040044) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587355) (lf 1103512759985618956) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3490139) (lf 101166479114282) (lf 319495)) (node (lf 125905692565667) (lf 136347495776267) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 8412616117599299239990) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 96765278355504) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (node (lf 96768634470540) (lf 8486511163792654336024) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101190345) (lf 918844282260521032) (lf 15101190345) (lf 15101190345)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 109960223064116) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 1117012562409111592) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 1144037459111002208) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067201) (lf 999900281742016524) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805829783) (lf 1117002668079775816) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 9150611975841031946284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 1103473178237517846) (lf 15101321377) (lf 15101321377)) (node (lf 3457321) (lf 7453232287984164061210) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 8781397866791225835556) (lf 286739)) (node (lf 15100813471) (lf 1035947767908483083) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 1035933474257109044) (lf 13624713411) (lf 13624713411)) (node (lf 59930430972003) (lf 134702523744288) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 900799099506311300) (lf 3408231) (lf 891820490707484740) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 8043555118842196099096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1008906379203444790) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 1103512763743715396) (lf 7315742821) (lf 7315742821))) (node (node (lf 1204243) (lf 83572212711448) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 1116987273641295912) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 9371981927318366765128) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 1071957875511640072) (lf 2089207) (lf 2089207))) (node (node (lf 720660063086346376) (lf 900819985864507403) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565532897432) (lf 918828887084269612) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305051) (lf 1103472077786349576) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 7231844334202947633172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1071946878650351652) (lf 1335443)) (node (lf 3422855203) (lf 123152416636939) (lf 3422855203) (lf 3422855203)) (node (lf 5167947781) (lf 1117004865827602484) (lf 5167947781) (lf 5167947781)) (node (lf 134155788124324) (lf 134701180977188) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 130854232637544) (lf 81000834017446539126980612)) (node (lf 10920940892388331929608) (lf 1143997876691959832) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12249124504285601103884) (lf 9150485886046581620800) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503584176538181550126) (lf 7305541231908302716936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3556941843) (lf 112159514787880) (lf 3556941843) (lf 3556941843)) (node (lf 12953460881) (lf 1026920777309929512) (lf 12953460881) (lf 12953460881)) (node (lf 14967005335) (lf 9371972922318135263308) (lf 14967005335) (lf 14967005335)) (node (lf 1007723) (lf 5682263784414951669772) (lf 1007723) (lf 1007723))) (node (node (lf 14698111123) (lf 981890277923356683) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 8265006130714777223212) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932668928030) (lf 1103469879031496716) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277077) (lf 891794097059708948) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1117018061242564708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 126450951569460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1071947979034574886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3375485) (lf 108858631192646) (lf 1187979)) (node (lf 26941055082509) (lf 9150485864056349065240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 8486529200181396406336) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 720650713075810312) (lf 1007699) (lf 1007699))) (node (node (lf 100615985504407) (lf 1026915282369413164) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 1144024264971190312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973286937) (lf 9371981937213971415130) (lf 5973286937) (lf 5973286937)) (node (lf 141304358887647) (lf 7453223273088327909388) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8265123224305089069100) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 1103472078591655956) (lf 17114587295) (lf 17114587295)) (node (lf 3211553) (lf 101165136805910) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3277151) (lf 909820589123387434) (lf 1368199)) (node (lf 1026915284114751620) (lf 1144050654123114616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 9371846809433940754486) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738601) (lf 134702926594110) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140957193) (lf 83571943735320) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8486529178191163850776) (lf 3288719403) (lf 3288719403)) (node (lf 1679561) (lf 8412697192288196706376) (lf 1679561) (lf 1679561)) (node (lf 1108019663920054450) (lf 747672311913824264) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233365) (lf 123154631229492) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 123152416636968) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350227) (lf 1117018059967381604) (lf 122610379350227) (lf 122610379350227)) (node (lf 2105569) (lf 882782498684698636) (lf 2105569) (lf 2105569))) (node (node (lf 12819095707) (lf 1008918475777507404) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 1116987273641803820) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564941984) (lf 1103486372377247766) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 101165405372442) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7453277329477995986980) (lf 1106053)) (node (lf 10805780625) (lf 1117012562409111559) (lf 10805780625) (lf 10805780625)) (node (lf 14161600707) (lf 918844280247222324) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 134700912541728) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 106507) (lf 3342697) (lf 107764488405060) (lf 106507)) (node (lf 26940786663461) (lf 9150359763266782461976) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439491) (lf 9150611981338590085174) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693613) (lf 134703731114058) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 1143997877296545816) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 109955995041832) (lf 1450033) (lf 1450033)) (node (lf 6241804357) (lf 8265123241897275113548) (lf 6241804357) (lf 6241804357)) (node (lf 2023607) (lf 882780300735184904) (lf 2023607) (lf 2023607))) (node (node (lf 828750302635262088) (lf 1026920777309929483) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136352328261784) (lf 1035922479140732972) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843421) (lf 134702523547656) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 828753600833699860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3227975) (lf 792724799788285990) (lf 1089541)) (node (lf 6644097059) (lf 1117015860944044043) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 1035947767908483124) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1071946879522947108) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 3539315) (lf 7453376426261984362564) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 7379562404179991855128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 918839884214009920) (lf 14832738501) (lf 14832738501)) (node (lf 17114718415) (lf 828743704423596040) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268876947) (lf 125353654517800) (lf 10268876947) (lf 10268876947)) (node (lf 3557187619) (lf 981890277923356712) (lf 3557187619) (lf 3557187619)) (node (lf 16577716375) (lf 1144026463994724428) (lf 16577716375) (lf 16577716375)) (node (lf 208915397443676) (lf 6272559594774731063308) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10403094669) (lf 1035933476472012864) (lf 10403094669) (lf 10403094669)) (node (lf 11732417495893667069982) (lf 8265042159511796252716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862875) (lf 134702523580428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 81370840498196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 909818391173873702) (lf 11074117765)) (node (lf 29140078338083) (lf 126453166194790) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512067) (lf 139646433312820) (lf 13490512067) (lf 13490512067)) (node (lf 1108016365720846502) (lf 134701583630378) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 3473789) (lf 999910174259609674) (lf 1695889)) (node (lf 11068532857727317475340) (lf 918817893981454360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 828752500516749320) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 94565113888779) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680279) (lf 1035940071326973992) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769369) (lf 8486529217773582450784) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061708850118878) (lf 7453232280287582666764) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375612447) (lf 1026930672914726923) (lf 6375612447) (lf 6375612447)) (node (lf 17114325151) (lf 9371927868729675431980) (lf 17114325151) (lf 17114325151)) (node (lf 53332555800609) (lf 134702523645972) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 891795195497594902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 909828291610361904) (lf 40134926082057)) (node (lf 1368103) (lf 864774695634141208) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8486421108292781178934) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757367775272) (lf 16443179096) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473609) (lf 83571943833624) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150620972045170425880) (lf 3154468903) (lf 3154468903)) (node (lf 1679505) (lf 9371927884122838220872) (lf 1679505) (lf 1679505)) (node (lf 8523817079) (lf 7305676339897124077576) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573015638421438472) (lf 126453166161972) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 100617327796375) (lf 125351439925288) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 1144040757645885542) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3187075) (lf 891789697939456012) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 112157300195335) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 918834384642424884) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806339) (lf 134700241584150) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 828753601639006240) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 101166076330020) (lf 1597573)) (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1035937872303685684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568226422340206628) (lf 1103473179177041956) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1155211) (lf 3457387) (lf 1071965575314260038) (lf 1155211)) (node (lf 57727649128487) (lf 900803493190074392) (lf 57727649128487) (lf 57727649128487)) (node (lf 981896882577490058) (lf 9371981917422762115126) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 134705073422430) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 9328558120) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 125351036878888) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973254165) (lf 9371927886321861476428) (lf 5973254165) (lf 5973254165)) (node (lf 206716307161176) (lf 891787499989942280) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671579283) (lf 100064887128118) (lf 10671579283) (lf 10671579283)) (node (lf 12013887643) (lf 7379517379178834346028) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 1103492968507588616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 792714904183635988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 891813892429758502) (lf 4630585349)) (node (lf 11476967587) (lf 1144037459110920203) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649893058) (lf 1026943867054456884) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108203214782563847118798918) (lf 101166210834470) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 909834882774548548) (lf 7527046280383705464964)) (node (lf 11745468587) (lf 8486367048604578218008) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8412697187890150195264) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 828744803935240200) (lf 1958065) (lf 1958065))) (node (node (lf 84022336846697872777953286) (lf 136348502523944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499315) (lf 1116998268757737512) (lf 1499315) (lf 1499315)) (node (lf 135254830104726) (lf 1008926170412744794) (lf 135254830104726) (lf 135254830104726)) (node (lf 17181868252) (lf 7231790286609372577804) (lf 17181868252) (lf 17181868252))) (node (node (lf 14832378005) (lf 1116998269764829248) (lf 14832378005) (lf 14832378005)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 1103492968776024076) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 7231844335302459260950) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 792726998811541546) (lf 13221798021)) (node (lf 29140078338053) (lf 1117019160754192486) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503794375) (lf 864791191127326774) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 134702523875376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3383707) (lf 122052770775128) (lf 1302663)) (node (lf 95119232770189) (lf 8412697165899917639704) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8043699260418551283784) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 1116987274916986924) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 1008926169741606952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 1035951066711900256) (lf 51133398212635) (lf 51133398212635)) (node (lf 1148553160883421374) (lf 792710506137124876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112407) (lf 109960223342664) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 134700107235348) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 909809594007109654) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 891809489148756016) (lf 79791760605869319544422404)) (node (lf 30239724199971) (lf 1008889885857480728) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514274869385) (lf 8265123229802647207990) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801099) (lf 134702925807678) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879456909) (lf 900803497418096664) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 819749693805658152) (lf 7449468967) (lf 7449468967)) (node (lf 1843345) (lf 9150593976835685220424) (lf 1843345) (lf 1843345)) (node (lf 8523800631) (lf 792708308187611144) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 9329000500) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 1117019159478976552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 134701315481638) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 909804097522712588) (lf 3260675) (lf 3260675))) (node (node (lf 35736342700049) (lf 1117004865827602443) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231053472) (lf 1035927976698888244) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181459491) (lf 134702523695130) (lf 7181459491) (lf 7181459491)) (node (lf 3178801) (lf 101165807894560) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p41968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498e06687a50f2601f23d5c7ab019949863a283ba8283018c0b3814089231a04248525f86a60a3292ec2a908e61df6031877ca4b71e84066427584ea0a0a459c8d311661b6292cc063053200f403c52578f26200a92ac16701ea0a7417887e0a4a7018c01f847900f549461f08320a49f1d1435751b9817a0ba23f0c06323d621c43f08281001e00148dc51eb80c61e5c3dc91eaa3c34784142524d80c6059c0a2524b8e8a0ee240ec8a9103949268f287c48fe721c43f9524784da09c4922c23f05cd490e08e91c4907b208441e5241903e21c43e451dda3ba033291fc05705be48f611f826a8f471e8c066523b81fe0cc291cd203040948de19582e6a46b061c1cb523380c603bc055807b24631e4c3cf522f823204fa8d0c06f23410ad604d82b48fe322a43f8522d81fe0b84198522b9182209a914c0570395489e182828ca44b1c74911c737117e234c46847e7915e1f9a910c3fb030e0ffa90fc21907f9487628285510b0a46423c4c78910b5468618291a0a437453c2ed52198dee1c7290bc8e110c3234c43052158d361b0a460c8c31181484e3d480cc90ab234c42a47858f0a1cda908c66121f5237646f88dd2311483e081817f0115483626980eaa417137c2e85209847a09aa8e2c06d03e60dac0ae47ed856e03348e287ec8fd7232c3f5520781f6022a902c2330c7a0a1a3eec8bb0fb9480e3e8879391761e4a8d4c067053a46a2900c065028147fe0b38204a3bf01948ef48018fda200418f51a9807601e23cec8cd0f3943fe8d4831e8f1b1b6439b90ff11611d2e3c6874aa3fb1e348c451b18db246c444051fb8fb647e646687eca3c347843ee51f7844210028f7c06723dd47763d088cb0f351f6607982cf063d1e0e026804f03951e0641e80cd0f061eaa3bbc7d90fc21ddc3c0878f107647728fac7a501991df606687a10f4a1ddc3be878f106e47768ee807ca3e722ec41b51f18fc221c441d51ef84660a0a8f6c40b08a947ae03c8003027d47a63ce8801919a20028f3c0a5099a03aa8f1d1e30199479645d87b4a3c71ed48f0c8bb0f49477e06687a50efa1ed40a348058f0220128eec007089d1ec646587b0a37f01948df51db80ca00f407a816723b301e48d3c0cd234e1e3a8ebc31123ab01bc1b4828ca3a722a43e351d190661f328dad1b50fb1473e0ec813ea39b0c441c051cb91961f628e4c06b01151f0e46687c29067232c41951c7819a1f0c8e2c8cd0f45470e3e68206a383034c19851bf823246f606687a50efa1ed40a051bb823a05723dbc7b711521f7a8dcc13f00f246de3d891b591961e3a3d6c8cd0f5946ce240853aa363237c4585129814a44a28d7c7810fc146b6470889b91a6226a13ac7e1019a1e043d4426d84da007413a51ab84660a028d4c0cd0ffe469e46587a0a34b0c1c36151a380de0c448d0c23d051902460358090a33f43c438d519d803e00cc135511780a6445a8cdc6fd23331d243c6c8dd0f1a233e4678736a1e71bdc879519789a61aea8cac7630d621d6240cc717070e054c1a0837e8f171e2c40c5193848e092437751578b32455a8c8c525231f216c38f87898f12231a8c6c1530701462e37c86670e35462637b9172a30f22fc404c8d31011461627e80ea8f0f23043c3882707c5460e18b83e2a2eb1cdc2ee917511a10e2638586f10eda0e2439351818e2e1c8e37887690e4545fe378838b0ed21c9a8bec243006945ee37f874a9027237c40951798bb245de42a917591a621d28b9c72d0e95202e40583e50f0e209a8b8c8dd11be201a8b7c34d22571cdc895880aa2db1db48b2516b866a09f41ae48b5916a1b6242bc8c310ad45a638287588f7f1e243df516790a6217e46f885ea2cb1bc439151638f0e205c1af516187460e941a282c4a2bf230c405515d865e0c9c075515b8b3202d410f81c8a2b3093418782c4a2af087405a81c8a2ab1b74883515386160b128a8c5d9229f230446188768c531bcc31447258ec21c928a6c6ff075e0d728a5c01b006211028a4c241047e0e9a8a3c3a3074e4516051823f061a0b128a1c3c30745450629a852d025544fe03581050115150e20a8542a27b029426a8415094144ee18f87d911961ffa89cc7090e51206e465881aa26f1d9c39f513580e21c4c2325133907244c645487b6a25f03740718034a25b1cdc442912b91862352121c24104861bba894c4d70941449e3848722a24b137c07551238dc61ba429f472b8eda1caa890c59f0bb9447e081806b0316022a435c8cb10d517b60358105011d150e05284d5093114f62a186e50a7917ae2f685eb0e7d44762f285e30e7d446e29f853d0e264462886c0a5081e443288cc4cf00e211f42068464a22f01ac0838483011d44560f585e7222713442e8511180d6133c2408464a21f01ac08384830119443625884cd0931442e39b83e311a2234c412478591aa1e1c40588d10f0a22fc87351098dbe441e2cc873ea20b161c398848b0d22440e2b291018e6e217c87fc8df119d43f6398869109161a2287dc71d0c3e43e645f888391a6220a87bc2d50e6e1fec45788d68adb1cc42d3856d098a1d1a87ac7310b0e122c2b544fb8b06159a273c4e709f603aa879c71d0e9243c645e90ef91be2372876c6e90dca196c32a8313051943ae33985530e4143a637d871ea1cf1c7c872c6cb0695438e122830b0529) (ReplayFast.packedGroup 6 0x1402983c55b03394c163b38758a6070be43e087eb2602003c15e530183b6066a97fc33f074d4bf61e080eaa5f71b0439f52f9860e07dc93f52f783ee436a958c1f300da4ac23e7c79d0f9d4bd62098444a5e7163439b52f186a60a12892c2f10c6e1aaa86dc3152249435e86d84cb21ad4bbe3c787b125a14bb60198270a5d70d2c404882507c54ba62678500a5cf1e3c8d452e5881a110289dc2f10c6e44ec14152e385064b863f1883d08a1470e43d91c2a5bf06248e452dda492067296dc80506414b668da91aaa5af01448e451f1a3e21fba96ac3ed071d4b4e3878756a5a3076408c9200a59f0c54966c4dd01d54b2e02080aaa59310e431452c789024a2a962d13124014b0e3aa831507b9455621c91550c514b068d587b7239d4afe8f28140856f02ac00282b68db31e2c36c52bd820212e405f52bb881a111295cc79f25434794900480185de08b440082b6a5331cdc41583e48827104c20886eea50301e48db91ce8ea30c543a883dca4d31d9438785bd0ead499603c878f0f62480292ec813100d496e081818524ab013c8e45251916e21e42ec524f82161402919c851116d48163ce80aaa3fb1f7c8988146a3e31f748d551ed82ce473a8f0c71707091f1e38b837c8707044c3e3437b86f61b9c1c151dda3e2113a8edc039015545ee08c81468f4b01bc3d251398996493a893c09723b909d60338274a1e7019c8f0474b8e5a1d2a46fc09d24b9236e17892648eef01a43bb48d983a6476a3e3c2f90f8d235e17992508923027424848d580d24812469c4c323d9234639691fc919b025c91948cb8e5a43ca461c6f1227122ee0e992a0917301c4940414183a6050245ac1d324a922c604b9268915f1cb48bd407d80c601f203cc06300f101fe031807e80f7018c03d408180c60202346c72f0d191a2639786888d171cbc34546878e5e1a1a342c72f0d0915a639885688acb1cc42b2419b8132066a140c067050102be04b80ae8163025c05842bb81360aea15bc09b056d067604c819c88a301a4228444f80d2113a055c0970155123e04e848e889b01a4226445580d21152229c06908a50a1e03382868507019c141428580ce0a120a3c065028d050e0328142828b01940a2413f80ca04fa246c09d091902b604b80ac857b026c15e47478e5a1d1a2b5c7310ad5159e398856689f71cc427d47498e5a1d223a6c72d0e990ae604d82b8915b1bc4893408b80da022a455c181253122a646188b48477230c11d48179186205a442c8c31109228e46988b09097234c42547f791a61fda3bdc8bb0ef51c0e46587028c03232c300487b9196496a3bac8cb0ee920fe46588a2905b232c41f482b905a20aa408c82d10211ff641687fc8fd320b43f4487990f621e2433c87b10cd216e43d885a90a321ec428489f915e227a448c8af1121213e457884e910f22bc443477f91be1dfa44cc8df1131223646f888c9043208445648979042225a439c82110e521c643888aa912b21c444a486f915221ba3e9c8a90fa51de646687789063233441847d7919a1f5a39bc8db0e6d22de46c87369163234439b487f91ae1cda3eac8d50e6d1c0e45c87028db322dc36c477f91621b62300c87f0c0108ee3ea823a802b1dfc00a477b8ef600523bcc77900291dd63ba8014a47303d40319238a357019c8d551cf823201948e7528383a24a0a95bc0fb009a4722913c06f244d483e035920ea2b3028c8ac51538146454a392c6f10e491cae378872a8933029424c40bf813e02fa315c6f30c550a36037828c8937029424d449f814a127a14ac06f05290a460378290851f01bc147429380de0a4a162c0a305891196038846482bb01b40ae408d80d60232049c06b012518be379862e8c5b1bcc316408f80d6023a394c6f10e511c9e3788726a48705f492152b58e0e1c8a2f6c0510bd9438e03790e2a5671d9439f52b1862a4832957c06d03ce06040ae5239a47201e28ddc1e700da05e48dd528381324a0a956c80d0ff722bc3fd51a981ee46a2955c2f301f20f8418e47b580da079c0bf87b48f8f026c0ed87c70335481e026806d240d49f607c927ca45f076c0338359245d1f1e3e382bca55317443f8c50b0af91f1e3f887c6a54f47ac40fc871103d211e4108846a54b014489f408b809e022a3e0c8cb0f814a8e04b80f3059e010c05552a18222058409f529f814207c493f529d8902150294dc25d21f54a6603781e706de057294bc1e701d54a560198446a52708f41385291829604aa947c1510a811e9e22f8540819b03343d388a910de16aa887c053221d4a3618786baa51701ac028808e8abf158c2af878ca513013488f52878f4e0332903c183240d4a16028911ea507044c0cd5281821a133c075527f821a497e26880eaa3bb477405747b582ba006c907408b82f6022a3d7c8a90f5d1e9603180cd00c61e9445d87b524be04fa93ec3e1040949ee419878ea4f320b441583e8a3c3478406651ab85ee46aa93bc173040d49d60869270a4e720d4420c8cd108149c6051830301d51276052849c8f43018c06687a111961e3c03e800504e949be19680ea906f03343d087a5119622ec3c7883700f6001c22644a1814a1282936c06f060a03aa3f0c3590fc149ae33f878ca4d300e405747a9819a1ea443888ab0d5d497607b84c124b9499e05982eaa4cb03dc263863924b9)) (q (ReplayFast.packedGroup 6 0x237646e88bca827199c870905b0c7a433aa08d0f90e39500e0369402a81f17d4311540da7ee03ac05083a6a80b50141ca540ba44643a2a02c70903d25012a04d34d0899501e7a2816b1e595016113876b071e1c9aa01c0710a794d6e26e875686c74d6c229435b86b61b2c1b1540180b604ea9ffc1d90232066a9fec307066121a64158868a7f721e445b530d81de00e42f3930d0a014fe634086aca7ef028c18680eaa21b44347a153f586220a329f9c11102323cba902d2050f2146f603291bca7e31f0c0cd53ef83b24a843e2819aa7db017c01a53eb845a0b3415a53e98c121c5437740b7816e0b9a9f3c4c90c6a113a9f2c0e901ae0a3c00e808ea79f13549e751e383a6478c0a248778b12176443a887710aa2304295852508d61b2438d53e38d0e0eac9f0c2b107414f7e3638746a7bb457c41353db877a0cfc1d053d98b3202f40e653d7a5f210029eac5f30c3d2236446888094c321e44734a5d8eda1cfa10fc21f14ba1da453053d38c52108429153d1861a0f729cac6f127294f3e20a8464a79b221444e53a3817a0baa424c6d50c45112642484ac887f10fc00f8448a72b1da439f538f820202fa9bec40f0881298610f88ad14b9295619a88110695290642d88b69457213c25649758b3e160c2ed421f843e22fc4ba421f843e290444d8a55141f1a3c9be49f590aa220c30e86d30a4525462c6842d0959087e10f8a2b0ede25d445f8861043e28ac9c79386843f25d445f884b043e27d49ca8589013a025c25544ed817a4e8a10fc975117e162410f8a610e5a228c4a8809d12ea22fc430809909da4db450793cb8b2202f49e4c1a903954f1e34988cf11321a229e0c153276b1c5c2a249dd8e2e0dfa4bac9751456087c53086f70a921c7a4bac4f912e9266619a83af06bd25d610f8a610dee27742a6871e91db21fc468c89f0d15185e374862b0c52017c208844089db234450784ed1332140c37485130a22185c52088ed117e4ed2476c12d11da025442a8527084206a4316805b229200d230bc6170e6a25d445f889b26fa29524ccc6170b1228ac4688a0f0b02087c5308975117a43bc0d489990af24e362cd918892eb4ed4276c6170b1a27d42c48a2b0a9a13b44ee48d18b0a185e09688d1141e4e344ba821f14c21bdc04c809d26da1414431915f1182215c1a8871d0a52094430b84210c5e29029d5c71702a60dfa9c6c8d1141e04b410f8a610e5a026404e88cf0faa217c8af856b0dae4eaa468c50b271a4f04515858f043e29844cc81a911a2166c2bc538da78228ac2c7938d14821bcc4dcc76f0e7d26661d5858f043e29840d483a30dc20cfc39f89990ee60ebc4dc53c584420ff29e1c3ab07454f062a4812d275a04b42a493c12776283c2ec859b2739212644c8848a7834eec2858a0ea77f1c5c0a9853ea77b181c01a45698b3e15a29ddc099013a4db428293b990c6215c29253b78a164e762c9939ca76b087c53093b38dee1c7a9d8c8bf0e3d4ebe3b8873ea75b21d443b885511821494364871e843f1d8c10f53a7a74e0d329d5c34d12e94ea6303860500694e9e365871ea74b1524292812d274707349d0c1fb0bc14e2e0d493718a1615e210fca55271628ac10f8a0f0b1e16dc9b893a0843f4e2c51585bd043d49be192926e843f087c432889f271628ac9d1859513ea4b4c04d869b21fa29529d1d3a126e229529d0c75727131b6c39f5371843e219444f93710d1e4e229cfc6df0e7d4db62c2936ca73b06a42bc53758d721adc9ba539b8d7203aa9ccc71f272f48ac1f2421fa71628ac2de870f0eae1adc35c938f11da02542f7821f041e03aa9c9c89f10fd4e3e04c809d0b02163c9c9538ba71e4e2c2cc89f5272b1a4452a5393a6da283a9c8c3ab07c94e3e9c5938714824e363478a5492a325443498a54a717162452a872f0132027404d938b116e233c43388990d161b4c2b58593141d4e2e52a872f119e22649be938994824e1e379873ea70b1cdc362871ea707488c38d5381861e4dfe11f82c4a6fb027404d9372a6f7488c38f47538ea60e8a9bcc86311821c7a9bbc4d126eb13fc0755371813a026c34d9370a6e717d434553718d1229529b7c7730e7d4db6282856aa6d71c3c3af536980ce20ec8f991af23ea002c1415367813a131443d5365813e03f407553638b2215f29b0c05b04e14d7e205847326bb113c9add27b00f94d660f5810b24bd234e03288d32266051a9abc04100ca03c405588bb0f621e6a9aac6f304e14d4e01f80f7055211e403e53518b2e07329a7c03f08da113c9a6d27b00f54d2e2e293498a1615da3e7c0ab0f9e081a139c6ef048600d43028272a68f0f840ea9238a68b077c1ac813ea687142c2c785b30aed4d060cb815c856f1e748fc82b690030b24400533f83ce0fc4113533d8c8e1934377533ba56e071299cc76b0e7d105e20c84170ddd46d68da8282a45f0d6491787b705014cde2098440a66b070497d5333899e1192998c6b70ead4cbe183810907e20cc2996c5050ac94cae8a48270a65308ac92c91b505014c9e3b883fca64b01b40f980eaa6470fac19853218bce089a98fc70f0eca16f43ad531d80f64c6e91880aca63307d40ae5317820a4b7a98ac183238a006c8e452df809e4b7a989d2ff07b94c468f28144a61f060c952529780da4a5a986c4a301594c2e08493098bd6) (q (ReplayFast.packedGroup 6 0x8d43bf555f8f121c6a43bc83923e644c48fa8009240119762a385d30cba01c40358f1b0a8e1974233954101c60344037806b1e4a3bacaaf850108d618e42518f1509623c8c7cc8876aabf1974aaf55298bea1a3c30f52738c0618aa7dcc6e90dc6150277fceff1ddd3ed69b3878e9f570bf43f0465d8cba3eac7d885471f5d3ec623380e301a211b423890c321be140425184b11f3243627d5c06f00e21964233847b08f211cc7d54faf80e24334a9687132a793eae07180d100e23a4485c85010d7a54a232ec65d2ada119c07180df01a201c47d58faf08f611e47d88e912172400c2808187044e12dc9d74fb181ea11e423d846701c60344038806f00da3f5c82890b902ce0a8428084a309723ddc01c931b00f13ebe2a395609f5711b42398471218611c4aa0846708e6038c0688501096e3a74037905b10ee18f4ab990e08cbb119caa080e301a201bc32e846d08e611c4ab88f9b1f723eac28084b1096e128c7da8f992ae63eec31e887790ee296a7d3c80906a13e6620584c101c6037c318952d0ba2156c93984548cbb119c07180d100e201bc7cc8ddd1f5e140423c82a11f4e12dc32e8fb12ae71af439f465d80e23ebc0378f990d3618dc49c86598cba1b8c32c5571804e005c37984451bb555be01c91d8aadb01c4ab6847b08e24272ab6d09b08e642a2ab5c097007202b43cf879b0f26479443d807904f604faab4c1671f0d559e3899518aacb1bdc3a355638ec61cfaab0c071219d557e0358f26aabb1d8c883552d8e1a54b2939d2730919556e205848ca37f07648df5559917e555e404834aaaab098434b8624aaa716242ed535d802600149ae5551886620c43c854a98d2e52a2aa7c5830e9555363c788330899552e098852aa5d70cd49755545aa8a500a9a7c405269d5526038806d0a81551ea46834aaa8b1c24a9e876122c9550e92b831eaa7b038c06f807100da54f42e855418e121c8a3b6c76d115954fe4ca8a2904fa24caa95c8ef2a5623eaa9ec50b0a8154ee78481691d7d54e60b08ebe9f1b3e340b3816d1f053e367c681631f7947f68fe8286aa6f008c00b813aaa6b0ebc457953387c654c641588e89dff0a5c77f552f8b2606a40e3552d80e201bc358865caa5709f44855529896e1cfaa93c0e301a2441c2805525853e3b52a91c761115954861e183fe9f43164c39f4eb59f423ad41508f94aa3f01bc03683d3067e0e12a8ed1790a451c963828724aa370a7414c9014aa3301c403795178c06196aa8ac06f00da0f241bd5513a39200741465511889a001c03d550fa2221c5c20b550d85e209d23bbc7770505542e19f83a2aa131014234844caa0f08aca82c2ff0505540e02680fb011954068978464a6631d8c99854ff82260672a7ec7110eb153ee8c9828c908b123c3558871108953e62b0819ca4c3078c1809260a2f707648bd54f787da0e82a7ac50d083a1bbaa79c5750a8553c617b8286a9df077c0a354ed8b22124c9a554eb81f6023aa74d3970e41539e43f889f0d09539644f8864a9c701bc147802b01d5538645f88830c39537e358870d0ead537637c871aa9b71a6425454d98e2e1bbaa6bc04f0121535621594d38bea1872a3bc6c90d9651daa35c711079251aaa68c6cb0e39533e0f493f6a99b1a148d68746a9971bdc38d54c9885627d2a63c6d30a32188aa62c6030c514df6315862900be4df2a61c87f109e12baa60c7170a7552fe2c1859f0ac952f605e82e6a97710d421d803485b31a5c12d831b05b152e61d783e4a96f40cc8208681209152d613e9046a967180ca58c45f0cb552be3ea915f069546d68da807ca95b1c042fd878ca32b1c348ca54ab8ee21b0aa54c25b0c49529e05280a1294b164c2bd54a380560a32a50c593289d527e9fd85daa93b216c291549b813e00a400c80a10276072aa41c69929053fb62cf8feca93304c4a4bc34d1022232438f53ada75a176aa4ac69112b1524e04f8019014600ac13882e8a92319bc87d548f813e028c173548d910e2032a45c3350699521604f80a12909522609681ca8f4f1c4c3d347a9898a1ea2a43c5f50c3d52162cb82210391520e34989faa903122c342547f89161592a3ec54b28f71414292547989161a2aa3bc525069a51d6408885ca8e7027c0148019014204ec0e2547184320e4aa37c09f01460ba2a36c03900f151ae3b3875aa8d3027c00c80a3005644dca33d35505d1519643f88870c39518e44f8686a6bf13049af54618c061bbaa2fc2e928bb00640158270a7274e4c3435237813e028c91b545b814a028428585c70afd5166282859f2209515e37d9456a2c7458c471543d902250f2a2bc35f0e3e1e2c4645455918e43a2a29c5bd0bdd51462cf8566a89f029405087f0a89b00e403d92311161512e92e835ea89315245035447813e02842cb821b0391511645488e2a8870cac20054419482148aa1fc76d0e4d50f6464871ca8770c2c122828ea87311e41538619168d50de92991b7027d50d6182942ea867016405f54318e5a1a4c8cdc69d2335092e125824d0ddd50be11e828ea85b04241fa8330a8571314205863d08a950a631e8452a84f126c250859126e1509604e84c310f5508e1549046a8430bf40f191f4a83f05ac0a2541d8dfa1d22a0dc109283307a40755417821207ac07552d782064b5aa0ac3e5104a209c40488c121cd) (ReplayFast.packedGroup 6 0x38c068806f0a02166439f905b1f621af452d863d21c109fe2f4827f2afe179423380e301a214042389577096e11cc038806f004e005c7d88a292826111435e938684ff119c07180d10a02128c2f485e508e211b4ac4865d02c611cc088806f00c21c8446388792186416c7ed8f7921b23e04260840b01de09fc2ef81e12ad5179632e8eb10bd217947e395410a8e153451a45e582ca04b4233807100da01ac0c7853d1e16179477e8027002e55f488384409e17241caa0855312213bf62378f1e9d63197408885e9025a119c036806b1e163bf4767818f03a63f4c26092011e461ecc7ed879d1e2a109c02489032b4212d47584fd39e1601ac32e812d1dfa3b3c6d0806f1dd617a423380e301a20184793846b1e2a3f6c7bc8f231d62102c13f84a326a214027d7c0f923793bf60358da108ce3f1c77e87712a4d3bf623380e301a219742f48f0b1f8e1404251806b022203842cc8faf1d6201047e987b30f3a02c405682c701e60cc477e4fd380d636840378eeb01c2037c9a281431e220d4cab183dc9f5f01ac6d084671ef255ea785c06b1b423c2c32e846701be03440af81611d9e3ebc7e382269f5f0fdc11095269f331bb41c24f0b8cba01ac7858f9902c605947844f998bd201b40358ebf08e23f3a785c5e900d63c2cab68fae9e171974035806d2ada3afc088806f1dc6365c2f484671ef23ab40208fd3094612c425b8f0708163f5c80187b31fb2078478592fb1e1a3e6477c8639053e24e2801c09700de01ac77180e100c200943ce87792b4e08ac77a8ed7058a0b1c16d80af01e63be27ecd56d00d619740368f5d1d7d09fe02080970222074cad080f10f3e1e6c8f2877b10f609fc09f4fd79fa6128c32e806b2ada119c6cb8f791d5a01040368ebf02223f1c76681d3257256827e9c467004e005c2204f7981c6034425c85010ede560c39f4f6d83a63d7608892009be7078490045e99be617a40388f5d1eda41fc23d90809edb119c7e9957d1be619742f48f7900e2119c07180d11eda4c227bccfd702c603dc23380e301a201c403780611ef23f6c801847b20a6432417891a90f1e1e443ce930d1fb2434a801c16301ee038c068807100de018482890c705e246a43c787910f3a4c347ec90cc9fb7009c00b84b108813de67bc847b1eed3f660f094249faf01c40368fd708f63f6a7e9c5e900e242e27e3c5e728053d767ae846701c64c2c7bdc59925f53dd60ef8faa9edb12e485c4f5d88ce01c4abe90b69eab11e47434df38bd201c46f9900500e211ec8014df39eaa074c036807103ae3f646f985e90cba4474036807100de3f1c0b680f50076119c07180d10a02128c7ed847905423f4c03c84b90f223d343ce95a09eab17a432e846701c6034492c85011eaa413486a8599094605b407a803b00e2018439f92fb0d7a4afc23c82a100f21e3c3c8879d2b423d747bd8f6d05e212c49b38f74a57f05b401d8f792102568491891a8a1ab04b485ec73d0399413607180d108ce140403884b9096a12ec82690b79d0e11e4749504d82da03d401d807100c21cfc97d86bd217a0bfc8268479054242dc7da8078a09b0bfc0b680f500e20184864908126ce4b9a7aac0e301a2119c28085e900e2197403790d51eaa12e4826847920a54356036807100de3f1c08880e301a21404251803b2b424afc3cf50bda17a11e486a52598bd21974ad487d10f2605b4038806f00da49647e38111254149660b680f524b256ac4dcc597137156ae0388017004a4d5471555a98ba617a432e816d01ea081a2f4c07100d619742f48f1aab4f026c1198778ab4b0104ad0c0f1015917a62338027002e01c4035851f1e2611042a685470b3256842f4812d039917a603580711b3a1cfcabf807100d63c742f495a3aa8a28d2ad0c467004e005c25c8440ab3f129c056559d80e201bcacdc7130cb556661a98144ab2f0d6445a5595859e02ba439c8c50e4116ae2d588730f75564e42a8526ab2301c403686e90dc61512ac5c81106a1561e376908f8dce1512781cf031e0a11dc8474f0388e211a47814789884e1e24291465d8cba55fe2cd9402a19f1c748c3834ca17711bc23a8f12a173433c85c847b2175433e23b90cea18711b4239847121851976233865d2afe561c23684712b16560c2f190c0ab1755fcac3958b0cb9563e1198274ab1b0bdc9f5558b88ce11b423889b92b1355f474455878cba55fcac3876f00e2178cac48e910e7d47be17b91eeab1355fc23d865d2b0e178c3b780711d261cfa994c2992651561e03890cd08f6434aac2c8dd2431560e01380170b2a1102abfc65d2806119c2f285e32b0655fc39f5583aafa1cfa78fc07100d63c5e78f84691e2d5606253848caaff01c40358da11b3a11a46cd550d852e5432abec027002e1bcc22255798352542aa8fc7112a3d55ce2c2947a9f5f3c342358f028cbb3ebc32e9541146a01ac2a695732af255ee78a846b1e4d55e632e9541146a153403595731e4a3ebc2338027002e1104251806b09623c8c037806b1dd63c9c7cc8639145155ce32e9541146a15347d7846700e201bc013801708e655dc22284410de63ec451484b72ae6504aabbc47308da430a867c479219d3ebe32e9541146a1534aa08a3500e2433c7d78667145155d6365834caae322fc42a852aaac31c243b59164846f559c5124235846e)))) (q (q (ReplayFast.packedGroup 6 0x4b40cc81caac971b1c38d56498b321bcc39f80bd275e1dbcb2584372c92593607184a0ac971334314841d094159061e99640a74b16649d256498b32029421b843d094200d406b80e7034a072c0e48137044d4e9645f88c710aa21e49d2497182160722276c0bd0b320ac4243964909da57144b88c4d272a312cafc84f3187d57e628285992712218c430885710ea4e92276c487056259244b88599090e4e542798c5518ae1664621854927125864430812d10ea13b2af5c599014a139427b95f9034203aa4b8c487056225c42cc8c0b2bf63354af556499872571461a56478e26197ab22c72f0bf61be4459961cac871c2429d56418e221d7aaf0c72f0bf61bf4af0563f90b62222ac4c8cf11da217cac4563d894258ee20e840f0c5158e6126823f0c5558de37b854926f24e22af2d5e511c558d62878034ac67054c29e56318a92153467e562f8dd21b8c29d55e78dfa1a74af7962f113e0eacaf3562f8a0a1cbc2fd86fd2bde227445088a910ce0cccb08936cac5b10e4a62562b875e3002b14c54926f5589e38f95c9917e202442a95c8ac4b1b5c292562384a210843165621aab21c82b0fc72d2bb5587645f871cac3735ec6a8872d2c1d58669c485050a924ee2468c8d12711585e45f8720aaeb228c3ea88bf22be55d438e561589b253d425056138942009c9fb561183320e8ab06c6032c1929065208528ac1f44049c4560d8e0e1952b05c5fb11d921a66a4850507d221a4a5f56099f4e22fa9c4c505297d459e01a8347200b143c3774c098a0a40149b64c0798262c546038673181140168b38522982b1ba42a24c0ba6621d8c9c44c099812302c6098c15181e167cad9869d2009581e4fa88beac0b143c09556038b3e5612b00c05f04e14a6e94d8d64a7bb522c9ee83e8a537167c6a84cd587ae57ea62fc66f25352cf666d8cd518be52d459e55ff9646313c60094b518a957f600f8270abf71d8c9c4875a91a317d44688864abf34ebc37084f725fa0e8aafbc5490a5557d619482ea94bb1bc452e55f3866a52b28a7d14f0e415786af095eeabe3237438f55ef8bf61a7434651918dee4642af6c23f0c5957ae27b93f6abd3227caf3c8e50e914e5e9cb90e8abcb230490c55e3a2be0d32af0c8a91139577e0f280eaabbb09441a855db914622fc90c51e380ca478aaecc639200923b639788ecabaf0e1c1bd55d5917e532a4b3c06112cd574e2a385491a0d57462a385491a21573e37b90faab9b10aca0755cb917e1c6aa3ac52b28ea0d424b8c97112f65716397868f2b89572629295c78dae0d32ae2c5f511d9570e39695c18dee4deaadfd2230e4156f637b86fb180956eea6595b9a1d23012adbc1ed0a8956d61c88e76ab67151c2a48c22ab631cb43978c56ab5f15242a58aac908b131442247cf81e21f3a9a0c1f52681569e26c94269f5f19847d754b58cd252d2a10c067284149de07a927691a70784469559585f20eea917c2fd245d44ee14f913aa1bf1a3c86f50b7813e42da99fc109267d010e0219594aa27019cad350c3860a544a85cd0c3217151f62c2947ca9f30774a7c54d58d1e5352a14c4c92851506e183941aa8a71d94a2953ef82324fba2b4c5830ad156b617c82b491af03e446b4491898a124246ac2fb11a9233601c88cca243160c89053498b264d227edc1f11fb5510e3b89442a81f1a3ca0755a9875e22ba961c1f725854eee2c293ba9177019445d48b181de22c2a78c76729e1525634c9494a9bf1d8ca6f54eb809a53aa395c38d0e5545a63b09168aaf755ec05f801d003e0b14074849aab4318f43bb55898da615aaac1c1a90af21bb41d3557b81aa035c1628033093555de26f830f01d555b637383a0aad7098416b5527825a0d42a86c23d0519541619f837ca78f1cbc9e354f1879253f2a70c66504b61a5c9ea5413860a0a4aa04c8830fc95016017801b04e120de41b8001001a5022982c70f26094fee11e8290882f105c999535d8dd6196a7d5c1671f554c3607b8776a6171bb41c0530987da5012973c3f51fb14afe0b6803b268d4ae60289208a5571014228525985924aaa3bbd35d0eed46f626f81f70eaa17428d4c23329e1467e387850b0b8e14ea8a9d0a5215e1a0483350df885a503a86dc7150c06195286ac3a705b6451a869c42d08562d02866c42d1a613fe601c8ff8a16f01ac07d90daa1031edc0a2505384560bf414050518dde104c826c60b0069401637b919f0e8d400e12291529ff303bc90280789fb7135c2ba85d09fb304244dc82269faf1c4c32a4fd383e60f727e3c305051d3ec634a861c9f5f1be42f994e10e393de619a878c9d8f17cc330871d117e220c45987330c39241e48385492a8224422f4c63d2a09018603685e900c23b1c23884731fc53b1e036806b1d8a11bc7634f1f8b320732785c5850a0a148a13fc8bf0b0a141413f4efd8e8e43c438f4eb18456543252dd3fb0bc123ae36f86db0a89214e0e98fae8cbb09ac31645e58b3212f22efc4b725f509fe42a852280c309fc32e85e502c617a4236803b08e20444096806f00da01ac0308a5b031e23acabf85df0b7a16cc48b89050a0a1cb42c2852310a6217c2b285670982102c0ec92010f661eec3e18779107a115437e823525063fe252dcfc704fd177e2f4847308e2437a13fd57f0bd209fc2f2954108ce11c4236958908e6) (q (ReplayFast.packedGroup 6 0x228c467915f104a217cb78964ead8716142c48d42accb4edc89e84ed017a52f4174832504a2594cb328d5d2d2e2dcab32c5492cca1a3c3978784accb352c2829664914b1cbc89e8487093a127c25f841b114a35cc6aa8d392d7216143ea88852d86437a452c8a52d763574694858d2da122964529734ae6f04c4b1348a5858e1a3c2a485890e5e57143ea94e722be230417d96bf0d5e22948fc82b5045a439ab9ac5490b121cbc697869126f61bd429d5733a76e121c6268c3d18b2311c2c285050a925ccc61880bd164e19bc9d257338d1e10b42918859110e213c44f90df095a4dcc12880a705620ba2b0cc72d2e662f4cb0c8bdcae67098434b958aae631974b97c4cd09415cb60cc83a4ae571524645572997aa4e245ef57278e5e356c5f38d492e4b1a4cb07572384c25a4ab7ac72f2de95c863a2910aae3f09f48074b85970a0e9ab8ec333074d5c6e37386eb0ca9430e08290c2ae330ac49b95717912a20eab8ac25d16215c4e00e9226ae23163439796dcae1f19643059226ae1b163443f539183f64e42908c5f30df24842b85c3350e021dfab84c68f0d262e529dec62f0c5610f49de5707a91a0d42b82c20114b55c0e3759146ae0317c4128862aa307460c36156ff8a165302a30c71728c15bf69ca8d6eadf73244b718bde8a2f17d439783350dfe5b844068807110e1dfc28b940eadf30984b28d69121d15566aac871e8a431c7c45f88831012503c2908350a73f06a49cf4c05980a311c37d96298b1258a205ac0b5039259440e556f78ee21da466d56f58d1e1f548af88c110ae5bce1a8834d0dae1b2c29486190e395bc60fd83e8addf0eac1d056ed98b21a7462856eb8e26117c29d56e98cda5352b73cc470d3a3102382c7050ead5b96380866124495aae37c96aaadc70984b70c33506955b7e28f940eadbb10b434888b70faa57144288885095a0b3486f55838b26560aac5d58b0e6d5b6e43f889f2da95b661289272adaf09841a856c98d1e5b2232ec033003e1972b6ac5fb0d3a1a12b69c6930d222e3ab68c42d0e5e22dc42884a8ad9f0434198539fa73e15e252aca550e6d5b3619f83bd07455b2eb6586970d2a2f22b65cbe50d3234aab64c6930d222f1232ec41d081e1972b63c06d0a895b16a46834ead8709745c356bd9112222c408885b2d7a0d3ab60c5492c4d5afe33094dc996b1a443478cb4ac4f51dcb13556d8d3a3582847d4c1211e14ec1ee956cad7b1b5c29456bb8d221a3c69056b98d221a3c69656b784a20ba2aeac9f52ba9461e8c3871aad6b0eac1f156b3814a52ec314862f083a09a401a56b184a20d2ab57c6f72c51450e3739142ad5b133424d56ab8cc21c72b54c80f1022216c39b86cf0a515a9e2168faf8d2a3ebab52c3d30e221d6aae3d5c70a51582e348960aa7d30cfc9f4562bac56315ab51cc492d4319bc591569f882a135424d569d96422c9c591869d283956deab6875aa11f423cadb569b991243a46aa5699867e0f441d0508f83de07cc84783a6ab6f0e841d286e72b6d5a5e3379692ad2b5a4490c56938e5e17d4347912d0c3d5a4619a9558a9cf1cbc2fa868f29cd02de93780b701d55a3e1609648ad1b1c4c377568b8ce6199c5ba5689ac121c7a530ca610bb15a1e27284a0ad0b039c1ee56838d9245cab40c70f0ddd59fe03089e8acfb01844f149ab80c226aa9cbc3af272d59ee03089deacf30afcaf393310eb60e641eb967789ee5032b3ac107011d59ce018801f02754e962a493a50e4159a634e8d44acc70cd41a7564f817a16649ec81c9025a06641a686d70ad513c627880eaac9b04c41a656138dee59aaaf3c0272c994ce6378933894cb0c5c1f444eda76e13b416082bf017a166415896492c26594c532964f2cc659a4b2980bd227a121cb2b95e72bf24dccb38c4f32cdf355c389966d8a761ba47eb566b82624872b34c0bd227a121c28295c52cca13cc6ae56658a924e9438f90e90dea1be4a3b8c991ada04c432a8af50dd24f02b31c599272a121cb2e95eb090e595cb3193738d1e4dcab31c599272a44f4243966309e6356ab31ccd30a0a167c9c4886310ce218442b88e710ea56a464b96670a9658cc579565dab8a35cab27c2bf2bd60b04b2482b12c9e597437b84f3017a0ac424395c5197e34ec2a4965f0e3e094445f88c9274a0bac404882b0dae0c5c1a6966507d157aeaf584e5004e1282b2ec4872b8a352ab27c599272a121cae28d4894cb4edc15f8599017a584c160965d2c9244f42798a64970b06649b64a658a0a166405e848714ca2e1437b964f09de58c25c2c0bd1ae2359c2a493a50e4219bc5c24a658a0a16649ca84871aca29946bd859f297e57ac431886710c2336c42b88e710ea56a465096632ccf176c292966583f604b49ec56638a9658cc57c565d8b3202f4b0982c12c924e542768d471aa6354437b965d2cbe13cc69f5661872e3892b2fc5490e3e22fc9d288090dae0d2ab2ec25d16c9595e05e8599014a121c450886726da066426684a1004e00c400f9656acb71bfc1d78748acb31bec38e56578396072409d96558216082c07548d1989631644688c44aca702f42cc80a509b2128401384f70d7a03ac39f81a10dc207240f483a2ac2757ec6058cd5073a1284b0981cb039200c400f9651842e04ea276c2c12c9213b2b27c71f117e2154430852526da) (ReplayFast.packedGroup 6 0x228c41283e899371be437d8c9aaeeb0944bb9c6030c595dc613086228e0b1d84382576f8dee1bec6515733ae661b143689496aedb4864bb5d0fb117e1b54aab57698d96551abb3c3ab0f0d5d965f886971ae15d8e34b9752aec3098412e8b06aebf0c14361575d97aa5b8c643575b8bf635aabacd7590b0e160c69357599a82162c68e5757990e330c1d78d54aeab1b5c19a94bf19495d4e1308a54aea306dc1d3574f84c25d3612e8b0eae97400c1d0573f8dd21b94b9f5749ae8e1b9c32f884920060c441d25747874e0e8cba2c30d05895d0ea058c98966b19b459a57418ede441a476c8ed07495cfe144865e91db0ac4476573d98be2d7a969c76325a55cee87c871aae7304b4a45573597c209645b95733a6f6578e3ea86cb2bc505d610081749a671bdc37c8d32ae6309645b55707ae0e503a828c71320a15c9e19f83cf07415c966b496d51ac15c8607c8eb0adfb1c5482856d1a31206649e156af875e442ab3cc6f10ed2441ab3bd15f2dc1439687282c4accf1a4c45156498d1e59223c3c7870e39594e19f83a8ac870ebc97555fb87560e92a08c68f2822534aaf3c3172de156deb6a91ad2211527634b88a299ab10ac58094d2981710aca6a8b01a93a2222276c26104ba2c0205bd3b709da599c05b84cd2bce128401996430d720b143b191070b3256dc3708cd52ced02de3b193b72bce02942cc873f181657ec66a86db07aa59e405b56438ec61d5c36d9106ac3716142c68d18ac3344b4a6955ed8b0a163461354dd8bea1cbc7bc8ba490930a3432f44eda76e13b43b486f1227a1cfc2cc849f0836590a3a1c1310a4913b69db96530e864edc27697311091439630395ec970b313c3348b22909344f424396651092441c452c6df17092126b7a96af0f0a1cb487296d1114a35945ee86f72c321a5c130873710fe4dec40888870a3e21241a548a5914a1a5cb1b8beea1cb5bd45e98d511a7e1a5caf54785adea354c62b8bf11af6359c398869704c215243c24d7790224392452d6372c3513b6b7e93b70e865bd4af380a52cca166445284ed0e7e1b841d381a109ca49ba3c4d6f51aa635ec69b8d771a261414b18878929b95bf639d8739276e1d0cb7a966525f62292b7ac5850b1234fab68cc552c6e310ab59c695085a5102b57c73b1a8e35c4b7e96371ab11d0e3a193b70ed21bc48839664ad2f2384884568f8de626e2b38c5970e7d59be2c2858d1a3d599e9db9664acaf5c4461747438e864edcb29c4f32cc959262fa825d0c3d2ebe02f84448e874edc3a18baf2e61583e2cc93aeaa4f1a4c45b54918df24dea5d7cbaf0e85442634e86fd0e8d2ebe9db91092c9e5a3c05e8baf2c914ec62829440a21344249db95e7093e00cc018841d2d664df2884d3b72c9213b405e8baf84ce0ba23a1d3b70e8644f4b328771175d301619a88b327612ebe8848599275e2e1636d853a963710b44fa486984b643ea3a1c8690e5e4edc89e84872cca30145c294910b0a1d0c58d8bb32e4a333258dc5850e5e1bdc58d868f2c6e2ebc13096f50faa2214a07851f26f52c6eb1b8cc68e8714142c2872f2a4e5c9c34785f529ce571446782b110be15949b6874303322c6aa93c5050b0a1cbc37b966b2c6e549c34785f52dea1f54ae1878d0a3e2214b2955278e5e2b945ec86931146233c47088992daa14f4b3781530d36596c64554c7a98e1e32a48c4872a4e1cd42c48d41179e34ec37b82610bea5242a93d60f17aa5c9c1309526ac1f1cbc37b960f0d1e17d4b7a87d52b86145444288a90a3e594e1a4940eac1f2f4469d86932bd71524ae14b85abf257acb84872f170a583c6224b858a0a5c2439786f72c6e30fc2fa88ed119e1e34158885f06662e12af5d5f92e121cbc61996af187530162438c052bd65b0c39796531ae62fccb2e868f04c20ac43ea88cf22be217cb70936d194a066497f56538a0a5b0c39796530d1e539cae296f50faa233c17d812f1182217c2b2936d099607740cd87c910e25aac35756538e5e2fa46ae86930a92233c9bd885f0d8e1bec9b688ed1932066415892feabd75b0c3978d431aaa352c5eb85490d1e09843c24c05ad861cbcb848c4d187a3164ae28c05119e0ac419f885f17092c6eb8e878c90d34edc434832b099a1274a5e82bf2bd5229627694bc90d31cbc9db8487114a2c6cb32965310d233346ad8d410d1e161428284ed29ce233ca5e885f062e5c842b248698e5e4edc243858909da02f4a5e82e9062e0944434868f2c1e549e5b396930ce213bc67a486999a63524434938903f6218c9ec915f2a4d594e9db84870dee599cb2987350b0a34ec2fa965705624dcc44e88c10e3a19bc5af5657817a0ba41289491a9222d7ab29d6670dee1cbc9db913d090e13b405e94bd05d20c5c19282512ca659c434785f52d2e1414b2b86852da2524459c56d1919e442c42f87450ac95a5eb4b8b5eace334ecb388b6b0a0a1a7433488cb2c8a0eac19983a0accf1bdc2c484ed017a0ba4128965f8b12597a58dc8a5276e121cb3295f9163630ec62285052712167c431886110ae21d4b3384ef2b6557e62c2858918652c6e37b93b7090e13b405e82e904a22c6cafc8c3f2da22c7258dcc3516365b4634785f529215996266849cac9f16142c685891a2d229639793b7090e5ccc45296c309da5994a5e8d7319ba355418b868f0faa))) (q (ReplayFast.packedGroup 6 0x600ebcd97b9116e219c19f83a7074206641d598011a3a33d488984270a8e51842819440b00351449b68d39091635eabffd7592f365ee445b88671a4e50546a08d652ffb43d40cc97deaff74f6c8019797877a5e5abfcc50521e95fde87282c52feb007401984408f131bcc3c49159af5e4564bbe569d90aa228c39886cf0e5e5a7429157f18e621cbc69f51598e220f4c19f87632d4a53f48ac852f0ddd534628194608f1309cc3c484212c9e1fec19f861728c25f7c0cc94d12f3e20a42a4937b2fd31b24a2057df98b6451c31554618de65182bebc59f2d8f1bdc8a8d1510e3d584e24596368ff71cbc3fd4829ac9e34046a196c70a9a4ec23c4c273067e20a4b27801d2e8e0664a6287890c5e185c12894d12f3e584cbeac5492e6b4e14408834b0da21b2c9bd561396e619cc68054d1ac9e1bdca6897c32f2a15249bcd37928a1534639695c3119e15242a696312c2643bc9df8cfb0b3644223c4d64f2faa5e7c3c4872f0e6e228c40888bf29a21c842a49734afab593cb0f9219117e2184be194512f2b5e543488693178151462829450af875f0c348869317855f0e692869917b95b1e69484271a015346a68834aad3b346c2138cf2905318a44148c5aacbf171c9db427384e61664bd45559aab25fcab1cc5490a9a154456355ff9e16148c2c48c7eabe75ee46488d61282a57cc6b255598a96153c67f54758e26174429684df0cbd4e661a283a0a23732442a38c6ca22735546a88bd528623532664c3350df60d72414c1a5034206a405086070c0a44bcbeb97c284e709cc2cc85278de64eba20bc4632c8d09ce2cc86f304e610dc21e84170a4e316c31591470dda0cfc41485990972072c0e491152376446a62dc6eb0c0e5d1a629c5890b0a3502414d3b70a16513c2e488290dce1c5c9e883a690531bbca9e97be8a4f0e8c1d297ed068a5f5220bd5fb04e610dc05081a5087a06a40d091131052189c29384390de60e441cb833f0e2e5fa40a986bd0cae105c29e4829a77a564431547518df2314a2ebc31b07c5149eafd8273086e10f40509639034206a421c84210b3202dc9cc97df2d8e1b9c37186f50e2e0e8431583dd0ea20eac12880e9062244d425c8527197a14f409e8c5b03f607340968cc906a2203c42d85d7282a14142a38cf48a4f149c41495ff22a651d46118c510cd62c92a3ac71f117a43bcb4e8673289719a460f48298dae512c0968f1f03f6556441485051985512e36b834f1022232438f94150b1251d2a0ac5051a814e66afd8273086e10f40509639034206a421c84210b32140c37286e90dda18ac1d082510756500cbe1823d0972139427b86bd01d6195c1e791190a7a04f42938cbd18b607ec0e6812d19920d44407885b0baf44842eb8528a24335042c2852899935f8c2a48c0706a20cd4a254cbd997a308c2a38c44997b56cc2a68c1a98b74484bf18cbd0a92316c59c94b5199132f61f2882510125b84b2f8c078a9a3192293c527025a3c7c0fd8cbd2bfe301cbfb97e3273132f665e91219052330c66e8b3d1766335cbf88ccc90530f944128829101221e4b708c87194a44846484cbdafc6505438f88bf10aa148c2c485851979149e29395ff2fea5fde5cd8c5918a257e4a1857f5afc61c7cac988be8a4f0d44407885b0a4d5fce5758547159d5fa61b497e8afe3160ca1856138a921534b0956c7834a0284bd095012d8e5f0a139d7030352068488981a50142166437980b7097a02ec314862f0dd21bac371959104e55fbe06c978491ff018447f57ed81420084be557eb8b1257da604c585181158e6b1c97d4afd301bc80197e7af7e0e82127c025049e0b0c07557d5afaa5f0ab09cac71a0233fcb098cecafcb02840159746afc71bdc37d86f9193d5f8605394c2afbf1bcc93995670e26090cbe157dd98ae167c61c57db8e621cbc61c57d981be5f5e2e89590afab038416257d3986630a487a8c42afa35eec1d181e9038d5f3e34c8c2caf9b162c2c18c26af970e8c1d280a32f7d5f2605080a307495f1e06780d92f8b089ca3957c3af7e00d4be0c1a52e8d5efe1a2834700695ef6050809f03955ece1d283a301461b9cbd95143a2865eb2bddc1c7039603f411357b98e621cbc6a857b78e621cbc642538591924e12b43d68709795ed618182c4af671d9c1e19161074a5ec61878758af5f0cfc1e987112e960e12bd6c76707861d6abd5c8cf10be43d2bd4c6f32ac55e9e207849aaf4b1bdca4b57a3891652fabd0c6f3068a181c377579faf3e1a443498bccaf3f2fc434c8d369a6734cc9bd57058b3e1762530ca610e8d15562aa9704af3b17ec34e93e328395e6ebcd86910d262f2abcdcbef0d3234d2b96c2b12e595e6610e83feaf2f1c5ca82579597a61a6468d5533aa661d22bc9c34b04b22d7abc8c33516a65e3e12c834aaf1b181c3019500af17066487a56b1ad6218b2b81c6292e0618baaeec12d2bb94f8619f93e0af13213c25457878dee1cb4b6a889d113e230443f871d0b0e199c670578581ca07dc8b057838626196aafdc6f3220d52fe2c1872f119e217c43f889f0b3e15a4a5f81990da61b24345874b29130ac4afd456b833215aa3fdc72d0e62354a16bc7d510fe457c3fd834f05ae029ca445781825a07ec0e3577f867e0f4c1d1577d867e0f4c1d0577b99422e0cbbcc2592dc14ec639893b0aeef) (q (ReplayFast.packedGroup 6 0x5f7c0cc945110c22bee43a85d894b70cfc28287310de622dc9d8885b10ce1084292812d0262309c0cc94512fee43d457d859b14b6054c0fd853d031e117ca8749e5867e27945e1979f0b3e58dc33d97df2aca0664470886128a12f0e19f85490a0a1cc445b93b110b6219c21085250262309c0cc8bc298d70e1c9d54bc38a921cc4a2897f71a662b6c51dc59b08be58ca4f2c33f0a9234dc37b97df03324de212fc9e514765f0c28287312c9e22dc467886711322f0c245910521ea166c0cc8c5b2efe50c4635825f2f222f6aa18c6c70df61be43428c8d0d36169622f8fd684bf1cc445b88670a0a43d404c8199220a166c24587d522be233c409966b27de31acbdb83350f1a0d2c8b783610bfe097c03385a498d717ecb05877f05625c725e1d7c32c9e1cc43ea915f178617f4b114a3baf861414398964f0faa457c2fe8c8f066a1bec635878c93cb2794be187312c9e50c4b4e8731116e219c28290f501321f548af88cf10265b642a893ef2f9a28ec64983350df60d841a597cf22dd5f3639888b710ce43d404c8199220a166c24587d522be233c44c88130dee5f3419a8361069645bc03397cf846a011c2d257cdadaa5ede646979188be1c4cbef97018dda14eab6cd40b2b86324ab4ed7c30faa457c5e19623af2231caa18c33f2c9e1cc4be188cf113243bc45b886713ca1414bfe833f178634a4ae1855115a6054c8c78d2327c7117c86d853d0d36166cab2518fa8621a742fd93e293cb5f0c28287312c9e359c37b87d522be27946478335115231aeb80834a93cb0cfcb2787312f8622dc43386f72cd62ba4282961f02a65f7c0cc85670b3614f422f8d5f0cd22dba436c4210c5117f637991588b4b1cc488288a921ea07742fe81132c81155613985a52da632f42aa89e52f9a31ac6178c2318763154282848b10d931ae2d282730aaa2794b698cbd2fb631ac8c78bf8abff166ca2ac70f2f59463ebe6940a98d75f34b6997db18d6463ca058bf4a31f1414213886d1e16122c42d9455180131aeb69940b17ed279665e8c2918362fec622918f186516962aa82730b492736282848b1317151c436c4270a4612a442788588b4b16944e6964f0e82262cbcd97b9114622dc39b887510a2216c40889e519ea321c6a88a1714362f5468e8547084e51042958a5b0bb212a428385090266075c24485b118ee21b24f2d79b0e6e204445b886710b6141463589e5223657442a38335220a52b42cd94df1a1927962828525276204bc0998427084631b44f289e1177a344488290f50b42066c3e28c778ef6095cb704c6b8a0a5e6c69a8ce918f6151c19a93b1295a1084a628d30973f0944316498bac9e152463b898b2f2a5a7445f90e90a925edc63188b7084e216caff898f8d924dea4c5cc770a921cc491185050e621524b4e93b1116e1cdca0588bf085e109c211885b10ce20444c7898b18d62e7c29290f5220a04bc2d0819b0f8a439ca61c2570ef531de2a48c772f2a346c638872f281531de2a4873118ee488eb6c86fb2c4531de39885491146502c9d888bf18c210848c594c518ed463e21391218df644824e6d7c32c9e273469394151a823594af9910513a3166ca6f49cdafe2593cbe18737102222dc43392230a9a58c46038ce119da2edc4e689d109160cd437d850526da45bc1a591050f1a044c099825703ba17f4b204829884218ba3c4c48b09511a9621094c48b4b593c41487fb231e5e6c45b8737119e214442d8879102222643c48cf5190e354450b8a1b17aa34746aa8547084e0cd4a20852b2986176425486d30a0e142409980a9098616941a58257059a1dec34386a523e91e2646790ef116e219cc0097872f9e151c3c457cf9a2a602468857879a6a34e463d94bf0dfe167c19a855f0cfe1d1a8c7c7fb0a92463cbcf97950dee588cb6cd6d90d321a445d456238a0a0cd438f88bf10122154459834b1e1617c4b1156d998f21a4c5d0518f8a921feca05918f2b8632228c7c8b710f21524a0593b1231e109c637961318d5463eb828c7c90535f0c4145121a31e3c2a414d64f0ff622dc428885b10ce20a46488d2719fe35a451b8a33282a35046b297fb066a109c37f91050f1a122c256912103ba17fc2fe8041025e59060cd91d3002920a6b2787fb0e6e204441492230a9a58c46038ce119da122c19a978706965b6467d5223ac9e22dc42d940b18e6319463f8c19884e3c2a2aac2730aaa5b4c65e97db067e5f3cbbf977d033259042cd95ed3006603461d922318316036af696d32fb6602e88097f6af9f155465e82732f9e600ac04c48b27115f3eaf696d32fb60cfc45b88a310ce22fca688c1918755346b699809276206642108c2798b6451c3164c19abda309c60c842723165104a688c36ada75b4cbe78b98b01351449b68c310916315ac01d5ed1852306c61997c30f13109c9d8455584e61e242aa57ff82622b3a2aad7b92eb25e6c2aa977f2efa066445b886710f25fecb20859b2fee33d42a385d8afef141427d5641ac820c3cbfb57fb9a4e50546a090f51ac91556bdc97592f360cfc2aa96cd2ff606641c395592ffe22dc42d88673002347467a8ae1084e552a2aad7592f360cfcbff980320061554c03d747003a00cc161844121c903f60e381cb01fa02fa2aad7b9116e219c19f8199073a60046618cf50aaa2b84c02c15323c1) (ReplayFast.packedGroup 6 0xe9a66ac54719a9463eb6496caa2f3217c440512d8e5e44b486f51598a7e150426d85d094b300740178a58945728ac4325113838e0724699c0550275326e18994fa98ef18a462dc05f04d5309e397952697ff1c7c87887489787039c2804b9f8a1a5a025b2c50d08ae107a24ec4d709392b7628686ee94b7217c2b34a59827603f2519c4270a8e45e47854a178b264e524f2d4bb0c5126862929781293d26461b483a090530e9c9e883a28913094441442738b1a3492054d54104e61224054498f914623843a346a587865eca32ec3dd22c11556396872f1af512260d4859309124edc2aa86ed0afa19742fec4d709351556c0383a68a0f1c7ca4b88c9025a20acb7881c68913316c31497df087610d43768345068e44bc24d857c8477166c9db40a984e6593c05496d3047630ec61985492fb61bcca058bf922b2570c61e423b815212241398c2f2da65f6cb27855518aa122c4c08985116e219c11d936c891309cc05485550912141a284d5ff2fed1226244964f0a1217f4b69848b0d4921b6a058bfe8d4b15243b186a510c621944308857113e21d478584210c5217c437186850d361d5c417c59b0bb11a969b681992e0610849d845fd8a925b4cbed964f281617f45fb452b8c061692284d6d32fb6593c2a4940b0bfa3002283c2730aaa02a424496d32c9e152428386eb10da4ec2283c27301525b4cbed964f116e219ca6844898a0a593c4b6896f2da65f6c45b88672fa608ee0cc823a867304c4a3e423bafbe5c0c1a28347297508d638994b0815309cc2aa82352c9e5e6c11d8d1d01525ee45ea87d522be17f464396e104b22d9a054d7b91a823554054854b15c20ce46438335091214548b744898dfe5ee446790ef1aa252b43c68d4d0be21c4c22f865b1fae400c34d87490e8e0eac2cd970107410ce6bdc88cf11322f546a8833f02a61c5c8c78d4d0c06117c86d865b0a7a400c8de83a0815335545ea8d512f720ce464386a50a0602a4301871308be5e8432d83b59fae0ece189828c81535ee46a88bd51aaa0ce464386a50a12141c3698335119e226445b885b10a2444c6a683b507661a74b6a868709120acc054851922dd02a650d8a170a5604cc3bc87a3015212ba352c335288252b421094c51a990ce64678899067e463c6a694610a061a94a20423baf725e6cb2788b710a2219c282823b105e263c4c8854b1352279487a848b220a06642cd84a90956147cbc8842f06722eaa217c33522dd0ce6217848b2f365ee43ea915f1342327419c960b059a0d3a4f2d79b0faa457c5e58c7b066a5e3c5ad49a9aefe066487a899315b126464c7964f2f7208ec41785052f3622dc4338d272ff644140cc859b2efe5e44af9498fac9e5ee411d882f0a0a5e6c46790ef116e219c4d498010332263cbc3848b220a4e24baa8990931f5ee4bcd88b710ce60040cc833f074e0ac44c789e51795263e282848b220a4e24b05859b131d279619f83a307a20e9c8018c5b2f725e6c46788990de634e48c787171a621bbca3a97909353593cbdc979b119e226445b88671a4e5fec245910503325c942cd9790905f5e6c3ea915f119e43bc45b88671aca2fbc2a58af9105e5dec4c9c1532f5d20be5f78d7b3002167c0cc977b0b432fbc19f83a3075645cc365882f069508ee282964f2f725e6c45b886710b64ec42928421025e04cc11d89a913ca17f451985a117962eac87a9105295a06642cd979117d91686bdc979b116e219c282842114661f548af89a1295a264c87a8423220a02642d0819b0f8a531452c8c769327264c69849a18a0a5ee4bcd88b710ce31ec4d089a521ea108c24591050332166c2d09791033632743e2960b05661dea519c333066a309cbc58c7a93cb1084282979b2c9e5ee43ea915f116e219c6938a3714662f7cbfd8423220a06640ee8c2703360ccc1a594c30f8926a611d964f2f725e6c3ea915f17de17f4bbd482f84b22e0a11dd64f2f725e6c45b850527621084467889921de219c11d882f300206646138333067e5e1c2459105271226462cd8ca5295a263ebc88d78905f349c24594c52e4908eebdc88b710f23594b828d7a846b09cc2aa82352c9e5e5411d8549105e2644397898f28165104210937b0dea1be4641860308be18b432d92b909092646bca8c8517a60cd49c2881113220d2a417d64f0de64564417499184b22d92417c5492f2a1fec4c797950a921fec3ea915f2882108441789910d961be46a789938c065ac24c8c7fb26f520bebca95c284bf08fcbda423bafe22f3c3ea915f0476350c12f97af02a62b742ffc5512e6d08eebf88bcf0faa457c467889921de34fc11d825f98fe0cd4bc9423b867e463c69e95c30aa22b740a993e2846b09cc2aa825f0a921414398964f08ce08d42fe8bc3116e1f54a0593b110b6219c8af88c1084214940978133047617fc2a4850521ea1c7c8739775193508ee21085490c1a2e8411d85ff8332316c5cf90e6847726444c9854926da101c219882f0eea095c87342358a92141439889e5178622dc46787d528164ec452d885b10ce21e4210842f084614940978d3303320264613833324462eb44d48ca3220a166c2d0819b0f8a5e443bd97e304ae17fc15982350475488e2a497049a671414a2890f519452f0e398922294b71524398940b2b8631f24f2c549067e279452d979f0b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1624309965f28fa21b46248a43148e351cb13813115e2080c4c98c94840714142a485892c4e04bc09986fb21d20cd4a058c05117e23248c7880910aa218441585992dc23c2c168825708120fa41f185070ef6080c0fe83ad033247d42ce97f690db51f42a485890d26233c44c886d07a61c44bbf97af2efa5c140cc836f05624dec36386c90df21a1c307869b1a8a4dac29a865890db1624349854928162ff4b9a8259165d184e2a48589181a33443978693281622dc62e885b2efe06a465f833913262af2284c1752a8202a46ad8be71ade162439786930c261a940cc81a91a9244042844613815255045f38c4b1ade1a4c3978d5b0b1222dc42d965f1a920ce4579899317ce35bc2c4965f1a921414309872f0d26325c19a94ad232a35aa309ccd30d261cbc1d5910b06770c6c5bc41758676597c0ba97f10c262f745c98bcf0d1e17d42c28505116e228c3ea885b117e457cb7981311522264c5d286fb1ef1184e34b81750676597cbf8861310da310cb7a82612ea65cd4647855113262ba2436c86d0b0a57e413085210df2465469e486d8d2e228c3ea88bf22be22143d796ab232a3102309c6972cbe05d4bf883d30c26310cb7a9753191d184e1e9965f02ea0cecbf8971d0c261614afc8c7f04c21bec29046138d2e228c3ea88bf22be2214aae86e12fca1ebcb5586128f5f1a5c13096d72dbe5cd2309c96d2f86310219dd65f02ea5fc438795411a825054629833b2a8235946228bdf0bea1a3c3ea915f2df65dfcbbe81990562183e61388cf10ce22642b397910d0d0cee0ba95411aca1a3cb2f8c532fe20f4c622912b2df505d6b2f817510da0ceca5885490b121c3c30796270262184c28289490d1e465454a8beb132617cc6028ba88c272a3c4c987ae8c1f52c42a4858917222e64282868f0c1e2e24bbf977d03320ac4bc988bf2d7e46545cb460f8bea1a3c37d90e9117e22cc19983a3074206641589792867752c42a4858907860f4c19d87af0a0a25243478ba9066a3014309860f2c4125262a485892e6a228c9d886192c2d1ebea588bd317461a3ca05433d8a0a301219dd4b10a9216245c88b99129625245c58b890a0a17d437d90e9117e231c42a88b310f23c2c292833b067a109421880150f5e04d410085e090db05d42a485890d2e2fd44d486970a921624b2f870f2fb622dc4338bf710da5dfc0cc97f70b361d8c3ad486d8d2e15242c488a3117e5afc8ca886c97ef1a5cbed88a3117e5afc8ca8c3697eb1a5c0ba85490b12597c1e987bd1352152439886970b124ec4215842d28162fdc2778bf48f7b1a5c3de89a984c25cd23ded7db28162fe20bac5892cbe5504bdc817517362fbc5ea868f0faa457c42b8339152e264cba68baa82eb3354aa0965f2f721624387869702ea14143ea88b722be221442b88670f7a5a04bc5826106725b8ca07842b2f66264c4d484ef159d5ecebe084ef18d95e2e61787632aba1d6c370859b2f660e8a3decc5506725b8c57c8993194105d634b95412cbe5ee42c48c3b2f16330cbae88a313265ebc3de8ae1027a04c42a58174af17597c50e8a190e1e1a943b3978a99ab5504b2f97b90b120f4c66a8b9b17de2eac34787d522be5d36ba696e099ab0f4caa0965f2f72162434b975d0faa457c66a97cd98aa5b8c6504cd587a6597c1eb83d50d2e5ee42c487d522be221428285f52d025f04aae86e12fca5f34b918cd51302138461157cd8d2e5f3413096e30c46268c21584e118d95f364c097c318a2199459250df885a437cb1f8f0aaf871d8c35894df25f21b0abaec697187644acbae57c1985e5b8c63d57b78ec61d62bd9c1992fed21ce4438872af432c6c45f579f8e1e5eb42e683c30ece1d6435281a10142547cbaa57958ec653f287cd0f90e415e4e430889b0ace578cbc8c59b0d361d7abc5d7ad03421d642e69754af0f19843378b6c980b1bec60257078d361a1a290c5210a361474b835781a81e147c1a854878e3643e687c9486aef735946a08bdf2d02349abbac5490a962ad28bcd179281d46c68d890deaeab1ae48ae974baf3203aab96c42d08563382b92c3350faa457cbc78b6aae3b1a3c397964f10fe1f54443915f2e3a437cb40826118655c7661496e318e55a063979680ae2b117c32c5705867e5d2ca825703805e5f02b80cc7f075e350a05fd6f12d3e126c2a0801f01fa02fc0bc81c8ade3164c0d4849501765efab6ec22722255b4e1c78724ad9716049ca564d866a5932b4ec8a311c21bfc457878d07565a728d6c261235959de1309676a35b5c545ce474dabc646b43a653dfa7be1a1ab58c26106360b52b4ec33307455a0624596dcac4b167c2c183a1074e0eac0cc874b2c471b2427d560b8b3e228cb0588e127bd58662a581310faa45bc42b9624ac17167c2c188a3119e238442f88990e9a514434383ab2e59562e2c481312b150b5e13082d6abe756a48b8d1712dc157a6af495e38bea1a1aaa3d5e30e95549e3979618817704e405d81caaa1f096c53954d188563c2aa61d6e1291a521aa58c7310e5e2f4aa4fd547290d51f6398872f1a8d51d608181cca8c721fc2fa946289e309f432044e189c213c2a18d4e50d094b3603892cca7c714a4b1f94d2a7a30984a57538584b22dda9bcd6e104b22d1a95cc42b182d488e0d497d09813122c2168f0b181221640cc889f2e32) (q (ReplayFast.packedGroup 6 0x3244bce940f085610c467f889305625a6427042038176550466681752e0635942fa8c4517be28e46b484090aaa06a42c9820307460e9c8a3974719220eac1e882b12006007412682d70b1a349c05a824f092615f49a4859b09b6137c3a6973f2ad90b5eaa080bb17be31141308d650812184c8968d268177550420481750aaa162405d82d717e62e6c5f785f506ae1bb437086e70dd60cfc5d583f917aa141420b88632e52122cb078bca87f355045f7895f17e610240d48593273a15f42cd97ef0b8a121cadb8bed07f245841d2830f2006197cb07969e87f3257c4ad83ab077e22bc07588e122ae08744258bcb039210b405384ac86af55045f78bf30b1215541ab8bd50a0a167c1fc819928a2218c432886710ae227c47383392f3a2a5c5f6841717560ef41c387152e09105e19a86ff11510fe6b6683a317560eac19a86ff288a22ba1abd54112be0d560d483a7228e5d1c80181a9074e093401983a30782164c9db850b0b8a15f4127915709350b5e05d817505ae0cfc37083330dda1624aa084090aaa0d549e885892a82155462a8c030bea1bfc1ab8c3b0a0a167c45488630aca122cb078c2e86af550462a81a90b2615f4243960f2cad0d5619985890aaa4f4462c42d781761624aa0840902ea155407e82d706aa35442cf88a3119e238442f945103325b341d18ca1075622ba1aad54108120b5c2aa80a90bea0d549ed82b120060fe4436835687f35b340cc93db05620ef42c48c3b11a2167ca28848b10ca30bc44f86870d365bb438a960f070a1b7427796470a6a56cc74d43558bea550420482d70b1215541aa82610e6e233c43f886d1022217c44383570562589464383350dfe531c1a7435784c2162443f8887281e10c421288cf1132217c39b88110ffa17d4ae286872ad60b5435180f3015a1e6c3e0882d091a167ca28917525060d421aac5f50b12550420485550152300c61d86ff0a0a167c1fc819928a20eb4431886510ce0eac454889f11ce0e841aa83572f3a1d1c158900318a21a6c468848b185e583c36e8de71c9214d4b2343f98b3e0e8c1d383ab056222bc46888e10916215461784ef2b66534461142d78b12155462c8d5504c21cdc3ea87fd1022215c19c8afd04325b8465293db077a0e1c15883f9062e0b5207ec1a9074e400cba391470b265f9407e8a5904320724abd87f081fb06a41d3824d07460f042c99157049e124c2be86df2c1d02ee2c49541081205d42aa80fd05ae2fcc5cd8bef12be2ecc5ea859f2f46228c46787d52c162f2c470885f10ae1a6c34e85992b52514419c8bed0e262eac0cc8a97067e0e8c1d391472e8e02ecb8183d12006093405a865f08c6093a16bc0fd2a8205d42c484090aaa1cdc408841706660cfc2d097cd0b125d74467885f28a206642828737102217d432e878d0b3252fcb0586ff0d020b5c60145a198b25b8c6524417aa8210240ba85550b12233c42f87371022228c47080fd082e35ec62a8d512dc6167ca288ca10332168220bd54102ea15542048589119e226442f87371022228c47080fd0c1e5e7443684170cba3474698960b28a2589438a869b0332400c32b824d2e8d105eaa0840902ea03f4307886d0aaa1624467889911462384bce97e510fe221c42f87370ffa105c0cc81a128a230ec50c8cc32eba0984b91940f085610c467a8893056213861d083cf09c1224e13096b12ad60b5433b80f3015a1e744494417aa8205d407e860f2e065f942048555074e451cba39003082d21b62c497a3225a098461d465daeba5a04be044178bea16244678899074e0ac4343869b114623841d183ab049a0074bce8599016a19741e8824f082e167c3a586f50d960b5c43696ec882f105c6a6486d88c6197a32ec3a705620e8c2c487370ffa20a4bae81e90a0a167c0e4969d014e55ac601460f881215542c4887f110e31646aa82612d02503c69c842b09de345207ed5410b1206a42c980bf074e03f41588bef2b8a121c3f840bf8b2606a40ba86ed0dce0cfc1a3939d0afa513c2e285c90cba038406a80bf2db903f6aa081750aaa10242c487370ffa06a41d382b101fa315466d96b1170503f60d483a72e8e093400e900305620e8c18683ab2fca550420481750aaa16243ea88570b2602a43078613276e03f42cd97ef025a1d3432e869b0d3a21b4216874b0d9214a2436cd310d4b1c5c32b461382ea5f94b8181a907460e9cba3801d049a400c8a38593016a184c1e894ed049d184ebf28593035220a4bc293708c1f06a462c82612cba44b42438d390a164d8a284c7f71049102634b868f17dd0eb62c4859f28a2485c45742d18b3e2b82101c2612dc60cd437f95f3100e1dfc2cd8503273905d60ba80a904062f642848c3f1ab21a4c397965f1a761614282870f05a2322c1e9977f2efa264c0cc82b115ca183c363966a85a302a46ac872f17b21a4c2c29724840714240ba80a904061a941e18199035251f42a4840905a20eb48ca8be517a22e9c5ca8be30a0f14142fd8c0488135e7c10143ad8d4a068405083c30ece463c349955d148a1b6c3ac86b72ea90b462c4870f2f5a166cb1486fb30163202101c50902ea02a42c4854904062f945ca962702622a4cb2f8bd10a0a0eb4168872f21d2301445f85fb0cfa21845f189d10ac90eb65f2872f28160b464c98ba68407142405481750a92) (ReplayFast.packedGroup 6 0x301216bc58902ea02ec10180a912960b5c3498be917a2152428286f7067b167c3fe42d78e5e1524ae08c4d17d25cd412c8b7a84e71cbc1268693174e2fa45e885490a0a167c139424d8a920932139c5a121d10936a0595c31931080e126820305ae310c5ee8697067e323c37081751ace1cb4ba982732dea583c05f42d7867a0b5c05d8175049a080c19f835506ae5b0c37b852086af1a3c4498ba5179e1bec28294dc86ab0cf416b820306660d54449851b0a3a25b21aac59304061bb40d4857d090e05d4a2786e705ae4e74a9e859b017617d4347824d067e1bac5d28be111a21beca6695b72de21a6c5ed969f0ca90cf605d824d04060cfc5c98bfb0df60d5216bc0bb02ea0934101833f05ae10c42fa872f067a09841ab96510b0a31fa19ecba5067a2f3a218c2d7017605d41268203067e1b8437681a90b2602fc9ce857d0b36121c21882612ca25c44b078c7288632e945f086fb10e50d5e347872f2db10b5e05d868f0e5e0934101833f17f60b5cafc940a85af02ec1268203067e2fec37d8175188e17d434783450dd61b8437681a90b2602fc9ce857d0b36121ca66869b05ae5b9a126c0bb0a92080c19f80bb049a05d4bb787850b120d5c3fd861317a62fc44ab8955175214142cf8c050e3e17dc2fc88bf117a215443090ef1e161494a289189086204bc4c946138ff61a5cba98ca30c2632121abc20306ae1b844bcc593275d1386b78957a86af1e14101833f017609340ba976f066602a405f871f0ff6162445f937b101221541ab834b09c2186c785478584060cfc05d824d02ea5dbc19980a912fa25e462b8b992b621a5c2c4878518725f7428296a32b7622fc45e885510c222cc4fa90ef0a4a51442fb85f908624624089899383b659023c2c203049a162405d8175067e2e6434b8c5712f625fc37680a90352164c9ce857d0b361e14b7896a3185a5e84add47858b120d1c889878503f6486a4b6c2612d8a503a439c71f117e22f444d90ef26e652248c4424d840616240ba80bb067e1524347872f2b821cbc12648698e5e161cbd547afaed2187a2b3c7130dde0fe6304904c849f0eacb088566840721cc101824f17ba098434b80bb02ea359c37b976d0cde2dba127c24f07f217d434780bb02ea21cc10187af0dee317c4348585160e224e347872f04c21f548af88852f0121a634785f52e790fe612780bb10e6080c1fc86f70d1e1cbc9bd85218b0a26a21fcc24f017605d4439820317c25b0c1fc9722849f03f4101887302ea02ec449896d0f5e1a3c2fa86f718be1cbcbb088a916be2c1c87d8521049e1534bc38869165a28ec5a247af8d1e1cbc5f096c30faa457c44287ae92db080c43980bb02ea1a3c449899312d926a65e789a184c214824c9c68f0dee5d8429095c292db2f84b6189a8912705d44a548738406310c1018b9310e6224c37b835586aa2c724a5c0b5095923462a88a909153154453f4893840605d46234873840621b6aa08c44840702ec2a4820290d31bdc398869704c21d2c3ea88b70756457c43383a30696066436b85668c27160c30947fd8b421c7a3dec5050b411e16b5194ca8b4322fc45e886121de5b442b342038b4202ec101874d8b3e1bdc2c1915086ab17d434783548cbb1bdcaf8460f90e6187a2d0c0bb0a9202ec2d0820301fa183c2c48bd30c271a5cae1460f8176080c34786128b43183c05d8203016a16842a486970c271624ae140b5ae0606a428593b70b260e8cba3857d0b9217141e7801d004a00cc24d80b52819183e05d82030e8212b4270c4e10b432f4c34785178b1257aa270c5890a921ef2256c1a9276e172441444258d1e521a1fcc66d0cde2da45a78c0909de2d721abc68f2ec90d563378868840702ec0ba954104061fec2c485490f0a1a3c39b887f1022221cb7483551292302461284ef18610d565eb87af18790936347887f110e1cdc40888a3117e56e4a0587af1759080e05d8175015216242a4820317e25d944d48c56840702ec2a4858903520e9c15885930e5e1a3c3ea95c510ae121c2be93490a06166c4d040bb82ea55040548555017635cc6ad8be71ade162434982030dda0ccc37086eb068a0cfc64b86ff1146238412683551a921414a5f926b2c150d5664b86ff1ade06a42c9939d0afa166c88487471ad61a6c16bd60f2d3e5d22126c0a92a8202ec6b78be70d2605d42aa8d5b0b12080c45188e1067e325c6b98cd3017e56a42cf8d48840702a4aa080bb1ade2f9c3498d5b0b1205d46b985550406334c1268d490a0a312c46787d5297e582c42f867f28a2105c0cc96cd192d093605d9541015205d42aa8d731ab6080c6698a4f06a9080e6b78be70d26162461388a3119e219c47088992f3a35ac1018d490b3e582cb1294512b521a6c8018199192e5d1c38a824d0cad080eb818a4b0352164c1d183a72e8e007401993b70a165fbc2e2857d27ee02d424d40bbaa8205d42aa8409017635a46b28bdf188a080c130833f1922093e28b8a548407080caa080bb17be31141308d650bea05d46b484090aaa093c62994151146233c43f87d511c2226444384172f3a503c6488d6108564f6c67f82b120061a1c22f869b0cb1093eaa08a3906a9080eaa080bb17be31141308a39146a35940ba8d6908121554666820318a65decb4988a30e6e233c43f912d14aa23843fe8899110e))) (q (ReplayFast.packedGroup 6 0x56c6ad88b82acaf09ac059964186564f7ab1bc41b093155c6974853c980f301c2a9957098ff2fc4b279757075e32442cf8c7e9017202c1a556258de62552b05d53d280557c60a98bd513ba57ae188828eab2b0c5435d524182264c049209594abcb136c23255b9870a0e42662c19f038e079c0954411abd6015cadc841104d6181c31449998dfe2662658ccb1198956e637989b92bca56e420880b3017a5314af84f1b88d63c6aaf8d3330dc61ba49c2853aa25f44bcbec8034abd7104431741a78b26069aaf2c4110c51570684595bba14e1d1485541a78a26069cadd85fd0af956ee2c98c090af2126c0d3912eab7310443028628ab675b8492e89988347068c2bc55b196ce2d344e68b5aaae331942a48c6caadb230442b8f0b2d35104637989b90152016405e844108221bcc4dc80b30c0a18ac16f840d0a024e14074908ea7bf4f7c361556b87220cfc209836d0741546e0d083d10416053c0fc54dd838607040cb4b39a7663bf446388790bb62db434e8b6e966f2ce42cf8b36a9a31c549e886eea98f00ec03d54bf9e1630f266accd51dae546c80554b183ee14f2a44c71720092ede2a48bb6a7a30d049e852bd80b24af2a43cbbd0a8e2f7aa07c71702a645642a080e708c9463606a80d70d7533568c68cd4a7bf134c28053d1868600d29c2c4d10a014dce030892aa6330c4c14753098aa215245634bff8dee2ffa77ec6f71df94bf63648522a2e30e5c8b89043203e0a64784526b9a52122c6a1521d88824786302862a939b1a444e6518d85460a5c7715179a6b214f28b8cb8717022da45938a8902621be490e515b872242a28abcf0d228f41f414e9046a2271c5c28783430ddd2fc6b278bf11999439e590904d8cce2c5a42ec85d170e34543358d7890bb21747858b690cd2353a42ec85d10b6204446390e7188e30948758b2699b355c438f4ca5994a336277cd1bd0ba207d48f04cbb829e063a658ccb1084e32ea5eac717231909fe390827f17a939267848ff91ec932a66548caf0a8e3332654c54d0a9232a266ccd150a8e35a2652c54d0a9234025f8cca517e1331666e8cd91962331413f918a99ab40d4a8d8ef8906f01a441b4cc380ba04ea652ccc30b3e333263fcc8718f631b45198c9098e3205c4714c5f81ae039c1134c37811e085c0484c2797c640d41508ef89813164c2bb4bf9926619a45144bf7937e2fd64928669136d28d68b8965a932b28d44998995296a28a25f9c27d22992fc665c8cc3146632ba5f7cb7104fa35825f5c0b303911d4638e92190ea12f8e14f82a91dc52f761d783ac97b75794ab24bd5ac4230f25e8c0b305cd2f3e0d081bb01d60c241734bb3877e4bf25d5c017004e01ac038844709092e8e37b94110a36587a5cbc4f301512e562a6855115192e462a685511599138e282858509c52a563898656951f150498c853a94b70984bb64a3b856228ea52cc1a90af929168bc90f49477121c34549d181aa034c1ee49a9872e0e024c9c4eb09fe50324bec5f50d0925b67858b6292af16142c68c7092ab26e4054494b860e0f72468d7c32329224e1e9919490e717e405447fd875e0f8a19ec42d06791e162de94de8cff086ca29467d803204ecbde461387864c7a2fcc5b3276d17061e880ea8a4b5584054452184364c2227ac1a12fdd138e52d88ce89c35f9405481a92e8e456c01280eb092616d49a4435787ae06841d1433d885633a216bc3d50d721d62139c5c10eb9093e3b293750ead09361ea97b10741080e27a84e301d502fe3b285970b6e4e7a054c0fd016a080c05480bb144a289caa08d5b02ea15442c6858515ca348469d81a90a164d8cb7880be81fb02d410180a90176289451395411ab605d46ae858d0b0a1bdc6908d3b035203f4376833326c630fcb78949915c903f610180bb015202d42c28d3b02ea02fe07e894a816b02fc10180a9017635643978bd90d2655046ad80b50dda0ccc37386eb067e30fc645916f0df61cbc45188150a9a145467c94ad1aae117c32d854104ee04f41b040b5817e080c05480bb1ab21cbc5ec86932a82356c0ba8d5d0a9a154437b8cf915ca30fc451887f119e238444f885f2f3a355c389845f049a322c05a81531a7614f4282859b049e1d2a126c8a3102a1f5419a916f0a2a105c2f8865b04ee400cb778cc8817f080c05d80a92a82356c0ba8d5d1ab22f6434995c28177080caa080a9017635bc2a485890152550410180bb1ade05d46b886f7017e325419f824d1a8e141419e424d867e02d205fc0a92a82080c05d8d6f17ca31249c296508177162405480bf04e61b841ab833f066602ec1018175049a13842a482d70b3e141429044e1817615240548203017605d4139833f049a4edc2cd8593289e1bdc38f86ed0b2606a42be8347117a231c877887922e6176c1d581fb074a458488981c901c21382290c6f70e5e1c7cb1b88bf117a226c45990ef0d0619fc9ef44318ee20ffa139c58902ea02fc05d8203015203f413983bd2d9a1c5cb828199070e152421886f70e3e22fc43094510e5e599c5e84431989a5cdc57a4273817e03f40ba80bb040602a413942d78e5e2f4434982d6849b15241264357ac1e5b221aac8a32d2d0b5ea058c80849b1cbc5f486932e8502fe05d8203015205d416b833f017e1cbc2c4824d0d265c245d38be917a2152428296370cfa) (q (ReplayFast.packedGroup 6 0xd259cc0a103891e1eb128b3904ce09a43c381bb2cfa18a43758605202e2cf259cc62f0f0f1bcc97d81bb2c4a1bcc59c94350bda09a44dc80b508820b6c19282c701fe164c379956b202250540af96dd18fe1e1c5e183dc967358940dd82c7016a03fc37982e928762ce44dc862b20221bac37193370272014c0e581a9073a50540af843d300a31fc3c3485da03a3d84780885d1ff12ce605a85970b261604b1280ff05d20c940dd82c70de6505430b862b0dd61b8c30293370272014c2cb85932876057c61b96df2dba31fc59c8cc0986f503c1c84b39873a0f74595c1e90389217681d82991e0106ee0dd82b781fe589437989b90b3202d415b85e50c5202dc97d86eb0c0a44a47ed82e7095a48d4a1d8bd4856f589407f80b50de626e415b826704d216640af82c7086e3dec17380a3057e50ec21e96dd166e1e8c035967f135601848e08786887b0e4491a833f1fa50ade174862b0c5e028c160943b0dd21bac3718605056e10f49de912f2f1a01b4256838107221c5c0a985408377589437989b9037602d407f8c8504d2099c8f0885d16560b9c05182bf28765b7459c81a9276e12b40e485c50dce54f4b2a4b39ac4a03fc05a81bb0de63214134826723c2217459582e7014626e43148605056e44ba59bc39d07ba07a40e44b2ba86a18a4b6e86eb095a32c242ec1bb190a4784b1282510de626e416380b501fe189c30b937d14b24bec173943b2dba217465e9641194a5a54603485da8765b74bf1964f0842057c38f88bf117a215487790a919b23c2c09681cb039a0e740fd8c371982309c42e8b3716561d1459c51e1ac4a099c13486f3016a03fc1c8833f0e2e4cdc91a81a919620b9ca1d8fd3873a6012658d0170de626e486a8629034a18148974c8583761bccb1289b902be0b1c05a80ff05d20baca1d83170c5618bc37586050842110409c8053039607340d4839d03f660141c897e32dbe590438f88bf117a232442a90ef10563c2c64283e9196132161c883e9166d1e1e660908c837758940dd878704d2099c31485970b261bac30282b7202e44ba59ed7bf006a069486a47a3806a0694be54787837618ba15bc6eb0dd2069409b827f829a04aa0ddcfd3081a103c21096252dae02d42cb85930e76057c16380ff23c20944b4c832505b617b4a1a96dd2fc606ecb208ca9056e32920ddd7e30e3e22fc42a8787297e06ec42e833504fd1e1ebf1871f117a43bc45f88552d322cf415b8b2b1e162f0c1ee8cc1075e1d14641910919090ade18b9067213a42948238f0d1ed250cc3c3809b00d2130417b80ef07620adc3d14b3d967a50cc7858b36a8671afc8a951e1a3c23f4e21096d7016a165c2c9815f2c4a0b1c07f844104d204e402982e905d650ec18b8fd3194a32c4b6e97e32ada1c7c41388bf117a202442a8813037652fc19a83e9069607ec0c6813d06c250ccb6f829b2d453f4e07f9625088209a4175831705d250ecb6b80b50b2e1bdc7e9964119521e1cb6e9569875e301a7e9d62501fe110413482e928760afc029859308425b5c05a85970b021cec0af82c7276622fc45e88c710aa43bc43c96dd2dbe3c2c59b8b2b0d3655a47e98cc10e8a1764b804cc19ec240ec78082a11ff12cde59e8cc1166e4422b6fd04720423c347b482991ff15b7619f8bd49c933c2480f8e490532410ab6bc0b507220cfc37996dd016a5b5c1c856dd8c0a2b7638b8adca52304dc94856d9a05a3c9c14c905aadaf185ca074c339e1630caa07c5970b26503ab68c39d038959762cf85a0aa7301842a489cea46716cc9b850c1a0423da416690669f1b3e3476695391d6d40163899004a02f028405183a6a02316242c68d269e9f3d3c80b82cb2021262e2c4898b09521b3c91950b1a18242c280cc5890b1a34a2809c0a52cb93d7e2e88fdb1eb707dc1d14f519ea2417c7af82cd20313d467a882c9059e3d6a7a8cf510596404a815c745205548d60e4923503955b262c485e0ad8b033c06d8330ad87126c302937ca18343043a290c4ad630df4c028396ad47199c5c054d98a165362b4ec60315295a6e954857a986f014c61b4bc381a62f0ab4cd3df231a1b0ab20c5490a9a33ec3348b4496574ecc45f88bd10aa43bc785965b18c619cc59551c1875e2632653c0e523812cde6538673166d415634c95c2816b1bcc4dc87710de602d439f4f91a0aa2baa63bc6eb048231da05acf91043a16643b896410169415657c8ae1159e273456c505183da048c0ae4f918ee203fc05a832b28860b9c1ff83bd073a0e4c0e2813701fe0cac17383991f2209a491b85990ee21bcc30b93df0d8603448c69051298935066228d6519220cd46a04f23a0aa3c8c14e9082ad2f1bdc9d988bd21de48543a440b58b0202d2b33c05f0c513e463b886f31f221cfab2ec40f00695056a0a8d68aad349cc315862f0c2e1b8c88c8545270a04343614f918b0203fcaf080b4882310447c895691d71595e004887aabc30cac17554339a1e09f45a7441188223b140b68fc0882305840b18ece81ff104437993af038203fca21962483773c2c64440ff88221bcc9d781bb2c1e0704b2b80ff07d626e43b8965d015150566bd8d151a7227346aa4d41a82a349c6b08d410916578207fc77107460ffc375832b01fe50cc316565788221bcc9d781bb1372583c3b880572292595ab2ec0b327bd) (ReplayFast.packedGroup 6 0x3aab80c03d2e015c461548080ae1300f403d553baa7605cc0b38fceae0b0a4c14783712325495e08c819c9e3b3c742b08f18863b495c18e570386b20512b80c2a300f15bee17e887aadeb102c260844eade700e403d56ef899a5e9ab76c80511ad551e3969546adcf0bbc19056df80a218a413856d782065ad60f38226ad470914185828cad33543402880d523915a56027813aacff355c2a48d6aac3b0434afac481011d578e31b95070fc6225c33a55d9a6d2113caebc00d002609d2ad9c06500ce0d82ad8c3130525568e0a981948f5f568c36387aeab475dac38e520981ee550c03e4bcb8d6219525e3cb052a822f2c334866f0ce62f1c5e28bb508be1c4c30194c524e610ec904865aa4bb4974b70559b8c12118432d54458dd215e42be841d0bf945cea229172aadb1bb4373853e952315442a48a90aad72f7c2a58a96aad3194424242378bea221c44f82370c3d54fe1958430a9a7017c809514780e6309c8a354bf8dfe56caa56c63d0c6e4272986c2f12619458e37f9163115d505eb5c8d6f282b1a5469a540fa6b2133c29d53e9857e02a29d8c40700960052931c06324c54e6e0f08f5ca4bf041c03581f724bd4df6051830b01d54d2e260840b08994c7608981d103394b2e23b84a726394a862ea81d724ed48d61f9873e828f07840a35233870e5452102c1d50409488e07b807ca43b18b4484521b83521bb41d151e18b125b02514ca2907091d4e37386e503521d4c9ce47098e1226fa4d8c71701be26c438786e701c601c4036853d095a1742502ca05208547062c9922297f306a41d14a2d899208ac8474a2987561972512c06f00da575a502c63d2bb1081607a8205240601ea4f7c5532436462a4d8c0e30e1e037ca0189b10ba1273e10c818e93631b6c4bc49958e1e01c4036850b0b8e1512499c06f00da1bac371838081c324cc07095a2929b1a3c441889b27aa08de8b8825105620b8a070c23714521be45fc961d00c2273c11b8a29002e009444d80e10ec626544a6832b221213bc34d89ef145a17ec34886870d0a0ac424582e3140a4d547d0494d81c21d8c4418061139e08dc5fc8a2901c601bc013894d29c2289437984ef13de547ca9f873f0b26281424c9057091628b24cac23717f228a437c871d118a224407089950d3628b42fd86412a3e54fa4cac23717f228a437c87190e3a232441589b10ec601bc361831723820e444ca51c1ad6a53f2884c77106561b0a51ec77106564852070c23717f228a437c871d117a43bc44d8061139e13bc4f78a3d1452038c070807100de01b451686bb0bf61a7488486910d0a41742cd848b2a7e4ed42858a04846f47043378236a38301c403786592a5a1a6c51e8a2d2432232c45f83ab11361c4c03780710cb21a6c32d95190dd628941d082b122e146fe32893189edb05847b642d78ec60b5a2f2c0bd0bc925f6347897c94b3164c52c51718d1e578a8acc68f29a542de0fb90b6808703cc021513981e24b2a897c58f246544a639794aca237059495050d5860244e23d4c09d0f5121de0328876a11f18f48ee85e8a0eb02648df502f89e6126a815c329064603aa4cfc5870fa926764cf9269263e267427f83d70d6d407602e84409fa7042c90646b78d6e4e6a7d2c309282d0f2e1e683cb01d53e462d996309f1b3e9478481631f9d237646e94ca9ef7167c4574f61816657d278dc05301213c0604f80a50979392685c8f151e363c9a6a0c1590a82579429f4cd982b20e020cfd3d1291104ae8ac819f025533060a993bf19671bb44ee4cb188c61acc7eb4c7f8142028c06c80db26265fb213fd7bf006a04dc0d2850f04fd30de2c2858d196530262c2858d13d917062c985c0980f48743174bcf8b0a4ec259ec7c30f212cde2c98c3690bb193c377478784424d422e0cc090afa4d2c0f880ea887b16242c68ce0856f1c5432d41bb980e446a090d023205640ba07fc60704ce18aa05ac0b5298a048421b85992c4a49cc13382690c0603fc379873f03760b9c05182bf09ca13dc35e8a9500de0a342e087a2837704843798f7a824302d4b1280ff02425314939826908821034301861704ce1bcc9f481bb0de64bea090c0b50c065314b12927304d21104206861704ce03fc3798027005a4fa409081bb85ce0afc146959a82430cb416d91a10cb6196437386b3179e435205ac1bb056e1664b1280b501fe1bcc4dc843d10ba13dc11381a103d2072c1d18121280110f6379859925f60baa15bc2b7016a06ecb1280ff0de626e421e878710bb07340e4811f28011e1e62f924e887b1bcc4dc82eb0c5e452c3158cc30dd65f440e681a11fb10ade2cb873b2d3206ecb12843d04d2099c15b80b50b2e5f1c19685970c524e143029403167910f631782b7ac4a06ec2cb873b016a03fc37982b704d2110430b9699081a0cb419282db270a423a15bd14b1986164c2cb8581072e0b1c17482eb28760cb4049843d056e55647c890431e12407c7d2813105322c9215bd43b0b2e0adc0e28bc31fb110f66529170856f165c0da839f073a1f1c8288f8d1c922174ab48ca883770adcb1280ff0f0e0b9c15f86f3137232c41758269047e50ec05182b1037659f405a843d2dba2cdc3d1850d18fe06a452c84972caa072263fd011282a350463f95b120ea40ec14f908c99631e1c2cb8c858e765a6261bd44f034e)))) (q (q (ReplayFast.packedGroup 6 0x1e1c95b8d8c841f085c1a486f1025a1b6428f85150a3a2ab41078aeb2fe61bcc5798a8704ba244436d86df2cfe2bdc2f9862111025dd457393090a764ce41cb85a0a673134410e86e10b4203ac9f494f6a6131b84378845b1cf60e5ca7b821d27d203aa107c6f1155a1bcc5798a8704ba244439e87392612083cbb853098e7a1ce437884eb0b424ce41c9915d044217bc1ff83c526ed16863798e711c4a017c1388033088e13bc22243498db2085c37086f1069256bc47b8aa50a3e145428e854d2f0a2a7c557978b0b3616cc55185a124312426815974a8693153428f89090db2085c1a493090dee504456643499212085c27c85150a3e0d24b3f8884af1b0e5c73d49098db2085c37986e11212147c28a851d0a9a15245648ae52f0a2bd490c978b0b3616cc2d08adeaf171b6c36f97830a754c2625793092f0a2b42bbac85f0de21bcc57985f30e725624a97819915c21cc427d94512e16166c57e96a52ee949ee93d934aae931a5cba457858e7a4c7c9349453062a2b9c7e94ec7844217ba1a4c5f30df21c7476388bf0692220c310578388fa3a32bc0c1df1eb95dee39e873904265dc62df85eeaa4f1a3ca93576d8d6e49a2bb4c5cd2661503e57384af0db61b7ca0780eaac6f1bc465e86f3290e0984ae9d5d31ab5552637986f1289f574c67c51858e7a1bcc00c802d013e033c06e944f088a5a1c280517580a64aea6c1c6f325753606378854b02623112573c6db0dbe07ac0f3853e910b15242a88ae690fb1b6c36f81510a7e07ac0c7484d866a0ebc8b146d9825a1cf4bde45dd8dc2405a257c6db0dbe552210bc51f04171bcc10b820b0a9a15242a884af14f22a04330967f150512be09686db0dbe12bc2a0806d0bba2d1410d86d88bbb04b439e97bd0de6177427c978716d51b6639e97bd0de62d1c330887d169112be39e86f30e7212bc10d85ef039a14d40c78633890253aa257cb4516d6117cbc3420b842e1474096873d0de61bc45928b7902622a1c3198b7f0cc617cc5a684f904162dc427484af014e13bc0e68b5b0d2a1b6423e84811b06366c43f8ff9110e5dc236cc1fb0db61b7c2a0853b0302166c6c09174895f1bc449f86f316f2250c5928739230a13bc5ad8695095e2134442862304a20984587926f0d860c3c17146338de22c940988a87127e250c09685dd169a151c5b8821b10f91776096873d0dba1b6c36f845f0a8214ec32a865b02a21b6210bc5dd0cca19bc33882170c6658dcb3fc6db0dba117c32a86df0a76137c2a081f50d6a13f4bb456378de249e657b813118a118ce332866f0ce2085c09686f30dc21ce437884e909fa13bc5d5863314be082c07592790d8649c418383a084171b6c36f8151041659fc2a052798de2297c37080eb061e0c541d046338dba1b6c36f845f0a82195432d815302a218ca10bc12d0dba1b6c39c86f113c6308c4f38d0d02622b3c43e820b042e35fc7eb86c30cae118c9364d7f8d6a3f4a43ec73d0de20734a758197031e054c0a883910e72040443e846322ba03ac525c6b50d8521f636e86db0dbe14ec32a865b09a218ce35a94a28bbb04b437986f10bba119c2a7854d0a8e11ec5798d5b04364d44a7584f3087e366a2eec51d0a2a04b439e86f30dba1b6c37886df2c6e312c5258d07149e04c457985dd0a8214ec09e81f502a618cc32a865b0db3137c1899769020259540e646338de21bcc6258c97066a1ce46b5975704fa1c047228d7f06c218cc36c45dd8de21bcc39c86df08be35ac2ee93bf2eae325c13e91191c85177637886f309f2356c2cd85352cfe07ec10c8cd3090211f42ee8d9b10fa0aa493c567f8902063ab1bc12d0e7a1bcc2a486690aa258dcbb685352cfe2b2467c821b039a53ac0c7567f8cd259fabb6d76d2cff117cb3f576d8e7a1bcc39c8ac919f25dae10d85eeac6f04b439e86f30dba1b6c36f85410a7601b40fa9637159233e468181530b76195432d821b039a1ad408094a2ac6f1b7c36d853b0a8207d436e84fd09a25da4b1b967f8de61bc427c967eaed301b4096873d2f7a03aabb2c4630a795d7638a838489e31c0427847618ec21c143615757ab62504c361514383d607948a1574d84b654a22b9c31129f5106e20d85730941092e12582c4ae9309843d749f593ea572aba1c2c1074d58debc1865486e70dcc14655d588be195281cc25d0f5d067e0cf80349f4b137c7d2501b8e1e173c3ad500d884e163434a866d2ba93d6e0f88f5a9dff142cb1b45778b2215da76dd00d1dfe3b6a806d00d053a0a6480d500da01a0a8c81c5339a6720e5a777c2a5052e3bba8b4c23d26c10c76b8082a30639296e37b869714b51c1638292f922d155962cf9564ae7f010407880ab0d325692890c5492241588eb74854d2e75015625a8055271d5686051830f1fa5562639e81c6aaa30bf4142553189925682a5cc03f080e129caa890dd81de01f2865d015204241f414b9046a02b4054152829b2069405680a829f20151d1e2cf90ef10be588c3a350c98e5e160cac45059aa6252e282bc10b0bdd413e8279057219218f486e504fa196413c31a9058a19718e431b90ca9f7718e431e8fbaae7b007c04757299e7e3cd47a084c904561014234908eae4b2de45928261161d5c8e12c825b18952e265c48bfd04b22e9a5c4c25d04b62e22b8eca4f12be09844c254a3a946) (q (ReplayFast.packedGroup 6 0x293cb9d8a5f1d5f037406d80d90042033c05180a129463a961d38c158dce4d72423cf330c323cfa1a4c349108e1c2c067801922fe4722423c84701423b4c60a96cd1385305606d80d9014602841ef9312908f548c5278847128619948ca8a5e908f548cbb08a5f0e221ac432c865506f23ee23e5c0a301420f4cb29434986921ca605180a125fd110ea928ed086930d2475780db01b215bc22183730c72297cbe4916d07b9123606d80dd0d750dce06d80dd0d76036c0158295014a3ba405183728887036c0158295014a028c221848d1dd20dce1b98ef10c6a295a221c443091b18e4a918a5e8887036c015829501423b2406c8029091a3af40ae844302263acc0be8ee28887036c015829501423b240528ee92f921d54776856103ba110a246c0db00560a540508ec903b204640528ee9091a119c9a593f110691236246846f1dd51236a9189e688870294774840b09820284764802d003206743e287cb23e6211c226848d08ce11ac25184431dc915be373901686e73b7c3408ef08693028c05083490dce0e9a1a4c3490e523a9409e8c152f92036c015865b06e6405a1a4c0a50142529476597c91d82037406d80d90042033c05280a125520d242b787130146028476186eb074d3b0e06d802b0cb60dcc3774ec1814a02842c7857d0dda405a752c6311d5e3b6477387290ab60294761840b0982027c752802d00320284285845526c620d422388412b023b02394cecb01ba03643944ee79d96037406c852f1dce1ca62e8872909e6293c757802d0032111c5008485085a279c2378f149dcf037406780a5005a0064050912f26c6111c24285009db3028c05083a70dda1b9c29d472981ba0364ab085d08e0f1c1c3944ed38142028cb294ecba32a3b2c3928a69014a028c77a8f070d621a047874ecb8d62036c01591d50cb13aa67548ed3059e3bca757d5b91d5e3b2c35880a31dee029478c8f210d0229a2765ca4f1d9613cc27c8a011e3a279c2148f129d5f027c00c80a300563b9c1c482711db20ba404f8eaf01463bdc16696c5123a0a9477d4ee78c62036c015828d1dce0064ad780a31dee0a6cac691fb23dd56360518ef7013e563475755b9ab725504bb0ca4f2e7719944a14f1d805a00642234ecb949e037406c80a5005a00640508ecb255217442c88a01088e10b47894ecb81423b2c0528f1d294a2872b04cf210c6e3b9aadcc93b01b60064015828f1dce0a6cad7c2711db15626337825d2c124862aabd73b22b150f63369622a4631cd481cc66f2071395621691588b7748c4458445b8a7e136c2a0421783d21b7436d959d08b603ac23182171149116e36e86db06220c5432b43498e7a4aa405080ea842f4bdc32a4143847a46fa05dc4af042e39ec1a485bb017604b436d86df02862b9c2a0845b1ca94bb644195570daa18828c2c45b0a81083e34a87ae828702ec107818b25da16ec0af82170de236946fb8e6b0076044407b81429cab1cf408497bd28790d2610b820f017616ec2578349230a39520a1c07b0f1e1ec4bc081431d060d4c1f68390a30b37dc36d86df0de214fc2a084db15ce1b8439c810b230a503ca1e86c325ee0c4c74183851c960d640dd543d8db61b84378941b07ea49b4adc52ed8b760d2405d820f042e1b7436d87390dbe119c0308ae70a8214fc26d8e550316369423b8e8d0216461488c8d7f0d8649b432b502b8222050a72ac12d0326040c04780530a3e39c22ddc0bb041e060410b8e7a869302ec10d820e840b1beca1e96e08177085c379851f017613e474684f3087d02ee107812d0692063c0a980bb040a16ec3788cbd04a2147c107812d0692063c0368197042e1b6c39c86df07221774bc181510a76134481583ff05c60bac08093f68b771bcc37885bb0a92312c592825b173516ee3798457963a30fc12d8b92840b083c0968349031e085c37981532f0a147c10b82050de613e47468e3300be4bb42224205841e04b41a4818f032e057c22b851f0bba1bc41c8812d0e7a1bcc0e6958927b202cc05c82050076366c6c792ed088d115e37880bb197a083c0968349032e0e441ef851f031e057c10b873d1b4a00ec0e686f327b202e429a8457088e395205dc51f041e04b41a4818f032e057c10b873d0de61bc40999775072217741ef81cd2b1216ec05d978b27b202cc05c82050a6a3954747c40d088d39563798e291d16384c6cd82e104e2075c731823d24720a74721420580da1bcc36d87390dbe14ec1028e291c26366c743923f05c209c407a8e5507fe398c11e847105de4bdc72195af1d1d08161ef86f3088e10fc019846704e208141f59760af171bccbc2c26d1c6502eeac4873d039a1bc40cb83910de61ce4bc283ff2f1602ecb98578b8dc20b741d057858de25e141c85761873a0b8ab98d7612e622f62bc2c3eb04a20e74713c2e3015116ee2ee86f1072201b439e87390bde389c08085bb17655dd6107812d06925dc60a9818e9c4f1ce4378839107fe05442ee806d0e7a17bc2dd915c840b363c70382051c4d5d2e310967f8daa0d2aad7c29d2a614ce6184927ea61311fc2a04349841e085c1a481831cf50d2636d86df0a8212041a44d818de60144138823f04da53ac2f682e68db31b6c36f8540869304b439e94eb0399083e10782170aa20d222d0c1a92d990d260b8816f1b0204b4378978d0442) (ReplayFast.packedGroup 6 0x476a057c15f039e082c4a78145015e371423c8d84929f362423c8df6815f0114210820b08ce0cb416387b30f3a251c21380af116203c46c6821325d1251e3d9879d01ce0364038873d064a0b1c25184bd015e22c420a80f11b1a4d640f294268417119c196808f009e014c4a3894f1bb6082c744494f858e0c94233832d011e013ca758d8105d2251c23a808f003e0064027809329d61b7436d86bf11724ccc0a886572d460d4c6e08ddf15ce37d49ab8e16928f378449ec0bb1d3924de02c8d8292630bec9fc492f80221132496c92d2042411c14c8f0c925b24b4150829b1dad24b680582a71dc524a61d381ef0741248e10985ee923f309c8ab491d98ee09b2434cbfb174a098464544bb820212ec9c247f385360a8476e47c98a0a4ee42b2470d8ba23b44075469f9d6a1a7c75d829d1f351a7e764829f1d65110e76d869f1d4a110a350cb1509da2cea34fcedb054a0a9c14d8ee089571a545da4373820a09be029808e82eb041404940218056006406780db00421c640ba83730d3e0b1c198826f12760a3c394826b07224052137c69f04de0b1c00c802b09551a7e137817506e61a7c350802d003226ec2ef8c7e8d43027c05196b701b6036439497c9291e0eac1ee83170bbe25dc975899a8d3f0064015826b0d3d177e3c285de8d071a444344373a46e3abc137417584de00640158175246e3aac80b4175804219a449e81750cce24b4277892f09161a442fd83730b0a00ac06d8631051e1cc40af80cf014a027c46788990d0a5b5434d8637128e413c7ab87630d8612041988ee9058e3fe22efc6030d621c342ef86548ac711f4314426f80421f243379493123a09bc0ba80210f921614a4987f30cde1cc405186a112524f6cba9892284df00843e4866f123e00843e4866f014624f406780db29260f7c198802b003209bc48e866d0ac605d4052809f04c23d3c24584ef0d051fce347869712b11f261b987f3246e1f223f9c729004224dc00c802b04e21c6406d80cf051a0e44865946f06611f26a2380a882eb029405087f302ea04b4010896b0f9209441a8880f10b6253ca2e94c5142219a4498494f825a00b421097eb140e13cc27c901c8f9300843e4946f2c4905d6a5081748fe7164c3f844178d2a1a4452442398dd21b945e54175804205d427789cb0ce624c20bacc0913da08e44b583730042086ca24817528de0944b9a8691142905d601094491812105cae1817514451f26505866f12611a8601089730cde247a1b9c37328e519f62cb92b286e70364067867d06e6089a34fc021123a19bc334894f24e6254a341c02113e619bc497467dad1e008427c85630ce619b449b456380422764337892c895709ac9394417a90652545e343558d2a29021a4c39706fd0aee82c95a8804300a4aa08349004228742c9867c8473027c59c402186923a9c06c80cf2f8a5504010855b06923a9c51c80dd01b20284a3997c907da0f0c53785d11fd90086aa08ea706921cc42ad8a3901ba036401080a5013e00b400c80a30142261439490172f965f1ca3989a706660eac1e183f107da29bc2e8859f115e458c83d90a31ece419447193ff0596158c20b87c904721a0c3f982ba86933a9c1aa834925a61afca4780a8869355041aa8a691d4e28e42c4815f0692166c7658a5f28b614d42fd8a1d0a0a3b5476c8a0109161a4476985650c6e1a7c3508865109e1d8c01680a501421b0c8889119095212ac2168a4f0c5e50d47f38ee91f9203bc83a4ed99d960d240168019005600a427795009dab55041a4802d28b628745348a5f0bf6006401580292a02166c34d8ed309de2802769c48b0d2250c42b24ecb86aa3a9c1a48ecb0d62177e37980cf0ec65314361847d0bbe4ba2765d54114d23a9c51c83491d96293c052802d0032028c22f89e7088a151c21590c520d61a0485f4ecb8d620d56aa08ea7069202940508ecb06aa166ca524355aa8229a41a48ea71d963b442c883549da3037406c80a501425a6a1aaca3914de1cb42c48a010d223b4422f835514bd3b4606792e89d9729a451c8a6f143a167c2828ecb220a2802765c5050b3e16647808ecb08fa151c4f34ecb8b123c04210951c9d930a841548f949d87027c050818703913a9e75394850f0a3b06016801918fd3aa614686569d4f0d240168019005600a427c95008adf00e433c90dd112e1e621a4c56f06913a9615082a9054e40221a4c349290a0dce91b80a886930d241b98ea50042036406e80cf01b6528c05180a1074e30547534ea58042036406e80cf01b6528c4a183310722451a1b9c0a30142594c06d80d9014602843e5931286931ca41b983490056489c752434986923aa4757c019014600ac05083a71d5709ac375862a9d533a9c2b7c7690ade4592753c09f0146269c52f8943130a1c0413e83352f920eac174835d04a249721b9d7c91d5e0dcca4780db00560a5406c80cf003247241358ea707ba548c4a1839121953a9e015801904d6036c14a80dd07861cacaca89a714d226144af8a6f14be250c12c869d2e3d0dcea478373003200ac1358ea72a46257a1b9ceaf2f92036c06c80a301420f741d383730dce297ca1f838d07da51ca752c0a301423a92753c09f01463aa47608ea705923aaa760c2cb059a3b5275ed1d303390dce06d80dd0d7600ac14a96090c720dca1a4c3492a82))) (q (ReplayFast.packedGroup 6 0x36e46e187450ac2354a4c2c32b009611645ba82c701de2614a264b758de2057c1cb9401129e05c473b4985908a116416d89730de6517403183250656128c4c28db31b761afc04d803f1b8a371cb5682fb1b7e101c59c815f00f61e3c419887b27ce073c45c8dbc96731bc41cb8db6930b128c422845905b625cc378832b058e5ab44c284a7119a057c1cb8e70930b261437883971ce91166422832b058e36c40578458930b057c466496b8de25982422c20b0fdb0b7437081b3074d082e192832b041603d40778e07245a36ba22cc8cd0de2057cb30420b80c60c94195820b08b2381c709922d05b600fc4b98e0b1c2e1afc70e82fb1b5e386c7098d7d015e1bc419583170fda21142798ca92a92185428d9776908b5ab470a84a70d02339a3f6c6bf1c3a1bcc16384ef09d25ab45d5845b1c2a073c26284a7224d116610580af0d7e1b7436d832506560b1c3f686310cae195403784cf08b62114277845912d638a4744922d02e623346dd496b839e018c01f896b05ba0b847108e351c5e0bec4c281731c5a3ed403d496b80e61bc44b5823d23424d5402d96ad19760e5c4a78e771cea36dc0b68ae7807e4b2a4b5c2c71c5e36c40b988cc908b073c1638845245a08f48d0935506a6056c01b805b12d601ec3c787910f621e7459c814515ce37c259ccdc5227237824b5c17312d52b9e929878f0f221ec43ce81451b9244e46d54845839e38cc71488452d460d4c0ad8de502ce05148db9252908b38d437982e91c420bec4c28e2d080e1a04682842d10891fb605786bf00c61bcc378832515ce01bca1a828f287638cc71a8033045238843f693331c5618d45ba47ed8d7e38d417d809b058e13bc27496ad08b638b40e78681098a1fb2573c20b015e1afc192832b15ce48b416d8973174a2ce4012801726a92e9699982171d1a25dc7508e4b1cb63a4c1a984050992235431e91dc842f1bcc378821716eb34345a4866f1a052ce635f80af04162b9c16d86e109d224a422d4ae78de638cc71a8e1f1c5218dc1508b75169213bc2168b56841702bc35f86f30dba1b6c192820b087e11f432a88b1051e58047198e351c56387c17f82a12a6122c6379801d25291e8617f82a10f41116e379832d24de49c404f945e841702bc19582c7094613bc25c8a0705b638cc6d8803911621e7c3c9820a80971bc4195845b009604dc1cb44998a922d12025c0230052012c937845b023e1cf4370832d065612640e482dd074d126609b84eb044d012e02586f3280a389401e845b023a37b40118029005e1b6c3708325058e039c24c81671c1e506c0de837f1cde36dc14680ef015638f43cf829906b21f74829449981ce116c08e8ded023e37fc0ec86f3280a38940258063021e00c400d8023005200bc39e86df064a2b9c0fb941b1cf215e46ff80990e7a1bcc0e482dd017a394c2238499045a39c473a93b10ac23af2573cded0db61b841bf8e6f051a38f414c822b245d116e19586f115ce0e5c22d8e7695cf2b9c37086df0e7a3312573c32515cd2c5612e8c2295cf008c01486db0dbe22e493f814d0a8928e61a980c70182077c9948e7f06d2391a43ec6f12b69116e0258073004600a436d86df065602ec4a7887d029a116c937494f8de20e5c6eb41498176375a025c32d0036012c195894f064a05224ebc151128f3d6c29f4253817637420a4c01b011e008c01486db0dbe120427480eb0292150210bc2170c6e18e474a42179c9a18d4722404b86560cb400d894f02be1bcca02810f005e0c946c789ed06a6052c6c486bf015e36946d382171b1a074c09f87b9235e012c129828f1b2218dc14d950684a71b7436d95d48097043c195832d0036253c4f6814b1b12057c1a98325015e085c6c681d3027e44c46d286bf00ca1bcca028d8f006200a436e86db0de211146cd804b0c3230746838b4713ae094c33480152762340c2118d9f0caa338c45c84b5128e361210bc6bf1b4e369437994051b1e006c4a78031004600a436d87390de24d646d18757147211146cd86191a12341c5a387450cd2366410b8d029473008c01484e92ca928560c38a0b9b4202ec6c349ed8de20e446cb494fa39226ea105c6f100f601f40af82a72cc102be057820b129e3a34743846f1d11253e105832b015e253c23386f30de20cb4abe843f222e139425c89ed072e281c938814f0db1281e37982e912e62eba4f9d43b286a0ba24f6ce731cf611cc6cb494f8de20e444bb8e731ce211cc88b8d96841702bc23386dd0db61bc4192832b0d7e082c1c88e711b06446400e8ea884170c944f680211172082c05784670656253c6cd89bb1b06017443e494f864a27b401088b913da11ec0e78353015e0cac0ad896b1bea253c0a249ed841602bc23386f3064a0cac1638e8d1b4a25dc21f8d83126e1afc03184a30962006401b8dc51d423a6445c80ef098a073c89383d106023a0a057c0af08ee272e23c8e9c9337132c46c40af815e36941058e9308d23a72057c6f1065611ac05783911ce6082c6cb40af88ea11ac748835300420c94195820b0d7e22e44cd89bb029e02ba4ddc6f1072e365a4cdcda70de61bc416e82e11b26363c30c89851b3e1a045bb86731add261625a969e92ef1bc41c88e7a92e700cc00f946692d71bc40af83971ced253e23382c708f6253c6e089371d11253e3d9879d01de) (q (ReplayFast.packedGroup 6 0x4abc0c081231e5e076c96a8f3c80eb07440eb81d51e5e3d1c79e905102be060c29a8ea31e8a3d04238807523e61e4ca8840758a5e14dc6d4880300ea15cc79a40758a6a0e7479b8f4120a2060c7518f4508e2057c03a8f4b25860f7c1f58f39053a0c8203ac0752852001c9a64075899218f4119809b05fe01b40338da9211e113c14e8299106a20ec8f9883d1e723ccc8d7879911aa0d4c03a91f50a42057c0c0934f00f63cc479f803703a2075c0ea8f2f1e8e3cf405081230a6e14bc121839b082600d203ac0f500ea3cc4a89810f255d14868288f2f03a2076c7988f3d0212148499f4b399e920a6c799930f1e75294e0c18f3a9473040c0bf8092942b18f420284c908a9281e11682b585920ad24f9d17b24924ffa4f6d76901d52776b1c9558827f04fc328831309ba22ec1ed86ba930b1a5c34a8bcc929f0f847fd49478a5a14cc8c948bb8ca256c243ecfff1d9a05ac7de47ef8b92061236cc0f523fd18ce548956a88b74f444ee425382b6068e38b853e830b164c0d141498ec6406a09fc6510626137409f87630d7504fe189865109ba406c35d404b865604fc026804b1376363450a813f1b2e012e025804d0de20cac0a483970316373405d8e16829339dc0a4804b809a012c19692df2d2a0614707404d827e012c196832b009a0d4c4f68253009e5a540bd808f0db61b7c94e4407880a4f9a129c32b0de201341a980af8722375c05d887c809b012c195804d015e094cb4a845a84a70134057832d04a6022c170c1491ced094e0fd804d015e094c3708191009e0b8416e975085c3098c39e86db0dc20ba40e496a3073a0dfa057c1fb027e0cac4dd87ef0329013612981fb027e1cf437986f106560e5c1c8836f06d2057c0268d89031e366476191691b1e02bc16382dd1b2606dc11684071b1502be35f86dd0db60c944f9865511721b6c37086df128d013619586f107220e5c12986dd0db60c9498b82e11bbe1afc88b80af1bc2376c010804d13e61954144848111725b7cbbd8dcf0c325522026c32b0de20e441b786db0dbe0134b0e854085c34c5c378832b04a60e441b4836f058e02ec6fa86331cfe22ec16e82e10f66395c71791f9045a56b2131c6f32525094e09f82631b22391c71e931704a5098e13186d90fdf0cac09f89bb02a627b236cc263065a0cac045845b0306375c131832b065a022c22d81831089116e3788397129d098e36c8263027e1cf436d86e10de20cac163845b072e0e441c287ef1b1236149ab8d871d8601c436f92f9277d1fbe36d86dd065a1afc26784810cae023c3f6c01f08c918ce6e08df526ae377a22dc13f0db61b84196832b058e0e044f68db71bda4d5c6eb804f2be9098e09f86db0dc20cac36c8263070218cc4f642638dc20b8416e809f027e1b6c378832506560e5c1c8815f070a098c45c81ef0c6636246c98da51b160a6c96042639b1e4c5c105ce2f0176373a09fc13f01ea098c19586f107221fb41b5836906a60e5c0af845b05ba082c05797090f1e1ec48e587ef2652031c14c91ab028a37a23f7cde7117647b46e881b71bf504fe131832b0de20e443f68369027e0d4c1cb815f08b60b74105803d1c16382414c91ab23961e3c50347ed827e0cac378826307220d4c1cb815f08b60b74105803d00e61fb451c818f036e1fbc4c282a71cb51fbe22d80730de20cac1318397027e082c16e83910fda28e40c781b706a6057c163822d14a603d43f74a539c22378c2038df88fdf116c03986f10656098c1cb813f04160b741c887ed1472063c0db835302be00f43f78def1c024a041538e82880f101c8e747ef841608b4378832b04c60e5c0af803d058e56b43f78793015e01ea51cc35302be05f41b78dcd1ba637646e880f505f24ca23f6c13f06561bc41318391072e01cc0969770827f098c378832b072e06040c3815f08b604fc6e481b327de372a203c7b323f256b209fc2630de20cac1cb818107220d4c0af845b05ba082c01e80630176395c6fa809b045a044451c813f0f661de420186f3017202f42238e89080a101c748969f1d2d098e22d87ed08b6012c19582631a66253e4a78845817639da131c20b108a057c70780f50416116c16e8e53045a00f418b82c700f21e3c3c887eb0f821f5c1318a53025a06dc6ff95ad03a248e41f1882510120d3408d819a94a701cc0cb4a07815e01fa4c2cdfd1bd2382c07a928092e7074c0a24845854e39ea22dc0af041600f4378832b058e116c0af8397167203bc73d82a7240a437222dc0af06560b1c22d88cd1671116e057820b04a20ba4196832506560b1c22d8845007a1cf437881c9119a36bc07a807b0f1e1ec41ce8db903aa36dc1c8817d06a63704a0f8daa908b028ca07445b84160944174873d039a028c1968325281d116602f8446842f136424d420b908a116416d89730de6082c503805f09de111a105c6f308b25174422820b064a02bc10b845b0d7e371c26584c91b8656ac9ac445b815e0cac025845916ea0b1c4664217908a116416d89730de65174105873d0dbe0cb419289850d7e371422d8dbf099a5ab425084ef042e07940f58578842f1b7436d88b924da195410b445b8d7e371c16d86dd1b8a36cc379945d0db60c943408ba5117236f432a8635286a294c10b84e908b52e966e3873d0db61ce436f81e503d207ac6d685790eb2) (ReplayFast.packedGroup 6 0x1ec48f68f2e89ab3a8c07a8f3d039e039479c82f307c20aa418e835325b647aa18ecea31e7a0f8417980f52a1a3ccc18e82c705923cdc12282c482533a8c07a8f3d039e039426a87a51e5e07c47a3874502523ce41548e4511ae0d4c401950d0f265c0479941299d4603d43d28f2f03e23d1c26584d51e7a073c07280df01b2018c6d488d9054e3ccc79d823d2a1a38b4a1a835306e20d947a0864b0dde04a46e18f3f24a650dcb2b878e91b33d1c2658e4d06a6468479988d92d46026c79b4e4d9e7a3d1c3a284cb0d3603d40e791eb10e24354318936b286a251446c8f329c8b03d41f082a9254e0ee271ac0e50ca250ba716c0f5039e11cc263883706020bcc7a58e2b8d7e3ce23d2c4d5039e3a8c04c8e2b1e8218d426484730efa1e94153823d1e6538ae0fd813d033207e46d48947023213540728ea30f4a13147a18e2b082a073c07280df00423a8c6d4950d06a650dc79f805f2232404c9e8864b29111e9608c8099039e03943d244d581ce034c07280df1d46030c17d830105ea3cdc79e8f39048a533c0f981ef1e623cb4797816709aa38ae799803d054e4a041a9828c89ab0f448d0428780e2008407593f705da0c441838f371e6a3ce41198287050603dc3f18821224a1a0426a8f42933707a40fb8f3113363d1a70ec245047a0c44305802b003a002c8e4808f1c3a3d0422e847f1e924c943168847032236ec9918db69c3b182c2258fd69b1713a493642ef8042385479e82ef1b163cda70ac2f306023852177c2ef05f6385679c8f4b021a134c9364de99e5a0c141478de9020a023c23391c902be002c7988f4906a6445cb0e86bf1e7e3d047a5840512e644cc9f34de99e5a0c140378f3b06d20d940298f3f0c62002c79881051e920d4c7a2847502d237a404984811e8225cc89992aa9bd33d240298f3f1e8a11d479e80512ee6211c01080870d7e23447a58d090e8a3d1c94f83a29b47042494b47b59e7e10146d1400b8f6a37a47a0800b1e92008403591171e7e101479d9285223e007400d88ab1c2a387498c8da31e95387614591789c2b3cec88f801d1e92445c94288470316002cb5190c305225dcc6db47b59e761ed46f4800b1e92008403592851e660a9479c830522f11ed60058da70f6937a679d8103031612040494dab89025cf4888400b9e6a3d24081800b1e9637a479c8dab254a024c8e48f3308ce014c14d8e149bd336ac6f48f411e920a7c081809325ae119c23f8f331c2b211caf1400b9e6a3d2408186bf1e7237a47a0800b1b56024c96b847f108e18bc6db4de99b563d2414f8f45222e3cfc202846f0c720bc496b8f3304564b8a604c46708f211942068f3e80171374081806b0146533c1878f3d01d64a5c17e81e51e5a3cbc1ac917b0f7246bc005822b1bd20a02143c0210c7218dc7a092cf1e95002e6048f328013077c0328359001247d48ef87dd001e0a1a004c009001647f22a3cf4b0992132c2628f411e8e3d0c7a2845f227a16cc2e392b5194a1a8c7c88d110a8e35926fccdf90411382e0e981d51c133cb41bc8f3c9c030bbc164831e9bff46dc9264df982be059c0ae8f2c856b0bbc15a4ded88f603dc3c7971102e628560858f30940f0bfc0838ded142a3d042678a071bf237ee31b8f48940f01ac3ed87df23f244c40a2920106b24fcc79e80a1251607bc9fb8f3301d63cdc1838a071e7137e6a83928b1e651ede008801324021edc1414a159bda0bfc31e84c91bde50ac50a84551e863cfc20184b100a611026f7c839107644c48d79201001e0a0a6f6c4670902120c7a08f3f080a132450a908f1072003c9624de780d63cb40e98bab222e3cfc6f684811e923d0429e829f142a3ce441c92f91bcd37b6083928b1e6637a614d8f489bcf44c4b818f3c9bb301ac08280ea9ba70754179887a9ba3026c17c91f49b97060479d4dc785e20bdc79c92751e6d370e20993ec9b7f3cec1b78f2c9b7b18e47a44dbb848a08f41744db9820e0074afa4db79e6e3ccc79c82e505920a945844daf87ea3cea6d5c18b1e75369e1b78f3a9b4718d479f884708d64f9cb8b86749b3f5c4c0474d9380fe0a841538f351b1b54347994d8bad46360e1b48f3a9b03026cac74275820e09d4233928a84eb09d407c8f3118134a1479d42759e920bfc264863d1afa331445386af1006041c03595d90642073c1d88f3d04ea3d1c26893f7181135f614f8f48998b18f426491f30fba113c00985e898ff3cfc63bc4b12ddd302679b82f7046618f414187e318123d223d0c0f903ae1e82604c83d285211bc7a24bcb80d6041c5e3d2f7175700847a44a3994723cdc8f787e310421aac3408f430aea44f251cc4db03ee01ac9fb81031e62074c5d5427585e20a7c31b827505061f8c41e84cb0f4207840eb8f2d1e62114c7a08481147109d631b829f00420bc4114800b000a08cc79b830d058a0b1c1ce831f1e5e200c3c9807d1d462f1c7a384cb03ba09d25e3c30d24bd1e8631b829f04ea026c04c8f37073a3cba13ac2f100ce09d487f822904660b1cba28f36800318dc00087a089ab13540388637053e4fdc79b823323de44ec8e582c90f1e3cccb4f84b11e7e4d4c9638ea2976b3cb429a8f468003000400591b4975714d479647e19e5a501c3f04ba580ea3cea5bacf4508de3d2246acf3b0ae7060c751852188e23d1203ac0751e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c26ac83d07723d240948ea3001a3cd40699117011e135400f81e489ab04a475181471e7220f41dc85ed112e3d2479f884708ea19d21dccf4902523a8c0068f3508ce12042418f411e7e18e495541479e9204a4751800b1e62003479a81cf053e0bc407c814708ce12042418f411e7e18e420295d925c221c20f2c6310c7244447a04147801a3cd47a4829f02523a8c069911725163cfc423862f168e11d47a241299e92003479a82a1077203d479881e703ca07a47968f2f1e7a0d6426a8129245e1ee48988005235e1e540a386312aa10ee61dc800d1e6a0a840e7864f1e8218e423995d905fa3cf443b8245236e0202327c4d50c9d21de0f481f31e62059c796464f90ee3d0c04e83b91e8a003479a82a10c9e3d1c23d80810f1e1e4c3d89421048a3cf2529c2a105fe000243bc415001a3cd4150864f01ce44f40d694268773003479a82a101ce03143278f47098e130c7a08f43082a0ee423384791e7e12c48178bc2877303143278f47098e3d041dc878f09aa0202327c00d1e6a073c0fa81f703d63cb43278f3c90e3032c0068f350c72131c1428f4703ea07dc796881f86b23cf220dd30709410ee63d880c5001a3cd40e7841b1e7a0ee47a381f503d63cb4327cfab1e61106e0f481f303de3cc479693f302810ee606280cb001a3cd40e780e70b36130c7a184150fc207b4a13424781f203dc798800b1d4509160e781f303de207c796415585ea0c820a3c07f08f211cc79f91191e8104a60f381e51e5a473c797400d801a04a47518da70c9d04a626a8147001a079c79880f500c607d47a381f31e7a04a40e780e500f21e5c3c9880502aa0a34b51823d1e6e3ccc92c8dd11e72132c35f8f4a82ab369c0064147801a039406f80d91b5200f401f8f331e7e08f4147828d0e2a0ddc0aa8dc2801b04a479681471e960034751824509aa106c438400d848e3d0443b800c848f193c0a380e51b720a3c6f487150c963ce479d8f4b05ea002c79883530252073c6d4836906ca3cf437783e111ae1ffc40d83b90e8a14b47a3400d8c9e0d4c0058f31028e3d2c79682471bd23ce407c800d0f4b360c79e424781a600743d242459e5a04a40e78ea309aa21c407a8f45283e44c43ca8081029f11ec7a441479e5a04a40728247051a053c1a988771d46059c7988f3b03ca07ac0f493f31e8e3cf4122814690ef3cb40058f3102d23d12123c0d3003a091c3d2c7a52391091e1238ea31e5a059c43b42458f661eec8fc883d14a608a411e82451e663cdcad682c7059250b479c4a53851e46fc3188f411e92131c239845290e33cc40f48f3d03d63d1c0f28f2f02520394123828f051a053c31883531e96473c3dc887121a9091e79881e903ca091c12283a8903f4fcc90047a582be3cb4327835300163cc409481cf03220da479e87a51b72053c7a58de906023ce407c83e106424c4440147a5801606440af8f2d0c9e0d4c79889730f661f0c29e864f06d207c49f981f11e5e4c0479e464f8016193c0f881c48c9f039414680d3003a47246dc81510a7904a606980e50c9e3cb43d28129103e0a3400e899b94a6472240fc64f1b7d1e963278f2d01a603940af87a51d46472400e8da705191e963278f2d01ca3cec3d2836f2a19193e40f864f1d461354094481f81a60394146801d047a207c0af91c90f4a3a8a40fc0e5051a00740698129011e1204072828d047a3ccc40f8f49054a38aa40fc0e5051a09247eb82928c9f193c144813d1e9237a479c82a51e6601441388603222e5b7a327c0d301ca50bc14782931e6600748e48f49054a3cec79c83871b760cc2094cf491d46073c0728da90c9e0a9c7a38f331e7654341b7836906ca0d4c1b88f2d1e7a04a479881e51e5e4fcc8e787b30f721f0c40f94f9033a49847a1855b2c2a3d2a327c1f503ee07ac79681291e61053e072828f1e9246fc7a0828d06a618c40e78f4508de193c0a78f2d028a1eec898883d0f2a114495580071e7e01fc88b8ea28c9f46fc7a080e5051e3d247a2846f051a0d4c31880d311b2193c7a381f503d63cb4798812912e647243dd8053107a4aac79f464fa37e3d04072828d098e193c0ad8f2c91b307cca5848779d46073c11e8f33007a1e9443b8f3d03d207cc0f78f311e5a4fcc07a926490ef091412383ab10ee3cc40f283a890ef091479b82f907563a8c11e87a501363ccc01e8063039e03d48ec88771e8e3d240fa81291e5921de263813f1e811e9679982a71e91193e0e780e5051e0a348df863106a63d047a4814508de1eec41e845289ab135479881e7280d13560b98f4488371a6c1a980d301ca0a34b518293047a3cdc799809b05f6106c4cd8e1d1d45106e1a980e5051a0924149869b083636e47eb400d839e0c04264887723c6026c0068f3708aa18c4a1d441b9e9204a675180f51e7a073c07280df01b236a40948f4b09aa106c1538f331e7608f4a8694351c6a0dc41b283530c6219247a086ef08e638b47a381f11e5e4fcc8f694370f7644c479f883d0f2a370c03d8513000e113c260910c883713540948f4b1d4603d479e81cf01ce03940318da90f4a0d4c8d08f33007a56c414696a300f218c432786511e6e1e4c8c98f411ba24d7c2638f4308363d1a3d2cea301ea073c3d28f33007a37fc03c47a582523d2c75180f51e7a38d47a084731c5a02047a3878f03e2) (q (ReplayFast.packedGroup 6 0x3ce41828f35060e3cf415083091e9618dc06081e4894300340768021048e3ce43278f4b117203ac7a084cd07de102c7a1441b90664d2a1f7c47327cd0ec6006806f26fa3cdc3cb88050f1e20fc031802101d649b418983111e723d2c79e8247055213149b38155076224c21d4c1d728490c762ea83e104110676086864e82833cc4751819d028238aa0cecbab001a4ce40ce414182ce03140648075001a01bc0388f351e8222d4acb829d098201841a98f3d1e86020496187550f2a0f7c1d487d327e63cbc6fc85d3028106767988ea31e72067425f800d01d60fbc79a841b063a1eec9bb83531e623a8c0ce80c9097e00342e884a10ab64fcc79792dd24990c76751819d02ce0c72250cda90ae1106e7988ea307de3cd40ce8da90eaa106c25085719fb63d0c2608f410ca2251c14744a1a7e60504797441b801a4dda1f7c19d001a22d4acb8f3b06a63cf496183ef08364fcc7979377028303248de855b25ba050220dc00d1b524ddc8de85710e7d0ea63c38fda833b0c4c18a8f352b2e3cf203ac075034a3cba093c63d1afa049a0b4cdbd024f4da4aeb845480eb00a40118075033200c400d97bf2c0904961888d830519034e005812902d23cc2002c29d0f72001414040758f4a043c01881231e5e026403a80d3024a3d2c18483131e723cd41238067024e3d0429a8f472b4e3d0ca7c84c3238d049e03a81251e960c4c79a8127061e3cdc11987a5003603541848f39033a36f4141419d853a266c751412780ea04947a583131e6a019c0918f2f06123ce412380d301d202643d2810f00621f6c3ee87c3033a47d2092c075024e3ce40918307060604941d44127824e04940178da908363cd42508f4110e2056414844a188363cd412384a11d46207c79d81231e5e049409387a5005e0dbc42e8290903f0aa47a444a180ea035400d899a883735f412380d300ea048c79780990f4a106c7a384cb09423a8c6fd800b1e62019c1239213100a360479b830d11ae3cf2250c0d309423d242f4c47b1e8912865298f488837234c033824701a601d40918f2f01321e949098805235e106c79e84a11d46002c46b8f308943034c03381231e5e02643d291f50a6a3d042908cc488370c3479b82330bd22e92069c07501d203540918f2f0f4a008c01480c103ba07440ed8f471e623cf497b800b28360c447a58ea31e723cd414e85351e821484a9840758052008c006807501d628542508f4b11a6048c79781d101a63d0c0148023001a01d407580ed103e3cd403380990f4a043c018928723a6106a069c4a11e9613140148023001a01d407580ed103e3cd403381231e5e026409287a5021e034c7a09141140e3d1a069c4a11e96207c79a863d01a5128625080290046003403a80eb12e63cf40938125006236a4aca8631267a3d040698f4309ee126a069c0d30052008c006807501d603b440f8f3502463cbc3d284c11b8e074450a4dc796ea5762503c1dd250e15e68e994f8894300a4011800d00ea03ac07689731e7a207c79a806702463cbc04c81270f4a00c43a087551e8e07742bc8f4309861584943886f0b61034e0148075103e3cd46dd8f4880eb01d406b89731e7a207c79a8123024e281c26884cd0afe034c79784cd1e8613447a38561099e3d2c32c8f35099e3d0431e8b6281a7034c75193151e7501d625f89731e7a1e942508f3b06d601d2250c4a11797135c05b44a182463cbc04c87a5097e207c79a8067250e474c2508f4b23ea47cc0878f4329f23d1c26d8f410c7a102c5ba844e8943043c26f84d917963d1a0cec19d0982156c2508f429b77003414f82a11e7237647514bcba9f23d0a2bcc4a1093616442bc4ba58a6a3d02503c02300520034076920c92e7048c1d581250745234e0928123099613247a391411e81207e6d3881e90e3192c32986ee90bb36a442e8f4b099218c404c8f4908e62e943be481f805e0a323d2c81f05da00bc146881f10e23d2c18087a490ef234c796487180520bb4011881f0062006c0178da92f7e143c147885d8c92217240fcf3500460bfc7a5800d09a6371a063c0c703c601d41b58f3c8f771d0479881d306a6033c79c800d02ce3cec1b48f3d1c2a39147a447b9853a488a3dac4dd001a0c245d58dd88c9f0c2490644d581ea05cc03d43b991563cea122cf45020e13440948f4100163cc4035800d1e92008423780eb048a3ce407c83b917960c4c1878f3d1e6a3cdc1f081470c7247bc3ee88032dcd0ee679c8f49020e3d047a5911725163ccc15287b4848b01ac2688107001a3d2401080eb1e8249b41848f351f7619640a38b48825304a4083973c8253136caf28129048a3cd2115c00d05da0bd411542459e920084035800d020e445c945937d24da5dcc4238db68457376479c41e586b24204aa8414785360a7c79985ed1e7104a60058f3109b614d479681d32bca18c4035800d020e04a47a58bcb1e923cf4010835901d6051418787b91e6e46bc8d4412980163cc479681d31bce281a069c2a11e9100360068f3501a604a4751800b1e623d240a38f3903ca0a6c79d8f3325164c3c7a283b91e5a20e4898822a83cb04a4751800b1e623d1426a87bb03ca3cb4115c169001a3cd44b98245103d07960a38f3902523a8c79d864f1e92003479a80d303e64c3c0c18f3d1e66472417e822b003e0794141464f9e8a) (ReplayFast.packedGroup 6 0x1bc00680c71e8e13440f2cbab01d5031e0378f490982030c123800b1d46003401080eb09a63d2c31a82f511be031c79d40c39e72030c7a440c7818e078479640d3a4f601f2061c00b1d460084061863103fe034c79a87bb286a0edc799803d099e3d0431a84731e9601f426c878f08363d0a069c0c30042003431b86391e963d0418492cc8187002c75180c300de3cd41508939018601c403786bf0cb1030e010800b1d4601d40068da901a60a841538f351e663cec93691a1047a0dc41b784bf06ca030c6e18f3f099e3d049a7815f056a4b9c79840d384563d2c010800b1d46003414d80d31e6a1964122927101d63cdc0f2830723de3cf43ef91cb103a1e3c172800b0bd23a8a069c29b04563d2c010800b1d4601d4006926d097e118c7a08473099a13441778f431e8e102c1f7883d0f32034c8d08f33007a0bfc03f80c302be0572069c00b1d46102c1f7883d0f3220e440e809d08e600840068da906a61c543f080d30efa01fc07a80c302be3cc41bc864f1fb10a6e010800d05f63cd43dd8305286a3ccc1db82ff05350ede0058ea300ea03d406183b91e610d8e8c9828e85ff002c7518473007a12fc1b142fb84563d2c010800b1d46003417f824524e203ac79b81e5060e47bc79e87df239620743c782fb1e82132414242fb80163a8c604800b1d460b96040815f0ae2501a122c2ff0042002c751800d01d212fc1228285053722e47a0428588e61dda122c00b1d4601d400680c30942114c41d815f235e4bc40ae422b804200340ce41ff80163a8c15082a71e6a50d479940d380163a8c03a8da9000600fc01e8f3f1e66468411e8dc306a60ddc43b400b820e3d2412280d31e960084035800d0016067479c400b9e6a034c7a58f49004201ac006920d1e920a7c1158f410c72034c7a5800b1e620c3c18a8f371e7a07fc8f7427580a64722122c0d31e963d24010806b001a0c4c08380eb01a6134c7a5422b820e034c7a587b51e7213747a4802100163cc4035800d01d60bb4189830f062a3cd479b8f3d053e08cc0928631050607fe3ee880311ad034e7a480d30c6218d40928f408253023c9f287ec824b041c6d540d39e92034c88b8f4502523cd40928f3305365ca2092c0d31e8213247a491171e7e11ac202844f107646bc09281291e6a0bfc1158107004201ac00682751e7207fc79b91ef16723cb41ac8f3d060e13a4075422b820e3d24035800d050a46a414f8f371e7207fe2749270825304a410f812501a63d042648f49222e3cfc2358405089e20f408380690042002c798800d28763cdc17d81ff1c161eac1238d8b1e7107fea1d8f371e92504c9fd8f3905ca3ccc15282c9161504a60698f490d36008403580750cb204a4028823d006a18247eb41298d36034c32c8125222e041c035800d2ee604a4274937c828f0bd48fa41299e92445c4238125020e00840068d8b1b6d04967a480d31e82445c79f846b1e8a1324202844f107221bc083800b1e62024c0af82451e8e075c2ea85af0e8a3cf479d93150a79034e2678f49004201ac03a80d3024a3ce414f82a51e6a3ccc028823d006a103420c96de824b034c7a48021001a04149368f350902051a069cf49004200340698f35024a3ce4082926c824b034c79a8db9024a3d1c08384810126057c12241259e920084115800b1e6204a40928f3c8253132c3a288d70d5e20fc3ff40d39e920084115800b1e62034c7a381d702523cf41db8f39048e07fc46b43b781a63d1c0948f3d0e8a132c7a48021045601ac006810524e23cdc8f787e310421aba094c4cb1e9200840058f31001a1e8479c83071bb1034e7a480210456002c79880d3019207540e88f3d14723cba069cf49004208ac0948f39048e07fc42e8f2d1e8a120406941ff80ce3d24010806b00ea200c3ff87dd26ce0a0ca838f4304523ccc20a8051006904a67a48021045601ac006810524e2376479b830723de3cf43ef881d02520d6479d8f2d030615c2094d1ef0fbe20741db83bb23de1f6c8fc823300163cc415e86a30d0236047a181ff2d3e13bc094485d80163cc403a88d71e7a3cec0c191c48fc307840f18e088f7700343dbc10d24d90ad60b38dbe852b0354a178f330f2e20143c787eb052a3cf43db8f2d06de0ad23dbc78f0fd60a5479e80d5285e3ccc3cb88050f62077cacc82b5a1c63cdc08592591e610a5606a942f1e660da414a90e304520ad479b47a5807a03b426a807d1e620a8c0848f38800b0a74178824700ea00343c987dd010200140af940706a605723c3cf2d03be1f82327cf3d07be492a229c0f51e62372c01082471e72003403981e511723d0423980ed00da193c7a5863524fe03d47988da300ea05743c38c5f0e2e14ec27386e90caa2b2a061d4071e5a00841238f39001a01cc0f288b91e8211cc06280c10186114c7a3927f09a201bc79a8dbb0c721edc6f7844e88a7501c7968021048e3ce4006807303ca22e47a08473018a03043d284a108a601bc31c8f348f4b11cc41c883d22621e640a28df306a6000c6c94787848e3ce407a8daf1e61079675182471e720c2418283031e963cd479b8637054247bc3f1883d03ca3d04239942883cb3a8c1238f39060a3cd415083091e9618dc1818f3723de1f7c40e83071e7a03d479881e51b9615c603a800d02ba14d41a992611e8d07967969407048e))) (q (ReplayFast.packedGroup 6 0x17c30186f314461bec6448a1f0dea0a143398cf708be10d4a8b94d127a20a242878dc2850b1bdc37c8d4f1aa60a1c93994c500be180c3798a230df6322450f86f5050a0a2419f8295a912370a142c6f714461be46a786fb1912287c37a95172b364f4414242878dee30f46a586f716d21a3c365866f04ba527a142c6f70df2353c22f8cf70df632245ea8ae30ab242a2123c6b10df234f437c86fb190616f498f83db141a284437a824e848b3e341228f8302e23afa122c16b02ca3ada115cad30a922b62104c7732789079619583fa83bf3c9479487451e21001e037800682d30bdc6c04155aa7621f20a7d65f0169051e16992ad069505068959778824f04dc9ec40d18e62138a063c6eb0dc60df2061c9b12c1501f618a941880eb03e40a3400b83de2caa002c4b5271e007cb564003847a50d41368c5b298900060008f49000a000c0058ea302163d14a03818f08f613f453c400580163a8c002881f1e71009e0e986d8801b0354146400986b20a02003c23d1b850016086800080070004086800100163a8c79c8f45000637b47a440039e8a002c751814f00163a8c79c80031e6a00143e8886b000e3d0429a8f471e8a3ce40018f3505e2002c751800101da018c0858f3102e6075c2ea83a904123d0c79d83df07c23cf41b589d10e8216b42ad913c800f3ce40018f3505e2002c751829d000e1e3c41991cb16ea36f4141801308a1001e0058ea31e72000c79a829d000203b403a800d000e05740af88d50101001e0058ea31e72000c79a829d000203b406880cf00ea36a438b80071e8e14bc7a284710f4a01f40408f33007e049c1218dc31e7d001e178800b1d460a7400084c7000e075c50a4007800203b40b4400380ea00340018da702b9000e00080d51b52054c0018f410a6214e4a7d400382a6057c79c800101da03540058ea300061e3cb808d8c8007054c0af8f39000203b406a800b1d4620cc79d85732a1a4d2c7998f4305465c0414a8631255631fa000c00700063d0403880c3018e3cd4178800b1d460a741238063001a133c0008f49004203ac1878f37013600248fa8d810f2618c49a991191e7d002600080031e8201c4267800d1e9200840758315001100067a480011e8602747a580031e82133c00380c3018e3cd4178800b1d460a741238063001a18dc1438f3d00121ea49b390f3075e1ffc0aa40099e7a077c0f18bb480033d2c00380031e82030c0638f3505e2002c751829d048e009c79e8009279e119c7a48787000214d40f18f46801318c406380031e82030c7a580271e7a001c79a82f100163a8c14e824700123cb429a8f451e8e078c7a4847b0001049e03a800d02be05741b38f3a804f000c7a084cf000e002c75180c3018e3cd414e800d050e3d22003c0031e8201c406180c71e6a0bc40058ea3053a091c00684bf000e1e1ca038f3d27ee3cdc01381271e96446479f803f00f21e3c7a491cb0c6e47ba093c547004f009c7a380c3018e3cd4178824700163a8c14e80070f0e3cf40018f4100e22f1a013c0c3018e3cd4178824700163a8c14e80070f0e3cf40018f4100e2003426584c31e963d0c18a91e6800f000c7a0807100163a8c06180c71e6a0a7403a800d1b52001c0ae83530a6214d47a28f470996130c7a58f431e922eac20a91e708f60c3c79b91ab23961e3c3dc9353006e3cfc9e896fd2231001e06480031e82002c75180c3018e3cd4123815f0a6a3d147a384cb1e963d245d5847b2562001479e87d11e76060418e8f308007001c0648002800f002c75180c3048e031c79a82f1053a36f41428f488007000c03680270982001c7a140278186031c79a82f100163a8c14e824702d1001e0058ea3001a479c29080c3018e3cd4178800b1d460a7412395311e963d2418786391e6e47bc3f191cb107a1e3c22880070f71000e22580c3018e3cd4178800b1d460a741238f2d004e18c40938f4b1e9200842398285098e3d1c0018f3d25ee3ee4ace4003853a0d64aa887df239644c43c794ef00061ee2093c0c3018e3cd41788247024d009e06180c71e6a0bc412380271e96049e2648126804f3cb406180c71e6a0bc40058ea3053a091c0068f490c7211cc10f930d11be236c7a18f470282009c79b91ef23961e3ca038080804f568401389db09de17f2063c0c70186002c75181e5103e0bb41898f4b06163cdc1888f3d0456119c074824700163a8c03a824505361e3c3ff808111ae3cec79888ab280d0a6e04d824700163a8c031800d0fd620b441f887b1ba61ab40f181db1e621d047a38f2f0bce174415e8fdb0ab6004c2488f42848b0bb41898f4b06163cdc1888f3d0456002c75184c9098a132c7a08f431e8e11f47a48f3f26a61e3c9818f2f09de53ca115c00b1d46091c233809b00c601d43408f4318ee3cfc01f807d0f1e1e5c40288d71e763cc44558f2d03be21ec2648f4109de5a7a0f2c0c706163cdc1898f4b0186091c0058ea31e920aa40f28f331002380434088031e861e4c63b93531e7d079606180c71e92002c75182a905da01bc12380751b5208f40f294d31e7e4d4c3cb8805063e07fe163895483cb08f4061800b1d460aa4063830b1e6e0c4c7a582ed01d2036c03780751e861a041d893531e7e017c01a840d1e8211cc5a540c780de00348f38f4303ca031c7a041e580de003426781e4818f) (q (ReplayFast.packedGroup 6 0xa6a20cc03f0831002617e80088f9316143e448b585463bba456c1eb2641069e01781a68f8f1f1c8ca48ab853a508a43ec4c12ab51e063b98780848f174c12342878e260a1a2f1c1051b3d12ee2f184ba90ef03bcb79486f86560b8a42ec03921b921660bf96d682cb05949cd484780de4df241fc70f2ed120ee3b89754905f1a3c5d1482d8222446a410c4d71ebd170628585c0903f1a3caf4481d89be3be2406c0a52de1200e2c2968090031cc44a447ff8d2a44b20d3c01b034d1f860ed92408fbf1a3ca6144adacbe12b23e3d52d2f851eee2c48a328f7316144e647b58b0a51423d4c593273d1df6336968a8b5716ac7ae46d980b645f2310c2cb23b51766372930a8b2b0c44149441b8b1610b42a489f4829f152428280fd916e2f3c433841b0ac9013607e804d2a8231544bd897f11a22e1207ec5951886315c3dc859f1872164c2ca8c430f76315c3dc859f271630e2026d54118aa16546218549029e0eac02680fd0db1053e0a78c570e1e1d8c026954118aa1654621897b12fe052417f91950eb61adc627859b0b8e30e42c189ef09fa30820a7c59518861d043dd87e11002550462a804d0b2a310ca6588c710f2554a026d54118aa165462187e10b1201343da804d18ae1eec2ca8801188501360a78c492a823154b50804d0bb230842ca8c43029e31243f0954118aa188421684ef185901363b1814f189203f460885951886080455581fb0d2a1a5c6168b9927b202f48838139009a491c17546218b121f7a2ecc595188616240a78c490fc2550462a866d0c42176461686950f8d18862ca80a88bb310ac33687630b1207ec9ec80bd220e04b402695f705d6216442d8251110e231cb258620829f1df442a87e101fa30442ca8c4303f655043d4880d189e200c46388c910f220ac3ff87630e1e2074610814f18723c2ca3d8427025a30b49ec8b990bb2166c3ad83ab0bae2c8a40ec7ff0fc220346278803118e21e42ca8c430f521df442a897f103a20bc38797690ec61d6c3ab853f0d7213f499247ff8fc220346278803117a43bc2ca8c4301fa30441008aab0f521df442a8c570f7620749df8c012c563dec3ff481d8a061ba49e9480d8f521df442a87e12a8225ec4bf88d1298a1c4c3dd80b50842117c29185030a751df63f0954118aa25ec4bf88bf1006313c468877c9007550462a86f90e3d1f7eb03872081fb03f42cd859518861f7c62b88018b3e1ffe9db8c388fbf57fc07ec5950fc21f7c07e47f38d6253c23f0c595188655042a48c548fbf25fc4bd87df18ae1f8462a87a90b2a310c3d583890dfe30023f0cc570f52165462186f70f551f7e38797690fbe1f843f6c3c32a7d1f8638797690ee20fb4106975526091f7e195877107f6510c10e83ca8b97172c99847db8656491caf047c7a992585a3ddc59b0f73550462a87a90f6a16542a48c428f6b165462196c718ad1eae884869b14c11ea62ca858918851e96a1d83a084131dcc9eb82088f431c4c22f966c8f0f163458d47818b2e3b1a3bbc54d18311b66a748c1080fb134c03e45958eee1654a918c548b2b1b643bb876f12f625fc2ca90570bde4c7c0f4976c8eef558462a85950eee2aac36c876f2ed51dde62b84f3185a13e4610854f2ac21ddc62a459589f2308436c85950b1e30b461c854d084e3c2c42d88c72316313ca6f877da766315a3bbd00d016a312236cc6d909f230842798c2d2ac231542d985bd2fb630e462b85870dee02d4624866d0d2a4e0a36cc4f9184255842a68c5483cb1dc40f246cb812e018c077956e8d5f1c4c2a0415d8f8e0572094c481099e041c03583052c3a04a46cf80190e26506c9ac8cb30a7d1ab60c580928c9f075c0ea88dc86c70dfc1c0831106c5187e1de833f2755187637d92248c130f0c25fc4bf2f5917a612e887f0e6e221c40885e88bfb1a5c1308883101217a6b3f861e8b5f155c9d945ad8b125862177c06905dd15ce0638656886345742184571915a0e42290c58b0bb1138e27181c9035246f42908547895e26e229cc0612cfa232c4f44521862a07dc27181c9035246f4050937689c7164c2cb91bc89bb1bac1a1834113c913661e581490d6d10e621c862e897f1d9c1fe83fb1f4a1d62250d0d308a22d52248c05d2ce61112229c02f00665fd49de844488a3434c2138b46889f017497a444b870e487a20dc4a524a1106623b92a124061352203c05b24510ee60cc859b0ac215fc55143b78faa1b3430e43b1885a4f8a1b8d28d2b2a0e8218fc6950d2235c218ecb4f061719bc68442ff8e1e5eda0c2c5b903090bee2a4938285df101c26487808123014404842e58d1e518a169cd4b2cd2351a15ac2b520ba40c414c8f2a856b1fcc77882a7201d0a6eb6693db077a048ca1d8384850b10b47d84247850a091c9344285848e1bdc36586c7050a352c61e8b690cde09741a5880d110e188430f842b0d2a33dc2778d1e852b5024a9442878c12118432a4285850e1bdc14286fb19121be46a7860316d21bcc5118a1f0dea195422f8cf70ce60a6c854829529890a6e37b86f91a9e117c2a68cf6850f1bdc37c92731a9d0a1637b86f92d3a353a123c6f7048e350c37b86f91a9e354c1439273298a017c30186f314461bec6448a1f0dea0a1427c82952b364f442799336852b0d941448294850b1bdc5b486f91a9e354c1439273298a) (ReplayFast.packedGroup 6 0xdec49987552c8d266e2c491508c231624038806d124a1514ac888fb0a06142c37d83352ca243a44828251117e1cc489088a311661084308921c931304b4038806d0ca62444a018fb90b7a166c48b959d1216266c038806f140a426a4a4c06d00d6262246ac8c30e4e01b403584af280625244888195032606fc10d956311a92526a01859b00e201b47dc806b23c203842de89491313086c0ca494980e201bc01180170276245c7d18f972b3a242c31e863917b51c9e0af806d00d61c9a46ec6ed11b9091609d8244924b01c4037806d0bb24ed23f4c06d00d60652384c70911fe01b403582452a6e1c2601288c30e121fa40fd806d00de0dec1d5967d00d6064c0968967043654e44a447e980da01ac3f4470980da01ac38487e9832a055447f47098e1201b403588ff0e4f54dc122470980c226340fd806d00d6064c09688c32cfa1bec012806f00d6259c19a90cf27ba2f8c9b940258e1226dc3938017004a559c13847278fd201bc035892d12491c2631887090e322fdc3f487271311266e2a484f901c12626038806f16691c9e03687e900de266c1d5837b13121c9c384499b8d361fa4038806f00da266c4c4837b0bb226ac4d68755276926b638488cb138926ae3188bf50e11266e38487e900de1c9ea5a89248e1326fc3b487e90e121c9a3f4c7e913621c8c4cd89c52a3e0e424cdc7e901c255044df89ab09de26b42c586f70a9221c6abf91508fd313e44d547e5843a2faa304c3c32f921822335c7e50cd635ac3388d0c8cd719ac3328d068fcb2d345bc866316fd1f3e37586e70dda196c64d971a8ca701ac036819289b3139427b870c897b50eca82434dad520d3436886d71481115e36196cf01aa03a428044518c0e08f431543db87b60522155c70f05ae1d8c17f86c30eae0f5c93f426389b20f2c17f4083820e020c0a5c04f011d04a614594191981020e041810729d6052c131817f0ca2118c09484510ca62ce489e82ab0d8511460bf8129020e118c00681eb0bce211c7134263820e118c328814b29d6023c00c82630a6a054493686c3016e0aae39d876f097a1402131c083032107e6b988456839f0284aef419f8e721002041c0830bc6194495a94ab0721020e1c583870516067c2819675003a475c0418037003253ac0c1818b0312194c328800d02965dcc13b807310e21cec3ac8c01176e0bac18b88b90a1614b40e781f903320aac267838b06a6057c22887e904c61f3c3f242639336284428f82631ee61d147b5499b9ede3c7c25047e98ba63c7c28047e582be1f94058879f23ca40ac4e6851f1f7d1f96251859725d111461c5835302be00043f281450f661e7405580b101e2128c2288f8e8fcb266c7c58f891f0a1d1450842ab8b025dcc78f87fb05560abc3f287e911922c5490c8c38962b220c451831f19d634bca6a8d36855730b43f282ab162a19cc3378cef1a0a1a0c6714b15988619c458a4c439ade34b43418d48985b21846168c39a82e228a616c6730cde33bc68290f519c52ede328873b176d3006328873b058e2ede19886c290e353ac0c58189039919266a4859f1ab5098e7b88fd520024d5c7d4419f833e098cb51836510e1098ea75800d05d2062c0c493510151067ea75818b031242f20a5c47f081a4ccc23f8053001a10349398444801b01ac028823d04c6052c047800d019e0354a1786490c963004206819e8c93014411e82630296003404780d5285e300438a8649067e4cda324c06b00a208f4131814b001a023c06780d5285e2edc3248271180210dc0cf4bb780a2052c04780d5285e08f45db800c98431c5c2a08fb90dda2f1a60cc48b0f912f1e56e819e8297445c11e8bc71832300411e805100d64fec147814b04e2036c9d496de9833445c11e84811f725b7a289c6ef0a23144c2884c118f4e1434b1a4c098436165c0e345118a2200d2600c05104e2180cb6f4bc780a2472406a942f222e08f45e386492dbd2f1e5e3969900a2472406a8bb7285d2f1e02891c901aa50bc88b823d0c965b7a5dbc23d21b609c24b9c76512e52ed602b8270967b4c7459e80789757448c54a4ba5814655da5d1c0f70552550c9a94b99a1d243c4b2d49f593ea448a5c2c54d176d0036006808e96eb46b4593825b04ba2e7259cc50b0a7d2cd685794ad208d2cb60008f9d05963e7a595c54b1ad12c8ebdf8828963707cc0f39327194d2b8e3ac8fa50eb501e601d80f502da01e2555cb2d0a922cc2551c7672a4127be4f780ff2975298637386eb0cad234e05e9686881310245f386931add1f66387840d11a61192021c04323d21f62529c5492ae5285650a8c1f0ce62c8251cd4fd26326012519c6f90cd21c72511c3910321287e3d88f6c942b19a482642538b7e094a508cb870a9a2d3a506c3e5245648624f7c9ef0c51281e503866f0ce632aa503cb35167527d6af28fb893df4ea4134862e93cb03fc4f249d18e320e4222dc0db27a2116a066c0990ac2130c06649cd9d9e060c7e0499b933605f40c48ec493373e1c0c18eb888b71c5c8e6845a92ff03bca36497b898a477a4b9c75b00fa514a4a4c3e5104a209c40488c1274d251e877941c86c71bac1b1493995921a3c56649318b36197246fc2fd05f240ca46ec6e70a81236e88c8fb891ab26c4a9e48d38b9a4d6a468d7c922c11e1e34a878680fb042c03e429b8686)))) (q (q (ReplayFast.packedGroup 6 0x5c3044973802e25ca4cac017178d264e00b8c108db3005c36c498d802e2b8a4c4c01713dd116e00b845a9303005c5914969802e279203ec01700f9082600b8208897f005c25f44dd802e1372229c01708a50fe600b83f88acf005c2b34431802e10c2131c01704c5259e00b8dc2833b005c0ce4963802e27b2484c0171211256e00b94d09293005c9d4470d802e1c3249fc01722cd1c1600b87048ec3005c3b04933802e35fa498c0172b4124ae00b97e68797005c1e54925802e3f4a35bc0170d6d248600b8fa4922f005c59b47a3802e1e8a13fc01704fd244600b96548b83005c2e0490d802e2eca101c0170405242e00b8992920f005c9e8480d802e203241dc0171075241600b97be9207005cbe548ff802e4ef247dc017297523de00b94ce91df005c93848d5802e4fda45ac0172819223e00b941a90e3005c937481f802e4d923f4c01726e91e1e00b93768e57005c9ac4727802e4bda391c01725f11a9600b927e8cff005c8ae40eb802e03aa273c01709cd00d600b80348c37005c876443d887a513c07080df19fe16246748695116e2144b2f8cf50f12344221ed44f0aca15244e9843d19c25cb434a8faf0c3619fa0a7c14f0aca341c67480e10d2a2f3cb2f8cf4829f06140a78565802e1c3c16b883f0ec6441c370901706ae13dc075414f887a1c8cb2f824f01be1a943ea88c121d25afc2b2859b029e0f4cbbf919503320344678414f98c2053c63146a5ae5a1a92391ccf919c6597c677814f0d2234120a7c0df281652440a7859b0ac9186e06f96e50c3519fe632889319f515963b194df2d4a31a20c2d52303090d5644784f0830b06142cb867e830b15942cb949b09e606143c28355159e2b0cb538aca86ab16dc2b28723184633d4098850501be33a407083548e471c8c27985b6830b005c0c247238aa217fc60f86610df219042798c168acb341c2cb87230aca17fc60e47238b0a02fc67746a5979e33b22dbc5850b1a337a255c6970955093e34a868f19cd06162db850b0e1e061412746538b1a10b420d86c70d922c047d846418f0e572a1f6c55107d9186e3e38cfa8c23186c30a96208be31a4c682456b817a17940e584870ad5159633f8ac88a8f1a5c3478bba895f19bc3308b4888231524adf43ed8f0e585a19ec72b1591037e397872d01be344a122d21b14b105a63768a5881c30cf468340dfacbe1cc43978cf28187171c29f406f802e560c9ce82c10a2101b6398910280d70da4b514061802e02f49d18325065a16649ec81cb09ca073a012c2890d49005e00b85472a89008e0eb8168802f018400b893f004613e49b94023804a0384061923312421bec2a4858910e1005e030806d00d6008c00b806f048a23ba037c0df00c224fc1c988ef09f203842ab806e81c71a5438440df80c24dca038c77323ed018606f967d00c201c40af806d00d6008c00b8393048901c638b80e280df1c5c012807100de01b420885410dda0fb42ec441182be01b40358023002e04ec208438b8b361e02030c02500c21dcc257967080c30e2c06f802500e201bc03680612a7215944c68387144a48cc2ec93c1075624c44f4456581c21624a9c8061004a01c403690e91362159430885450a06142c4e494552cba27a22b2c0e10b121bec2cd91508717037c47f437b8d22520206fc4f90186265427c838b01be00941c3837b0b0203842b2898112c625a42a490e9117e231c42a887914a604b4036806b0ca515961c5837b004a01b403585f114321c8c403880f22be217c42d86410e6214142c085292806166c2b285990faa12944fe472381be00941c583870be2268c19a84f901865e3c4ad82190fd9190609689ce8c7f15248a845f1871600941bd84f9043203842c0806d00d6063c09696c0871717c406f84f906f61604070839312220e2c48289070b32240c31f97d7122d18fe282802528d6166c882890c8be3037c27c89b102be038c1c9438b8b260dea071c02500de01b419f83bd0709037e39384f906f6160439d80e1004a18fc47b89110a92164c48287310a0a0e2c1fe83ab01be23ec8748c05117a17c44098cc92b3a54aa06fc02501c6037ca8a85d112490e2e070802501c6037c0fd864111f60e2ca8a85d08c83152487488c710f2178231fc02504321fa231ec2971b211846038806d2b0d0e2e012807100de01b41c543ed87da0e121c5c9250e2e4ed41f68f9886f7009427c84af226e030a0c9c69d103d00960c980252a820e5a012c37b004a13e41c545398d2248921c5d51f018500960c9837b07160184b3e892b12ce14e4030825d13aa0944012806f00da01ac45a862b24e61bac37189db070a19a437c97668a73064c1bd8967071659f4030892b0c22276c3348a330df222fc462880911220d2c36a83332a3e27a431e863f0a72190231ec69d13bd14e6030951f13b601bc31e853907566012308c0610e2a54644ea967b0cde48c4b49437b80c218441bd954113c51c26398899e8ca74e840c740c1818201ea20dc695083518460c983910e4613e44d8437b93a2064e46181931302064c39388f706f62524070437b83261c9c1bd81930e4e23dc2a4858900e201b429e86530b3604b49d6437b83f61fa447b41938e4e1c24461806d00d623540968989032626c4070807100de01b448889070c22166c4cd86f70df61be448b88fb1216) (q (ReplayFast.packedGroup 6 0x19bcbc383490e9a2d8a24cc6610cde1a5c585444f96f619a46b643778cc219bcbc3858b16ad0d26330866f17010c763348d56856f142c3f74253910a19a43308551150108563be84af0efa273c5a3404f8322065402796748017002c38a8253067e0ef410a93da84a7002c1de80a900424424a9f8933078e094a144c6b308c61952143c771004219fc52580ea84a70834a9f421589fe13ac10a9003070a056c47789e2842b008488486b501d60f1c10a953e849f16242c68b5284270f1c1e2818d89d2084a005c00b031a08e638a802108be054c27396330f4e3ee428581df04720adc905828903d6264c04381391975063600584e9067e002c127828b031a1c5438c802109fa03ac0ad81f70691093e0c6800b0042117c32c8c150d621ad440e821389fa03aa0c7c3cf07a203aa0c6c00b09d20cfc22f96eb0a7a056c5dd8379074213f442341558932093c682408385c62ed4173402389d603aa005c00b0b36094c011869b0d623bf400b4023831e054c011828b050e00840aa971b120e0d94231808303190556005871503be063c0a981550045077e374852d0ca9055635784630c960554377418f80460a2c005859b03be094c38a871900420e5c2ec87c7002e19741d5818f067e0dfa0c7c15b0b321362011c00b04a61c54010865914c228a43e3801680170cfc005401780460c72005c017001619440c7853c804719cc011418f802e008435a86b304a6054c0ad82130bb1002e00b86b50d661a6ca6f81df04a61c5438c802106ee0e041c2839707562ffc5d28bb30b125b040968911031e53ac0e2800b01520e746ec82e686ef054c5dd83971cee2eda0c6c911027206320aac0210e721b0c3db81218096329a011c66d16f5005e011801706ee55b200bc023004205540a997650a7a020c09083692b46042c00b412182aa4efc36f80210046054c29e80832eca0a2ca6f81df04a61c542b9844f024115ce488818e824304b48b48121174a47845d9415580460a2414594df03be094c503871900420e5c2ec90ab1cee429c265857327665704add88c906f220acbb291231f9e26540f0803723061e140aa84b5012e3d923c2c037214202740aacfcf00ca008436084f720f2024c07582f51e1207a415480f702aa47622b9cba5176628945a4402383be094c38a8719004219645d58a6108c6054c0ad83970bb242ac853837d0996008c109c4f701d5008e821863101aa15cc1868093044e309c83c90631ffe03e401141df89e6084c35a82530bb2077c010893883bf1ad4359876f00422fda090d0b103be50e4090421389e61e1412987150bb2054c4f78787176657b410985bf18220a2c32c8a611451084e0a9802109fe4efc29e97651756140c145808301d6084c65d812d23211e1e3b787870b7e304414591a514211e1e0a9876f004213fc29e976517560a2c04180eb0426248c0c78581025a589a2ecc43f0e320e5c84984a10b6f19bc3398ac919c62f1c60e4499849e1a44671425384a60c2e38c854d289e19bc24c4253940e008412985b70b7e0c2c35a8786861716fc2cd8785061630441458a11075623a48c445b784a6054c3b780212eca300427f86b517c5094e38c8021072e16dc35a89390d6a1acc01084ff01d6056c129853d0ca21762608c0210f0d284653098048617153438c830b142123a61d5876f11d220ac8c14c0182a61dbc0108bab2eca0a2c5fbc4ff17c703ac2cb8922927316fc3c345b78e320e5c5fb828b0f0a1dbc38a802109e613fc275809301d6056c12989ef19661fec1d581e90d86055418b8be30b6e442c2a6893897ef0a1c0108a950cb22e4437480c708c6094c81784f3087e13fc04980eb11aa15cc61384a120c24244340909897eb15442a68a9e8b6f15342db4beb8e761b0a5f1cabd0cda2ada5e3c58d0bfd28a62cd853514512eee3748531056d2ede99e94c0903b16fc2e4881c88bb1acc22e8658976730943368c4c974b35743368d0096932bd43368ad0966f07dc0754b238e3e5a24a4b88bf0c321b5cac94b15a72254ba4cdd46b09be53c23b2c159133516f62de8764960316ccb7f44e782a600843d3845f0dd258cc15b85bf0516139a4b9c3bd07f915ce38a8307061215ca3b2c76512e52b8e1c3820894a70f4cabc4a4185120ada516c4df121128962c49736897f0f2425f4a198e5a4662502c72d0e5e35c22b3c3c701d51436286856693fb4de45dc49d381be274a4f7c5b3167108de347823693db02f42cc81c893d3167caa749e592ea33e24f1c77304420ffa4efc1cd29d6065a4edc58d2c3d27562a88ab084130884a4282090f010e2e1c595848ad716642b549d38dfe228c3a5881511c2166c1ae835f0e9209dc09e869b1755274619f81f10745273e3348d028be3151c2f88bb8897f1c441c384be939b220444c917092e725cc3ab45cd8b9a03aa4e4c40b145926de4db8b16938b09444d849bfadc2522c128812d136126de1308b0293634f64af393a2935b43e4026483b83e6151227ac3c32f9220ec106953f09e909ce197876704e526ae35f936a93470cbc131443d87865f243b3979904c720fc13142738cfe1adc13941858f02170c352414f8de25572094d523030a053c2b2843c802f005c094499f802e2e920e7c017039d266e00b8c2089b3005c26c4513802e144a288c0170a210aae00b82aa8c13) (ReplayFast.packedGroup 6 0x14145a185f9276e2d142cd85890f5656a450342c5844202a2144c017058a0a24210843f0ae61bdc396800708ae0f249d9866f117e30746338bb910125de22b9c4f30615115e339866d0a9a2ddc5848693179e21cc5b042c5802e0eac37b872d000e0b1422b83c90cde3074633855102620cd4bd244578ce619b42a68457163e0cd4a4c42c58dee1cb400382c50a9a0c2c279918f079219bc60e8c6719c60cd42c689d287932c5c22b8b4716062d2c4d09762858b001c16293b3117e20241e4866f183a319cbbc8bb887932c5c22b8b472df22c0a162c6f70e5a19cc336845716ee2c2458f83350d26525ca2b940b17fe19740f085890b0a1a8c2d5428984da005c14482c5079213662a6830b09e616dc2a88a788793001c38c83950791119622b8b1f2c9a2a02162c719000e0e4c162820906150b16003871907261dc41fd832f01261362144c01705120b1438c80070722119418585970436277a232c719000e0e441e4c573140d0a26144800700420e841d196a308ca1acc23186588513008438986eb0512001c23283c887fb1dc41fe83fa88af001c594866d165d0b1638c8713000e008422b82c5140e0e4409c857306161dbc09b83a3037206c41fc83a10bde5a8c02785350cb515ce80f9093211618641d78b89165d136680f8f092872424a162c71300421dc41d083a324420c9c162860b051211960d082190861115e00380210dc21f3c230813912090ff61fe82110cfd0f261d288d12d460c3c32b43418ae6545a11cc05700b60732069d069129e417a005c03512922b72003c7bf000e1c4400586f300420f6c1ec823901a60d041ba83c900be1f621e4c34102b2034c010800b000e08e4499883f07b60f6431486e90c0a2524232893904d226a41e4876329821d5422b434181a6001c49983db00420f6400587110de6136402f83410fb3176499b43418016189c37991130682284226cc64b0c51034e11c800712661d8c00580d30c5e18ac303892309b2054c1b58f1b125a439a26cc7630c5618bc3ec8fb88473001c49987630e22002c379931f0eb6590411c84d90c4e444c5088341047a090c297838489b3001c3b1883f0016034c31486eb0c0a181c51c846501223924a258b168473001c499876307b220fc1ed800b0e3218ac3758607047228e41cb800707b20084075876309b1034e06987bf800e008431f461791f65312228c50f108d034e00383db004226a449980070ec611443ec883f07b600841ec80eb01da002cb2089f52fea185cb61914b298228443158c070dd600dc02e805312da1efc0988fb31d723eb47c982a708e6034a508c0070e22002c3798021067e259a4fac00707b600844e7c3d90bb1114600383db004211444d4c7e924d111460058933000e20fc37983db07b218bc314860512725b0c23286070dd61ba438880212c8253042e3896d0fde1efc4238e4902621b6422891e11f6633b42458cfc92db1d8c491883f07b60084af89805070e1d5422b88710d8524e601085d887b30f6435c9794926700843e38006922f1bcca6c8607122d22a62cb936e8b1f4d0cb4f8b00803f00cc00f412b97022df45ab8b632c262db200fc031003e04aa003c00709f2163a228cb410cd23392109c1f70ba104ae01088fb129218a2003c7190016163c003812b0042137438b8213072e11440ac89890151084e005858f000e008410980a90e2e008426e9109131203fc98c88a88257002c2c784ef0042137438b8153025602a2127c589049d04ae4c48031034e143c09b812a849f093c2c686691a45248e14793192ebd22a60ac8384910b221433483c78a9222a211cc607051e031a003c2390016163ca6292730042137438c8007298a10ec274927309fa0a1c1e3820d2a7e48f49ed42398472163a47fc7150d6a0a2c32b48e98d220132423c7171a8120763b883ab07d65a5a3dbc6eb0f6d1fbe0488f1b0c5d1efe3df86690ce62b2a3dfca790cce2a0a25bc771096d1ede3718450886f10dc31447a58c5e10dc47f4787a88600843c2d10900fa0792228c38108a20dfa3bec7190169192e30289f48c2b0c14b8245d989ee139407545af8ce6199c5b6445188a257aa2c7c719016a002a003c6030e2a1bcc01094612226001c5dd89a8896f12dc9c3457f8d22122cb6d4573801a1212288c69b2f29139e58a95788933152457241778a2215fa005c00b042a13e40bb444f867e18521f3c58f0e7d05de0058215004218fc005857304a6113c19f83490932139c18e85d90b5e080446388c90f7e21e441589750c9619a46a2957923820eac09683e7055205da325c00b09320c742b9825309ce113c2ec8201069216bc463887912ea2d84abc83ab047619722b9c00b042a00842b9863f87a61d8c38896a505ae27440c646158f4a60122b9c00b09320c742c483490dee1c5c0a9877d0c7d126600583490dee1cb4bc384990ae658a224cc00b06925e1c330866f0dee1cb4590864b164658a49d9812d0932185445f93cb10aa25b23bec59b0b3e2ce45b086518cd235121bbc3770c7f18fcbc3864b22a118fe31f831c895f12bc325c5492f0d0dde1bb8589063917666678669167515ce330866f0d2a2d5a227c00b042a13e40058215077a5b349ed802109d213f49f481a1039e10c21a4c349089d0c7618e8b6a89cf2a043348aee89b319fcbcc44af8cc2))) (q (ReplayFast.packedGroup 6 0x22f48778a2911fa165ca4d88b30b7a2fd455795a92cb6166c34d869d0f422aa2459c017072a1e1c51486fb0e3a22fc404948b119220ac4df8a3911661bcc4dc88fc91671cbc4598ad49473147ca0848fd91fa152455248fd8df61c74464882b117e20243978719291626fc11588b38d22147430e478794522a7419a88fd0df61cbc1ca80170f0e152455d85f90b9e2ae456085052432591445f8abf116617d418e8abc945315441ca4a2596ee5de45f24a1584ba5b82508c0932a06535ca3a43958e32005c1ca90a882570a7409544ed89da1a8412d8b8a90d316244344a07802e34fc6a386531a35173e2cb85bc8b9b173c2e644258d1e10942fa955713eb094421087ce93bf17ecb8549d181de2b9a0d5c0290355192e301864a8cd70f444e841df8e26077a2dec70f0b7901bea53806e8ca715243294215842a19aa310c0ef0c41114e0158452804b182c01245df8bbe1f1a456c10b1159069e01881a6939304a468444378c0a10da4d4c5892749268639793929317018c8ec496d8e5a45ca1d8c69507610bee2c482fa8773121c1dc4939884e262a172c72f05c9114e00e8452925703e46e948b58216503a442c09d276120765c294868fff16343ff4807af9224aa3e7d1b9147617923d5d6230d92302a3c3c5510a9a2ada351c41300ba111a336c017244919862c48d5c8ca31624645461b8b122f622f0c3d707aa22d22b5c4210ad516ae2c9952f279207ec05c85db0b3601ba2b1c72f133a16aa1d9c523076614aa257c8112ef10ed62a4893886ef15245fd4349921a06aa18ec45f01fe180c1da852285a7065c08e819482570bc49044017825613bc00b424f80b60712095c6a3002e001c38c802109fa13a416980170d46093c18e812b002e1a8c010898909d213f41a489f513bd0d2600b84e909fa1a8c0109595035504ae01086a3002e13a41278989025600c424d80070e320e4427c831d01fe0a44192834906ee0d1c481437788ce18bc88b9119125a426c85090ab2086272480f4349800e1c64010896d110904ae351824f000e005c010898909d21c641c8831d09fa1b0c5f58763025600c400d81ab034a0d1c4c083a703d20b7c0e4412b8d461b0c3b180ff000e0a4400b8021131200c40d384f90c5e18ac80a911902560d24442814d11b50d2684d863521550c7607f86f3000e180c2b187cf0c365a32127c01709d213f435180070e32008412782d38f0e0e4c10c890d2a7d093e00b84e909f21a8c010866d049e21c40a4831d000e5f8c1a483770b3e0adc2578651100d093e00b866d09d213f4351824f05a605244ef42d3802e13a4351928d2b2a4e64041424f802e13e4336824f063a1eac00384e90d461b0c5f587632fc60d2438f83770b3e231c2cd88790bc207ec40e8251047209c4019849b269212bc1698660903b001c38c839100420bac17180b92d4640540378807895e2d82336c007002e201c389845f0cd9201e3518017100e005c27e84e900421ad407586a3000e07ce22f89a103e5201e003845f1351198600397e30e3e22f48778807103a01345038b99181a1984607481d917a43bcb488807800e20744039565190619846404a07987a30c486f8c4c8af75aec6ac41ad835a281c2bd86ed1eb5281e0d6857c93eb0f5c0d5490390e20b6c49441ab8062006c4958903057e06ac07549df8ec6008443886b70d8507ce0f989d38dc21f3a0f9c7131eb624a4160861b0a8a07cc82883a29343117c2db86ed134126a67eb86590c165a8c04149a182a23d6c29e496d826e24440a68a22929f1624663414987ae052249cc551156524d6282947e900f001c40349338b121634690492589f202a2423c55115e920760038c990cc2327a403cc8d0cc2322a3ecc5491ac51efe2a48c8c8933154424c47ab8a920c76bc3831c8e9316242c68c288d9f16242c68c728d4702a427c80168ce71524649466d8d7e5c3c32a45b78e26117c94745af8b5e2e9c3478ba88b5f1a4c34b8c948b571cb43978ca28a471c4ca5945079786249200bc5af002e148c2838a148a47005c2d54507802e001c38c85b70ae616042cc85930cda590433480df002e148c5a58507168519b606f8c691a1633ec67285490d22502a333c32b087916be38c85af0b2e15cc2db465d879656522d7c0170e3216dc37980b50ec65ea488385930cce19cc2d78b7d16ae1ee45b145b7802e08522d5c5970ede4e1c10a4573af5202d2291c007165219a463444d997a24f7a232c6f70e91115e403881322990f263678522802f005c38c80210f8e02d200bc017061700843e342878262306200bc017050e2ecc5a4830b000e0a2464c430b800e19b463782898df60cd40988551292d0a1e00b84d9002e0a1c9d988bf101216ac23286731592593460e428787920a2200bc01708ae0a1c39680070b6e15341858573183a055467183350b1a26e405d916e8b6f15346334287800e19bc18585730ede10fc25089b92ef613ac73884ff050e15c222bc2890c620f2422b8a07276622fc4648809105616ac1d785b70ce63074b7082a507c516de9d988bd21de56a45cc84cb075e23244158813117e202458f89352dc22664664939707c6074cb9045ab800e2cbc3398c6688af0084884878706561dc435a881d07fe084449243c98dee1cb4003866d0cde2c5c5948b4b276617d445e8c0521de) (q (ReplayFast.packedGroup 6 0x1f264c287c88ffb5ae4a0a47c99a5e1a645f447bf9a2233a42458cf48f0b2b6c3298aec83733d6c0dc88288eef1634b5947338d365332372c3a112520f72366c0e92d09107e37286e3083d1a06a27854d2ba519b6396898e895712ac6718699177110ae213842b1a59197e4be975b0d09194637386ed03ee20ea31bc55115d917065958afc892f0adc24b85c08c6b14c41c0461d8b3e1f22308c46113a517a638983f90cbd177e3388a86882f436420b90728b670e7c5c143b79c9242e485d83b68a1b401428680348a9f2e542a78a968b5f07ac90545ab8b3210fa2bbc40100fa0fea28dc51b2885125e24b80ea8adb410c0b58fc486ef3c0c1bb456b8ad618dc31c909e8ad740fc31a90488ac70174222451ba46e1e12252d00b1ea60b3481944178d02438212fc2db04bd0ede85c8f16876b041c049439f96b6122c5b3437786ee424a1cad09f209218e485743779e1211b484d431d8e2e054c4f743118b264e1a10dc1291849005600a84f30621005610d801518f2163410d801506221c6418e8a3b19290c7610d801518f20c4434a821b002a2674bb785630cd90c4600a821b1452323a10dc31104361c6451d421b862213cc1ca801506220c7410d89570b0216cc3b785ee863b005c1ca8015062213cc18e872f288e587c912887f0d8e221c2e78c7d050a3262188c3b5073e1cd400a801706220edc328837710d21eba1dbc311073e1cd400a80170ca217d4434860e86230e7c39a8311002a005c38c83b70ca20ddc81c8aaa876f1c8445f889b11061cd432885f50c1e27d48ac439f873e0ed651c8310873f005439780170e320e7cb9583770d1e17a4555439f8622005439780170e4222fc4648809114620ac34785af18ba322c5fe83b52c4e1b5c09689c506950c4600a86cf06221cbc00a839f076e1a4400a8017244a587c37c86730bbe1efa188c0150d9e0c421dbc54918e50c4600a831d0e5e005c38c87d511821c74adf961f0df206ec33987bf08be465435888d92e361964188901703190c76347869118e900561db968f002a0c741ca804d076e0cd400b86fb219e04b438e88bf1012230410d952f144a005cba48b9717922f4c8c78708876f005405442318e3a22fc4608883076d030e285870f018504ce3698528802b0c7437d80170ad61c7445f88c9101220ac00a89bf009900561ca831d0ad61bec00b871d117e202428d88c9105622f4877886102be005460485d30436165c0cc813313f227dc0d48d1b28a634dc28283af2cb656a42b685a90ffa0f9407c82f5238504ce37d80170e3a22fc1ca8015063a202428d8c0910aa1c640998a3b0d2a13e40d481550eee351a099c017002a04cc379867d0b1a18742fc87fa826700541ca821b0b2e514c37d80170e3a22fc441858d0c3a1b341428a04802b00541ca831d0ad61bec00b871d117e202428d88bd102601345148335040a28c412892731abe2dbc13f8bf31acd005618e86fb002e1c7445f88090a360054099804d1a4a16242a489fb1a561bec00b871d118e21e419a8611224222ca099c31d002a34942a486fb002e1c7445f88090a36200200ac31d0df6005c38e88bf1106230400a8d590d2a10b42c683b6802b0c742bb86fb002e1c7445f88090a36013434a8a43148e152420b87330b161bec00b871d118e21e445f886110120814a45812f026616ac50385052242301421184a504620054b64936d23a64a0a2bbc5490b160c7437d80170e3a22fc404851b118e21e420d8a490aee4dea525c59303525112400c04d1a4a16244fd8d2b0df6005c38e88c710f22004459c5ab140d15de2d5947c8ad70c7437d80170e3215ac2798a3b09f232dc6688cad0a9a19022b5c31d0e32005c665854922b51096ab98f0b025a15aa18ec719063a147421244ad816e142c2bb4425863a2e5c18e8425002e0e5437d871d119220ac45f8809137e292c27984ad187e22cc61a4a4b8d1e1c7445f889b110620362fa941113ea54a2256c50b14b220342564a398e321472212c425172e0c72212c719084a0c7428ec59909de15ca212c31d002e1bec279851d0e3a22fc2128cc7197e22ce28283b4884b226c38c842509de32a228ed4930df60adca7688712746094438e88bf11062024a9496e1181913c62fd869d09e10c7651c851d002e0c741ca876f0df61c7445e90ef117e220c10d8597288e13e42de85ef0b3656a44598d2f2dd233aa51dc6f30cfa13e405a451d8a3a28e618e87190b2e15cc27c831c8a3b0c7400b8395196a1cbc2cb821b0ede17bc2d98c370c390c76054839f0e5e1bec00b871d117e22f4404851d145215344598ce118520c74a458d230a2a277a514c549073d147637d871d117e202439785492d7618743a4851d291522ce39788b2873f005c38c915a84ff20fc0a4870f05ae275413482670de621c448880eb04fe02cc3028b9f038a0e7c17349d5a8de21c493380ea91fb26242b948f38b12161469d48b38d22163430e47878b122e4a1dac0bd13510bee34882fa872b0ed41ca8a291722152427c8ae88a375ce402643b5872a146c3c3854d156213e41da4787872a156428d83b509f2275228dc78701525a3c1ca8787145202a437d80170e3a22fc441872f11661a4c30e851b0b0a45642fc8ade9167005c4798a930b9e20bc54c47a18d1e1a4456a47878df60e5400b87870e3a) (ReplayFast.packedGroup 6 0x56cc1af827b04f2012408885f70d56229c8f2877b02ca19044fc42398e3217f419587711492082430694930b2e088411c87db01660ce22fec60d0b9b09b410445c3890e5c62111c86f044657822bfd3d5128e2202294c42d0a5108c634a842d04621b1c36294648aa71734a2a44f5988e194c6184497aaea1b1436890ce88a318343fe4411805a125a1f6c03108a10ec62c287bc83bb1cbc2bf40cd83ba0332177c46b05dd0616a428184844b16341d84209841208941c5c99b29e213d4a35422584121d9c38c8225065648dc7b08a49079a1adc88442258152184c10442238ece0f0c15f953f228624a440f421187865f243b3870f107e098c0a486090cfe0e4c11183fe8413005c1048211044a0d8c1c5831f8aa6097418f8d291a6e15242fa868f0c1d0c7e12e831f07da17d4a94860f21f6220437d88990ce616849ed83bd067e0ac4635868b0f0a155c93543ed8ca6359a1c5c211041240641b18d2f140a357418f841084130824a42822110de54fc1ce85970fca0ce648684d10f0108ae2c683ec84230844104822507161dc490c88bf11061bdc39687191476593c2e183390bfa17fc3a68557045517fe68d964916a117f690c88bf0e5a0fb219cd64f07da2b4cb358d1684230824112838b10de0cac3b89219118e21e445e90ef06c628ec15f961b0422170c24c85fd0e9a346490c88bf113621542ff833905621d0c36997070d850ce619c8d468bff2b7cb098af08bfb1bdc69d966b15c9170e3b8832b0432170ca9f4211ac3615ec10885fd0bfe1e822fec5ff15e10846195877104321004a9f821118ea0eac7bd8d188a431a3c34a85fd16b1084691b8691192a351c2cf8f7b0a420eac68282112a7d17f650a8c7888370e1c1de81e487db1a54451422588360d8c6268b27186219bc1128653188d089620d8363189a2c9c3378c31009a08941f68aae844b313411287730bfa56f421694108bfb0e1c4b944af96de194c5ac441b802e082420d9219118a1dc419584af0099170e1d59215119512be90a8236842308440c6441b802e0d8c61588e913b50e2e110953f07560e2a104c41b095e0d8c2e18007041217f4ba48bcc8bfb082400385fd2e9229822fec7c9041246b400387732e92001c21686251112216c1de85fd08961df62a88a988413001c5938b9d186210b432994a9188e222442d85fd0aa208241c38aae8bfb163421692fd0c81106e2e184af000e0d8c20d8a5b157e271455e441b8836001c55f9219117e220cba6804c8837001c90c88bf11061bdc5c786950c82106c2a88ae31515170e25783630b861f246268b7b17d234bc12c8c4d000e16342fe83871c4a22a4bea8d5c8bfb2bd44238a068b8712bc1b185fd000e170a2fecbc5000e2ae22e1c5c32c3e1684b0d45c38e6a1a643b88c2b0bfe2b541de844a895f005c257455396e6194c5ae44af8aa60d8c257877d14f21cb490c898f117e27bc2fe8b190ca62c72257c55306c628c42e18a61095e34a463e8a39186112be21686532952311c64984af111529865f08653179928c61b185531461106e20d842d03f21892518ca311565154e2a98363157e2c445bd8b5d16662c9c2168a61291a555255fc77d0e5a486445f8883131e27bc52d8b191caa01324f7cb05133b1634451498f96aa16344c745c3989a32644f78be88aa7154c1b185c3157e2674a54842d2e9230c255fcbad179a1bec320854d09f22efa2e1cc4d19322fa42e1854d09f227224cec887118a1c74ba495bc8aa70d8c90c88bf110626742a98a5b295213e455dc42d2571154e90c88bf1012154c34c961f0b1a154a4ced219117e202455d899d157b40e4b0f858d171d2aee5e28ab98b1a2ace8c7961e94f32c445bd9749164d154e615977918e914862a9852094c32c445bd96e3164d29261ff947107f528ee0d487a91f42166c37093c32b0928c649992310e9127161b1918e933b1a5c4e28695142a2e3a4c2ce331c960a646d2477d933a261238dc31507fd1c462c6854d084e0f221b1d2730e2258945188a3b0e3218ac37586e928de262437981a525221b8c1b1471194761df4518871914920e5c25e436382b20e5c1b144bd8e220f4c25e977c87930f2445f871b0d8a5fa21e4c855079129261e9844e88030e1c10c8400946328c4b1243638dd20d8a30fc3870c3d281e0988a0688c3143401a86ed08c215123dbc7b70c5529164ee8a4384320e1cad14a3bac4a0054518c66724e628c44374a398a92170a518d1091453134c9464a259852306c2138c328a731cbc29c4a07a8ee572438d49fb816e52922e3c5c728a926ae08282ea8b871bec8c3977884e709cc2e189aa8b7716ec4bf49f783e203aa4fac713127d27be12c820487930f2445146378a9218da48bc6f329b2181448b43e78ede0f9a4c8d43b1321274e2a6855115a12736bda83eb0741271634a86971741267634a86971609263e37b872d2432489445f8985293a1a54582498596121a645aa4971816625c24bec589160d0926124894901b60a3a4abc9490a25253695b92a505cd24a626984d10eb9175e6968d49091635ba284c2d50a12175a46cc9cd2a51234e00b8c95191e194c63c43558cca17d44a683549167416c81696d9052e4c5c8424869885a349a215c59911a501b6282806c81c310ac070483b885a2912414c54b1ab5200617c82f72095))))) (q (q (q (ReplayFast.packedGroup 6 0x40641d5823b2b09109e1a896cb002a40421a8c58906a10d5e39a849486a35b2c054842706a209ec47485ff18a6109c1f481a9279618246b289ed025a1f7c0fd948b04a220249d1882514c90d46b6580a9084e0d5c1a885fe86af5b2c054842707d20d5a24ad5f920721aaa1abc33f0e52125415f85ad06ae17622d6c5810b5a09449d1804b25f516b639a87af128e311c417804c892b1cd48dc83a704a206a43d795f8884f04dc1f4894f084e125409b88f30352294cabc89ed0cc20eac0fd8a0c892b04dc00a842687d3005c808813707d2109e2c48d5a87d3005c2ff83e906a318248088c5303524f2cabc89ed025a0eac0fd83e5104a20241a8825d0e990fa600b8c53202217fc01088e903524f2c4f6812d03f61824a458809104a0f941f483ab062e2fe412293a30dda1b843738347092a1b621f9c3d901d50b16b1680b484ff001cac2424d8b122f7a0f2c26704d2255a0c2c3cd2035058e0b185ba826f16649ca851c824f02f4af0411fa46e166407f84370f4a049c08f801b0c5e4e1c3d183f30309047e21b87a5026e4f6408f89ec826f10dc13480ff0b321bcc91a87a2824f086409340d7826e1cec16280a91aea035c6bc872d1ac2297c0f28d310c1e1a44467885f049a35ac2b98989034e60246a6424d9aea079469887ff0f0a31420f2cd75058a02a428e8d6b0d1e035c62881e5058a35e43968d610b121cdc40888a3104a335c1f885ad137e0eac57b844f193904de16280a91aea035c6bc8d610b1204dc379804b1ad6093469894bd05624854172424d8152012c3ff825105c61b0c9f49196826f0b146b091071f4234c4a2c8d4c81af0b146b08a5f0ec6314406b8d6b0de657ec7d08d311a9a1cc46ba80a90d221ee42d68d0d15ee262409b827e81af109c1ab82c51ac21d8c2c48a5f1aea02a4397868f10fe221c34f86db049a258c06b818d13aa343412895cc8d3f0b146ba868f1ac21d8c2c4872f10fe213c8838fa11a6243343c44427858a35843b185890dc2441c69890cd0d2a35d47d0872f1a9a5c34245978887e34a64885873703f60c5c40893d92bba4e8a18fc98901690b16162876f14be165c1f893871ad6109c6bc84f909e60c7c34a8d30884f0d5c3f442c589f213cc69882c5063e49a46bc431f8e5a343469884270b1a22dc42884a9090e35d49a1878885370f0c14d41e583ca0f0c18f829ba212134caca41e5863e0a6c0f28393063e0864a9f434f857e0b9a099c34f2d7a203c311885b02650c7e6288b9717da0a6c64e831f1ad659dc0548bed1a621a642fc87091a990c7e05485970ee64e1a162c6911ae90a6e38b829a836b02a4a9f81b5275d0a6e9ed82b11aea5b341de877116fe50ec18f838718a228c414d953f07fe2fb418b869305aa1fe48af927906a10a6e162833f077a31ac9ed943b2f2e0fd4b66871705362dfc93c8a3928024b5c34f4a3983660baa518c77104b209745f68d6b2a7e06d49c346d38e5a5aba320c64129aa1b4a356c1030d5928b62688b36942b0684a854a07a16e138a4f7c727013e138a218c431043a03aa4edc26d1c66273eb9289cf2e465d3c5cd42d185a22bf24e7cb792e462f9a308c02d0c2214324e2c7191979002e379800a936f1cdc6bb9224935b24340d487e486bb1bfc1ae8c71115d15fe34e868f0afd26ae1288208840b005c102499b802e587a4c7c0172b9d25d613482670069170631b85c092e758ecb5646a18c521814b5641cd839a072408f969489db13b43508c0d04b22ec24a3c7af13591b4e36989b6925f3534643827d16cd24a600b95da91d3162464848d38d1e549cb49887f0842094444f87ce918f06a47d088a78dc20e9a0eec58703b9221600b871c8a6714bc29b82428a5b14cc29682428af315e4442488b8f6220cc263892f1be512ce259873e8a130c6c2844889a56e26ac049488180c601a478247058d7e1c1243cc021014a028c437d15314d1116e21d843508b623ea093c437024e1e92423d43b2bd60e823d2c0ff006a09a43d2445b82b20d0c22d828e8c5b181c133862c8ffb25d48bb957286871c5c1a147f18b1a33a23c4c7891a99122645b885b2b16152c244954a8fb71dc48aa47c980be00d23dec6290c56017c4ca47a19392167c67742258a0a08923c2c25d16fd1e065c386651af112f644984bc8b87164c0d483a70b861fc23a6c58916e11b4e12e825b17191aae2c4858516bd19ce12e96928c83013412e804d04c22c32312c42d14f517de2fb8a7104ba2a2a309d7ff18450d0e1a18cd8893f53d424f460f9ac2162c69846098b1231122ffc589199917f66b4858b1a7117de130950e8047043401144ed8c1a13b2290c2c1273112be1ed89ce87e31b844dc4339803200b42228f00863f0ef4a82427b809200520c2c0bd0b324f640c281c884f306941d34049802e012211cc76707860d5c12697ad145a1d620c2c11f198501260248599030a08e413c83f307e252f49d19107073a08fc203935484f308e410c81850e320e4c0f242398092061405e859903920caca9f839d2979061605484f3009105960b28323030900ce01995fc82cb088455140498c1a012433385cc80931dc438c860d0bfa0cac1048a4904a20eac11c8049063e13d2024c60d0dee48644659585117e22f426588831012204ca9484af009a234c29083351992598c90890fb0c4a) (q (ReplayFast.packedGroup 6 0x744820809d00a63b8c031847123ea40fc416842680a7119c022816f207a410c82281fb01aa014c04681910a6a142481f414b82de40f482280d51c7a06f423384d10972052a0dec0ab20760c040ea904303a2410404e80451f2e06f47718063007603d415cd1a709a906f60b7903d208a035471e84d10972120c0a5d11d0a0102ae82180451f2e052c02a904301da03d40228f97007641140fb80d509a2235482184d50f221e7415c8f53015612940de904685731e3c3f581f701aa134446a903303a2027c95e8727145a0b1ca5b82ed0571074e28f904282df410c022816e83a3410c0228f9718ee052a0e1d043008a052c7cb41bd80aa01147cb8041021e06f443b88cd09461e3c41981c3206a017c35f904903a23a3c81f83ef080611620e8d0490c4e31dc82081d1207e2a5488c41d188160fba0e1c2c700be0b2c91e9032837f14d40c841bb9eda3f120d8d10f0297147c81e40c5807e1352022ce3d1372011202ad1171dc5011608780d51c7a052c23381bb207a10bc02a84a3096a3d4c02281bd1dc612040459047207e3f1420280c5015a1e7c3cd91f323ca222c9f392d1208a41247f28fdb0e9e12ca062c14b021e119c02a84a3085e12d47a981bb207a01140de8ee3090240fc82180d501163f1406280f12a123fdc41c81b12262149a0dec87701de4c6a02ac42f00aa3d4c0dd814b037a3fdc0d881bf24b63f94233810f1dc6121443b85430f1e4dc429a87b10a6506f60dd903d029610bc26680d500aa06f4087848501163f140e98eff0a7a15043878fdb1fca4b443d987c324ae156c24e41bd9ea6119c08784810a86410c771855b10ee10643c790450f8253cc7f281d124ae109a02ac42f037640f40a58e3d038601540de81b7058e3fdc39f92fb1fca074482386bd206a026482480f905ea2e8c177852e885f410c06a842f011606ec0a58485089a3d4c771903d037a3fdc20c85352089113606a842f011606ec771903d2082043c4e8442fa0863f1482081bb207a052c233810f085e120481f934b106a20e43ce913125a23f940d881b71fee3d4c02280f12b3d10be7e290411dc606ec81e803f0296119c08789d11ea606f40db8ff71fca4bbc26a41bb8296119c087848308fa3b8c81f81bb1f8a31dc820817126963d4c41c9131036e149a0ddcc77029611f481f84831dc6119c0879041037606dc0b88f52837703540a59047004206ec7fb8fe503a211f481f90410982120c77180f52086119c087842f208a13440fa80eb05da20da217c537254106ee02e811d0375103e41987b1089a004490041bb82f204ea0a5d0431186103c81e814b1dc611dc2178129194a04b42588ca9098a06ec65e833508ae522a262c8c320865b744ee44b1881e40f4821814b085e230c34089dd148638f4024960f01c110be4619043197a04b420788c3029640f48218ee308ee38fc21784b1103a1a4cb188d108963103c81e904302963b8c23b88c313ba0b1c771810f0ae62334a6e8f52885f277408f916f085e0ccc5ea81ba88830dd40b8440f888240fc821856d1dc6103c08784b909623d4c2629040881f110481f8471021e035480e840f208213149a58f53107206f43e98ff725424e14822456d80ba03540474537a3a24d2a220c05d2576103409b8440829703540a54533a5a23f12297d03f09023b8a296c01701ad149e9688fe48a1311bc82344c588e205c620584c12a9a21da087c0d502be043c7fb84c51dc6410c2b6817103ce3e5c8dd85090a4e089c1c489dc8a4f043c7fb8e3d0bd5142671e80d502be043c7fb84c51dc615b40f3904302e23e5c27c8227037e4eba264c6bf206913160878ff72086057c887903d24b605be28f8f96821f057c06a810f1dc605bc7e2816124aa3e5a0b7c10f1dc60354821816f01163e5a24ac4d50f2a1f4c93b44278a6a3f121a8c2df26fd03560868101020e40d47a98ee306a20354455897e87d33b8c81f837588e6411a076c47b208d03563c8879d01aa41240838ee302023d4c01c810d206a03b405592a30c42402c163938120650d460838ee302163fdc087c1732085035682180ed021a041c0808f5302163fdc087903d1dc600e423b84d506a21e443ce903501aa18840559033058e4dfa1abc39d20650d461ab8790821f043481a82f5020e3b8c03181011ea600e404b810b1fee03b471e810f207e1324821847109aa1e3c3c88833125621ec3ce903b03ae07440e990451fca3f141a88123020e042c06783e926821c5c1ba853312cd0fa609180cf0a6e14bc22684030db10d5e3ce903506a34a8c805410f821a40d417a81071dc604047a98039012e042c7fb8e3d208605cc1a885351f8a043c2628c772081043e0e9840d01da033c4c5885319aa043c29687c886a3041c771810b1fee410c0b9810d206a0bd403181011ea6025c07690450baa132c0eb91c2849b378439f423b8842179211cc33f035255e41d383ab0562142208fc11f040b0b1c054411f86a208e4629823b040a093408f835711e508e6126823b0b020fa489b94690dc21b6c11c43e9835216047688205049a08ec4f683e90e560c8c15f94bc87d316049b8424d86a2093411d858112fa1e1c91885270c350d4611d858114b9081611d8581272a4044b2785a100921b3c499836304a208143a4423bad9602a41f483512022593c2138a532af2) (ReplayFast.packedGroup 6 0x20c41788281002610cc25186a0815b02b40ad815300f6014c48f8065068613740ae8307031902b603d80650e2e13741c0406580f601141a980530142028c04a809f014a00847b48f0d20ce42947f780ef05ee01940568fd1215e076408c897a811b4b6442e406582a6014c03d8523011a0114051802120ce0bdc786809f1ed203bc0508fef014a42940339541015a019443c91530a6a243c85490ad0aae0332056c0dd01b601ec29187cb0d7502360528021014624ec52b9433123d01ee036805308ce08f403d863108be0ecc1a98881011a0284051809f014a00847b48f0d20ce429484e8fef01de5bd4260883923e644c48bd8fd106f242340ed8dd0811b1bcc03d860300da08f41d991130c2d01ee03693fb285e036c11e845b0c5201b411e86eb108d01b6029862f0c5649cc21d806d016201ec49687b702b2092203dc0b100da18ac939862f00a601ec221836f11b501ee056807b00da55041b1927301ae18ac37480530de6185404680db01ba29a435d869d05690236939862b016218bc21d808c816301b431586070dd649cc0298291125a110c058832b139902c6029806d0c56181c9398291125a55041c840ad80a610e43179273087610d403d83632a8201b4315860714de34e44a480ad052224b422184e90936030405883930dc61ba40a6853e81830c9c1c840b1852235ec06b86bb08fa29bc827848b1aaa17240c640ad8c5e49cc315843b06c6550403d8a6f011b25240ac88da80f701b431586070c5e49cc21c80532a821d8c491892d0886446446d86bf2c5e467c17f83eb06d601ec391406d88720d8caa08b5b0b1a18bc21d862b128625245c1927301ae01b40468b8680db18bc21d862b2a8210e41b1894312922e0c37186e909f201b2046c69d0dfa2d6c34881dd0cda2d9c2cd8973035e5292036cb7116b61634348872f164a1224543814d018614fc5b3839f0b3601b202ac95b29f5014e02a862f0c5611fc21d8fb9241e014c4a4814d023a048c99d405380aa18bc315847f1f720d8caa080a30052027c01082e900a6257c0c190c080f700840528391002a429450e8a690916280202ac05500a201ec4a484830c5101ee88b86290dd6405a034c029005e1d92032d4ad072901562418055029a18a42408fb880ab014408391c880a718bc315843b04ea033c4a4404782fa5002022c045008e05bc23e903c808b070c0348ee3008e035471e904700a63f140328f5300aa01147cb8111208e00840348ee3021e21dc3c787b124024b44bc081e11fca40ec8228723018201ea032c4b900c9014e0239119099e411c010840d008a3e5c0348ee30076014c7fb81d12082027408780d503ce14d402a9297208a230c17684c3011a40ec0f180ad033a40d448f80f7131502b681d9045008e44d48248a950ebe1d1430180c71a2a09ec4e4408d808e133c823802100d2014c7fb81d101aa4ac447b888f296e01ee48f8b4a80d3445c0e1404780a63fdc0228f97008e01a40bf910f03a640f2034d03f1dc60dd40228f9703a2410481f80531fee043c71e817126963d4c41e8799298e03dc99a9034808f01ec0228f971f8a04440e89041207e102c260806900a63fdc04e814b0f6621043ce887d091e011c82285611fca06cc7a98041015a03cc0588779206a0b1c11482b32f6a40ca023cfc500f6052c3d9879d008e03b40468fe481db014c7fb80451f2e02840d989211ea640d402080f30159023608793ee808f40fc0e89041081613047e2807b01da11540a587b31082123c2fd887d2696119c04680451f2e0444034809d01aa38fc824863b0cf64a2c80580470ef208bc0c8855f1fc9064603481d1208202740228f970222102c0238779008a3e5c02387ad0f3a014c7fb810f036604d47a982570161052e0e89041207e3f1403d80ed2696119c20584c1011a01147cb811100d2027408780d51be64b44bc090451fca40ec945900b008e030424788430ef608b41ab40c181aa028439381d1018103b60228f9702220744820840b0982043c06a883510722104898848f1be64b44bc090451fca40ec050872701830e74a5b408d9f8a40fc0e89041008a3e5c0878ee300760fa4046934a80f701ec0e1408d907220f4898879901823d7203dc4a3207e014c7fb80d500f63d4c0468ee3090614f4055c5e7270902360e89041021e110203dcfc503a2410481f84c100a63fdc0228f97021e38f40d98fe503b24cd481a91171dc600ec07b904308e201ec207878e80cb26e497440538386014c88b8ee3208e015623d904280a7410c02981d7008a3e5c2ea805500761252029c1fb03a241040228f97208a410c02984c1207e02340328ee3007613543c787b10a6a06ea032c1fb208a07448208053098240fc022806503850236821804501da3b8c032903d08ea411a032c1bf221d014e821805301da0194771405380a64124055903b208601147cb80651dc600ec26a87950fa6052a032c053209202ac81d9043208a07ec0228f9701aa06f4032808d11be267c0fa8191036101968228069207e019421341bd81f21322046c053209202ac81d81d503a2410404e887b0f9a02320a5c1d5011b043c93e84c880a702ac81d81d520860744820809d008a3e5c180816f207a052c7a9804101e2014c02a80630571014e0228f9702963d4c07880ab20760c040ea9043208a))) (q (ReplayFast.packedGroup 6 0x1a220e8c3a105620e8c0d08bf919de276415f8d0521fa080c67141bf9392037c13f859b037633e43b787a919de13cc2c28155125106ee2cd93b70f4106ae16d8a290d8505765f78c90824f04dc88484d3249e0a6ca9f405581520154aa081bb02be049c1c9851a824f5504622805502ba06ac0938c3e835755046228007015201544b781bf09fa2624884869b09d207440d541bfaa8206ec0af8b1d188a001c60d855900ee06fa0e9c5fb06f506fe3f78f2682bb550462280070376057c02a80a912de1c543f98c47037e1bcc939860304d2099c884851b0d362f6c2cd9113132a057423041bfaa82311400380550fe6311c90c88c501520cac61f804d147a08da0ddcaa52a823114054805512de06ec0df8049187e1f1ca628c472212005c34d86b311960eac25b953f03a6493a0ddcb1d154a55046228c410cd206ec0e9c0550152106caa080a900aa0cac3b884fd22121a6c2698a4903a35504622805512de0eac1e588cb188d06ee55281bb163a55046228c410cd21be40df8055009230fcaa08c4500aa1dc418889c52abe28920dfc0a9083601520ddc1bb026e30fa0ddd541188a06ec02a408590aa218404240c3823e4a6202ac04d0186306c02a8c45002e06fc61486910e2106fe02a8c45002e030c0268c1b026e271461f811f0f55015602a92b51881030e02681bf187e1a3c2fa896f0152015462087c7188e550462286f7002e48644c780c3117e0944210888311360a143e78c28837f015462080a912de03fc4c483b302b2143c3d3405580aa21b43348b1c80ab5504622801500aa01343478691187e04dc61440558c6255040df8c450ea222fc44d8c47009a17ec34e868700aa232a0dfd523188a1be408f871d117e06fc614804d0e5e073e34888a283871a44a3c41bf988a1be438e88bf11061d8c0548137220e02f461f804b05d60944a94804c837b1994a70888d09e106ee02481279882049c347804c824f484412887190376049c30681f8837730a40de87f3188210b40dd41bd985201342fa8695188a311c4d5898e8377311437c80c283630c941a741ad9592096c546419d886e1e920c8c32b09b105fe749846d1d1905c612e8b6681630974543408d81da5cba012c02501620234aa0817111f200943e38aa9155a1be4b478aa51542162c29c804c82e355040b84025aa822abc0bf8aad016a0094553417faa8205fc5568025154e00541cb800082ff55045568025154e5a3c55286f70e5a1f6c550817105f601320b8c0171559023655380252a822ab2012c719004a1c6413d808d155201342fa868f0fe62abc37b898f04a20824277943d153d0096556808d004a2aa2046c04d0bea1a3c556827b2d5622fc45e889b21de05c4557869d011905c637c80c3016210b4550416fad46468c1714169921a063c00a415d86ce0e4a0a7cac5159a122c561414dacce18aa0a5c6990fa903be1e083fe81db03bc3b780ed015103ce2b58b3481df03b407780f282472e245898aff04c22cba08dcb7516f62fa412c8c4c8233273c712401f8bee007a087c73f020f1b841d040f38352229c4aa40ef8b2203bc07680f30e7e1b84ba382c3016e3d6c27040f38aea02da077c59101e503b6077859101da03ce39f86df14b103b639c80ef0b221d8c3b78ed1017a03b2077c4ad092615d40528591026e02f44f681eb10e24e8c203924681db16440d692fb069e176206ec1a90b26558c3a986e10b962fe44b885e081ab05a41d340cf8b8a4eda066d5030399031e15f83bf0749030e0268017282102c605888f9095d02c605888f901861f1c0638aa915361d8c539839304fa01142ca83fa818f030c00a8aac81871c9427b88f904c60e3a060c27d008902c6060814f01622ab2060c0c1002a2ab4b6980c191f2268a058c8f90f8e2aa437c80070e3a232441580b1065e51aca78866b0d6d02c654e831707c60eac35f9794815b20fc4384091aeae247a012c015009a00949398aa7002e1c641cb90210d1e17d447c87c7155e486445f889b117a43bc046869b0dee504453982550e5e23d404883ab2b0a166c05b90a522a60e747f783b90af2140c08d877e81230cfc47c87c7155e1c5484695052a160dfc3a2828b03da42b429a909d215211a40c68a9e811b1194343805587564f82012c04d11f209440128aa70d1e17d44c787c7155d009638c8017072e39ec00a871511f2180ca6287c700be2abc90c88bd21de009434d84650756541419f823d0a190096a62805f0c0623fc38a80250caa195c135840d00aa143c4ba40858a0a109203dc0b905cd01960488888806f0c6c1d79532803f2a4c55382591501004e50881cd0f0602140e7400180f6148c03680532a821bcc23383530686011403280b10026001c00f80d70c72030c0568b2501823d647568f63235602348e580350f1e00dc02d807f02620002061c07b068601b40328013003e25d438b91452a09030603d80530026001c02283530c1a119c0608ef523561f8c44b86788183004c003860d08ce15ba046c717048218d41214013816201ec022835300a6119c78680ad00263da404690668163014c03d806d00ca0d0c38b86f300ae25244b4919d04d6241c12183810a624af42424013815a014c786807b0a4601b4032804506a61834233823f247e116c7b490970072217412f94b90f1e1e4483e90a52396) (q (ReplayFast.packedGroup 6 0xeac10c953f01510ae615b82b50eda286c4c181310a964eea15bc76d146d0ad62c985c70132027405481a9018e1f949d793710dc2380c7ad84d70e190ace5268a0f14cd0a6e4d789c7017e26ca14bc9dd1ced0a161e2856684cf1f940638410837b028c010886e821b491417540c1928603044d34035806a2414ba1400b8f96002c0de810d020202a437982eb04ce189c19f87bc80170a143e5977d037a040408687c707b24394175862d04d20cfc1f6800a805300844ee8028850b1f2c31f41f98e76101a00dc5210151000638b86f308be07e429186030a56006c117800111f60d941b4836f01b2536429e9195241509fe024849884eb08341ff426b9bae1cfa12fd2b724b607320f0c59303c24edc2e289ac80b3111402c82ea80cf019cb7d41338b1a097434a842d0265096e39383fe848715ecb5d86951a4908e619286b90d85077619a95f3075e54d414b835c81ab06a406a41db809a005ca94419b886e00ca089c1d7099601d2014d0a906a6028405180a51fea41cc0ee8fe306de0dac82d90b50466076c0148fb702260e0c0cd87e1082e1f143a087dd091a18c48d44029a15207747f180a320e60dbc1b5880102a6027c7c0802906a6500482d902d116647c49f541dd86a602844f98ff483a7571c096806104a25d2a0dec83f07b60fca0d6c0070e39053e37987631f4100de56681d3006e053c0948ad10d3a06b20a7c243006e1a6c0e986f112021d8407f910915a21a74565870724e65314301960d04d20e3c20689070a1900de0a78ac703a61da4378873f0b0207740948ad1006e2adc038868f01be0b9445188cf05622384b2d8ab1067e0e9c0cc8747142e2b120a7c1d30ed21bc439f858103ba01c41f39741029e539a01bc1dd006e0cac03881d3011a0e245588355035900de0ee807102522b4404681d3151a00dc1c48ab1037a06b695a8aca806f02340ee81ad151a01c4347812915a22adc01b8ab1172e08e45618ac5029e161ca7342558ba602a20eec1d3256a095456881d30ed22b2c1888137158a0774561425583a624043e38255151a049c56585fb0e4a096c3b4838f095e037c5618691119e22643428311029d049eb47812684b75a3c08f4255858e090e29281d3804a2b3c0e9824301be04a40388ad104931a3c4944243959e005c48080df016a1f1c56586f9244a1a4409b8ac283a716042b98acf00e248c4046c2430b1a29ec04686f1023e1dac883408d950e090c39a802503a62a0454280170bea1ebc128801f011a2a2437b9219282222fc210889b0f9e1892046c243023e1614046424383a62a04478824314f61a541248255150e0f1c2cb85bd13362a2212ac24303a62a043128a7b0d2a00941a681d31502090c53d86950492548c544872d119e009428a8769256a4594541870b0be65c2c53a4249aa822a1c12181d3150229ec34a95c3151218941e48faf06162a0a121c02503a62a04b3c8a8704aa090c09682492e65090e1218a772cf22a1c0e98a8104f6001c12a8721119220ac012974914e226c4128969315090956b3c8a8704aa0f1c05d974084ab59e454381d31502009413d8007092e09263478a8484872e5c0e98a81150a17d439788d30b32005c52e8a8683a75a3caa08a870a3a29ec1e3811f14fe1bcc478824315121d8c3e38a830df21c7c45f889b1f4229f4155869b03a62a12121ca8714f623c43a0824314e202d44c48a85034e584c53e4243a0aa2a1a046c0bf14f901a604696ac806f1bfc01b401b803601a2120c58d0a51031623b80c48157042c05542378b0a4cb2117c60b148108b61b2899084531544414420f88ce153a0fcc3412ee507b630186f301fe05344fa850d067e18420f0c2b7276e17140d480c7121105d6aa081be812705d4bcc8092837f2c5c0f68251037e2d045a58691169a005c06f81e1136d07b60df8b4b169a005c1b1812900e22d3c37b84a12821078610780710b165a3c5a241d1ad1e01c20dfcb17169a04dc00b8129169e486445f889b110601c437b974916062d2c0ddc68f101901c60388bb903a232ac60e81bf0712319c9bc81bb01be457c3ea80710be106fe03881bb1392037c68386f7037e2044464871f0d0213cc2558736837f30740df8c6700e227f20ecc007243106ee2c681ec80e3074465581bb1a0e297468285810de230743b88a172ac207846778cf910c6218428281d910ae21d40388743071a2b220ddc1d119560cac4e48d05002e486445f886103c21b840fc81bb19f2278c1df83c1121507e645e90ef139246241d883ab17f233ba0f0c771275e16047d0960f03c233bc49a8ce283c326e40dd8cf883a306fc1ef81d1002a341a0e8d67919c627240df8c67075e341450b956119de33e42458f7b242e4e220dfc33f1392078468186fd037e4e540e885811a0a1a742fd81f907560e8415889a083f3272406f919883c34ad40df41d1acf205520dfcd07037e0eaca85819913921bdc003871d117e21840f0815503a203b467c87b519dd07860df83ab13921bdc003871d11820784b0f81ed99c613cc08f41e18e1255e4677407193920caca218fa100e207ec4f28cee83b3152c19e41d1837e272419f80070dee1c741d58bf903a20ec467741d193920eac3a289c9067e2fe467783a10562001c37b871d117e226c0e889c90dee1c7445f889b01be17c468292250aba) (ReplayFast.packedGroup 6 0x19e03780790f221e74ad284a30f2a1f4c95081d701e21e3c03180cb05fa019c1d484c720fe027484140cb80f21e543e992a11ff20b1c8019036800702fc0eb80790f2a1f4c950878f008248e41ef8ff901964d1c00186bf1ccd000e39787eb058e39b415c8e5d059a0be471b82bd000608cc72740cb8e622cf405f80790f2a1f4c9508ff9058e032c16782cb1c6239649c08e05073a3a12065c1d701e201e43ca87d31ff2010491c83e3104e205c41287f7017e1e443ce92a12e7e1e3c43591cb07be044c50f86d10d8a1cc4396835f23560b5499480cb0b61044e0898e67058e0c14b6741139c761afc72740bf80de075c03c87910f3a5694b9f878f10d6010491c879300c6132c08986cb060202c439687310b6102c61f1882b25e5027620a821681371c4ca8b409989a227da04ac4fd131213a41a440378d2210b451597f8804b009457c809d15e60264570873101622bac2c1809b012a17d446984ef0bbe00da058c0b109e62b62058caf9013a2bcc347809915c21cc42c3848b10fe213c21684a8813b027409b8ad8813b0264570968f15d6160c57c8731004a2454348848b116e233c4338505046e0b443e3800b01ae277c55a409b81322e5c56c8af9152e2b84054968f10062bca04cc0992cbe2bf204cc0992c4a03b404c8741122a069c18f409981da02540124097a9ca070a042c08515f5025656c8af315f202c43ff406f812a025c04c89f900de22fc42582ee80df026c04c806f017e0f7c0b480148137025404b809913f201bc00b8653145d026604a809b00de0254507889d017e0f7c00a88c103b222844338097013202740a3858f05fd025e04a806f017e0f7c00a80170132027404b8a0f113a2284460886703b206b4390809b028e4db42a88247063a246204dc09d0136047cae2409780de07945178017043e1c8404b88be843f152403741e580de02fc1ef8015012e22fc0b4c1d9028e29aa04bc8610132027407682d8812b025404b809902d229ac05f806f07be00540ec88bf10c2291c04e968f01da28bc2b48a12812b01bc05f83df002a025c04c816914d6076445f833f10c2291c3798017012a02741b1968f145e15a450981a92af2069c4aa8fef06da079204bc16900de02fc1ef8015002e088c44e88c103b206b43908a510df2087c04b806f2c5a15344f5422380de02fc1ef801502d2088c10f872f04c2025c52889f103b21a444ce88be812f01bc05f83df002a1c5400b809d012e026c379860324e623fc19f829b093e41c41a88f7e8537180c0a694c524e61bcc03780bf07be005438a8017012a027404d833f0826144cb56823f20e1098603780bf07be00540b48223043e0984528829b117e076214dc099013a218407682b284c301bc38c82c48447027404d85fb2bde1a2c5288691026e280a0b4c16900de02fc1ef801504235a3c00541698422087c0b488bf113601bc05f83df002a027404d8a470bf60f4c288868c842302543e3416980de02fc1ef8015035a1be4449821e828f02542e740bf80de05a41088017017e0984b2c8996817f01bc00b822302d202fc024814703b20a6c5354223842201bc05f82230092265c37d81691109088e0b480bf00de07641308223130e0a6e3f982f484c301bc0b481d9000e084405f8a510fe60bda111c25104ba0984037816903b202fc4a28223123508460b4806f0422005c93982f6842305a4037809504220afc108816900de5a3c519821f0c060bc451f90eb13d6169411a86b500025432108c169017e01bc108829b12890846b47806f0e32002c10842f180de1bdc17842ffa6da288217bc71d0df2087a17ad6ab043d0bc6442806e857f1f1c519821e8537005c90c4169817e0a6c0b482be85df027404b869512a105a63b8806f012a026404e8097013603b42c981a9275e36b43d486e11c0637f426b8bf92af605a416f8f60857f22fc44d88610132027415f8a0f05b34db450942bf81320274159d36d14110a6e14d96250ee201bc1958719012a10f452480b5077e0f040c6429bad1e1bccb6683bd036902fe0378015017e5a3c4da85d300de026404e89bd141e227445088c110ce07649b6829a817f0acc15f89b5017e259215fc25106c601ba159c9b300de26f400b8147136a0acc45f886100de005404c809d01520cfc09b836326da09a448b89ae856701bc00b82598a921c820a3d529279a283a05fc25d124d01beaa082ef00de1fd444c968f056501beaa0806f12ba0bbc0a389c1012e5a3c52682d9128101be1778099012e0bc40d4806f1b5a26e2037d541028e0bc45338259113e239417780bf14da270404a80b9016601bc2cd85b50b7256a407589a5057e5c9a178d54114360bc4432889f14ce0966aa082ef141e0962178c099013a4db2177d541146e08144ae811f2a82025404c809d0136299cae28a4d026e27fc34890c91436164c172c1a711f90b0e8448ffd07c241da15cc3032d9d0ade25a938e856b07dc38641478eda051c15a859707820efc9b786e112150966b478a4c828f260c15a82212a7e0ad44f18317012a025c04d895d128209640a3833307460e840d0830300450ad604a8099013a0ad43b68a1b0572244c9b6886322be0adc25f8983134a086455189412ef2257419483230aa50ade04e8099056a0adc3b68a1b26da219c4738a6d0572244c30f89a51ef6)))) (q (q (ReplayFast.packedGroup 6 0x4cca018c0ff00624fd414897c903d900c6018927300da18ac30293332c5d00c6033968f01b2523c0f6809101ca02ac01881108157523c134809500ce25d40d289808123019c04a801501b2523c0f6826904a202dc07f968f025e06ac3b4839101ae01140ae813312ea0244497858301561af40799333031a055c89140ab812a005406b8391008a049c2aa862901564b24029891f1662044c52a40ab8722011400a80d7266652b407980ab231a09bc48f413380620c7a097d48f03da09a403380ff012a5a3c37986e501820d1c088c19b131232149ca80b481b309a407f80950de60c9416d86e50dda1b9c37586290182103429d40c18dca1bac373893f100e03641ee40ab96622c9459f8a35170d02460d7817680cf5a3c3b18067029e024437486eb0dc6181430190172ed204bc055875b07ae17840c6887126661764283810105d60b9c4ba839d0a8a04740e240aba02e1bccab1806701fe5a3c7ad91bd031a21c425d82eb04d21e8a048c14f012a084400a80670ec65a3c3148571029220fc392963d018204cc35891bd2f92063443891170bb20244055811082671c940de82aa81831d8c10880950ae21c9441f870f0292019c07f828d029a18a4379875b29be035c060808710e224fc209810107320b9a097c7630d861d643918756824f300c13e8b24822b03b403480b729ea1c3c410411396b61a445c14111967e16cc1614095a46e02540f68126812b48dc04a40f18b2604dc17240cbacb656a426583af066a20ac408878b07c60f94b70914d01f2075c0654087aed21d8c07586b70d860c1c3ac4075ad9e1b0a02bc5ed06e618ba005c001117e001c451961f0e62015a000c00b09f20002005c00b0002001c390921900ea274c04384ff09d61ca407585bf2a35021e19f83cf0516601203ac1ad0df2001c39092190a9a343a005c0012d1e001c39084f90a9a04a2000c00b000e1c840d686f90dea486438c8ca50c6e1f640a9800108be1e9c117963311ba1b7c28581df241616bc06c8993010e32ec24284ef0d45002e0038721035a1be4005811f01e201542a6812900ea355c6af867316d903c6003825880eb1ac48ca94df08be5c540ef83790d5d01be037807481a701bc93140cb80de3ac2064c06f10a502fe03790fe816310b412e869502661b5436b86232c7e090204ec3ab1491019e3b1823880af015c8c08d5480c7015caa08d5480af30f400b80571a9604dc02b8d4b06c60944b378d1f0ff6354c34889b680af2da4aa08c3d04ba355481c866f0d2e1a545eb8d1f017a018c27c8d430a92015a031c0bd19ee13cc2a68d4300af588436b89a8808f19c4339401180220b341678e50802338841658e22800b015c03386bf00e6130c2638063000a428474b9083002202747be809f0202011c9588fb321664afc803818103ce07040d985eb0e7e0fdcbdd4047858e02747be9243036e011c81482c920de0c3c468409d858e0b3c1659029270241ba008c0111e4501e60f38930800b131c2618063019201e474e8e65055239dc36e82c7227a001463b8dc1059e02749c08e2e80f3131c2618063016201e4b4f40b1858e001432680cb0dda02c405f40cb8c8e193429886ee817f24747a840678b36132c26384c321ae019c86840578986131c26580571fc23f74033d13d01da5a7a02bc4c31fbe131c03380570d7e3f3202bc2c700ad02c6187824a814b005c4e7405780ae3f2c9c080051f860b3c7a64057858e0b2c1648f4d1f86015c15b400382da000a04ec0a71ea20b2c83593530f1e1f0404e8b2d008f0474023409d8ab6395ca7f8fe90226057c0c080031ff501e627793ce80cf105410b80ed2279018e16390c720fe018c7bb82cf0596409c9c0906c80c70b1c00240418c62005c33b401186de22ea001c00300ce02fc0eb80790f2a1f4c9508ff9008248e41ef82c70d960bb418c80ca800701e43c8879d2e7e075c07887950fa6081cad28003098624e2001c06f000602fc0eb80f100f21e543e982070f221e74ad2858b25425cfc3cb88950fae1eb43c791cb1ff2010491c8793013a04d4008800f0222045c08a92f32e1a51043bb878b1122227c253826500c602c41658319278e262c26385a3014a0d7c1ad8701050502968e5828101a5018e0eb91cb10361fac031934721ee37442d180a481a7034c097937b0cf21912097c6c70df219e432140d38cea1804adf87030f19029617c82bd077644a434282830d8e0d8204ec1d701e201e43ca87d3040e019c00180bf0f221e74ad2858b25425cfc3c7881b1ff2010491c83df0f26018c0a5887f22be213c05280b101a6027416682f91ba25b842d183ba813b43dc12b809c81a7162c16394db07520bb4065d6cf210d0276097806f01390296037887f109e052c8af80f100820b3c18c834b075204bc19b84a9013b108c3ba406780de075c07880790f2a1f4c10387910f3a569425192a12e7e1e3c7fc80412472018c0fd8067062e0b3c16592bf0632262c1d484c70b3a2cf449c82c702ea0274811938101a5027618a809d20de3fa405280ca813b0c540a38ff1013a3fca0a3c0a3019707bc0c640678082075c91c80790f221e74ad2973f000602c435f81d701e201e43ca87d30f221e74ad284a32542010491c879303f6019c06584c7098641fcb4f9082822741441b394d881970eac0318dd101a5) (q (ReplayFast.packedGroup 6 0x48f288c50fa21f9c01382ae81171cf439c816702c2369498b824c8097007403a836f008a0e1c1fa86f30de2001c012804b04da273c7038de502ce05846c793171b9d01d600e8e7b000e012c37986f104da046200ec6f3009609b4378801d1cf60294712401d808a0cbc2ee83270dba004c65880eb0de21b7c1c985b70046007400b854d1d39007601186f3009609b436e86db0de2273c00e86bf0cae489c2f184531b1e11e47144045808a012c09086f107221bcc1368e25139e13b409180571296046c1d78e6e808b1b6c37086f1008a0c1c18296b0808b012cb67401f840a2a4200ec6f30de2276a009c6f30096004c051809f0042517403a8e331cb6371402b82cd091a25644b089530d3a3a82009c01f020a1cf439c8013003a01146ec88ef060e043a022c0e909a222e4475401d803e04140458013003e007436d86e10de21b7c092853b09a21c8c33f96b1015d00ae4e78dce8027039c072801f00961cf4653802b008a023c89f92b70025023e07383fd03ee04944754045803e0414025802b01ca1cf436d86df262e50b429f8099038d00ae378815102b60e4c58d401f803a00ac02286f100961bcc136896b13760e5c4e7801f011e042470781731ced023e36d86e127fa0df400a40458de200ac379804b04da0c9c0228025139e363c712942d1c0e05cc71740458096007401580450de609b40038e330096007401580450056001c02586f3003e154474e40458de21bcc13683931b2e389402289cf0246007c14c804905122c7a015c01d00961bcc378815f00560f7c193832f0bba098c136808f004608546d289851c6600f44e7811b1cf650b42a68e1b0c9e48e2047c02b0bba1b6c37086df09d2275c33f402b80561cf439c808f012e026c1838303021d026e36d86e10dbe275c0c6409780561bcc378821512ed023e00a807580961bcc378802128ba5c74719402f80ba4aea015c04b0dc20074c02932f060e2f541c3923b0e721b7c03a84e3277d0076025802f060a1b6c36f8fc7020a0074015808f227e0a4c198815310324614142402f860a012c149828f003a00bc11686e105c204ecad1932f2755024e2a58070810b025c3da40718b3e0212036c59f00d9008eaa0802280df228c39b88e1019501b6282896c80a71cdc40888a311c2205437e85f31ef2596ca4583af13324a6436981170d521a9c0b080c88047008c029806d03a2037c306827b000222fc45184f302a901b6011801700da01c413d8001117e220c44d806f03b6086c02686f722b22aec0dd864080df008c036806f00e101b6b47805380da01c404d802300e2014c05a406d8046037c13d80011182024c08f87d50a8e1a3c67e827b009a000445f88551012220c00b80bd23c201b44d44093804609ec00088bf0c1a037c0aa8091823e228a037d231037d01b628c81d28047279c0378091077a5b340d0806d13c60c9c011406d81221dc403783bd0896024c0368cf519fe02a452286672a7e34540fd86130ff90246048968f00e2308c0368cf501be14142c289b909e633a407086950eee02ec1a64091815201b467a8cff0b0601bc6578c2313ce037c6888019025201c468a868f0b3e22dc43380910f7e0fc405e83ab036228542ec409180da08dc67a406f984600b40948d1500da33d40488cff0b3e02ac037832b0ee231b419a86ff00e2141468885f5013a25b2048c02d00e205d412e8c6d066a04a468a86ff00da33d406f8d11018213cc674406f98da0cd401681291a2a01c40368cf513c232bc1d7817503ba09742cf85a90b4e52fc4058a352c8633fc03791e509e63db404840ab805a01c45de869718da01b467a80df18462e5c6748587015503062fa8505236102ae0a081be8137084405a406d80da21ca048c0b119d101b60768d11003204a4038806d1a2a32bc0d4859326e21fc42cd80ed19d21a4406f88a3119e238444c95a918da0cfc2e1406d93ce1dc40f0405780ae014a02cc87100d9015e02c805680db2f444b1405987a64654227405780621c641cb84bc80a70054018c053012a00c2029d62500631d9c0c28031015200c41c580490b8e1d9c1e180170fda07ec10c821d04fe4c14387875b0b36267c08f8057144e014c4c694bc80af453c2ed405380aa34ec6908ae5050e3562018c1650b9a014c018926880a752143b383cd04e609d2018c767044200c4a428202809f2ebc02c403186121c6a016d625003303fc04a86f300ce006401680310dda1b9c375833f068e18a40a6819d13124b94547403180623d6c379968f012a03fc033801903da13442e8887106e203b42858beb12e615f49ca81af11f900b6033803100a6013c379809501fe006401686eb0c06211a016c0ff0c5607b4a1d828f2e4e4fea00cc0a3003200b406d87290181014e04a8ec12a8203c488a404f80620254aa0806d00a6024402b83910a6a013a02bc09b00ce00c4aa0809500a653ac02b809105d600541c8928b01ae4634079406d80da55040188067012a02441c8891f05a6065419281f507ba5f2418f409181fe1bcc048406d812a019caa080310b3603fc379806d07220246394833f0cd660143de83cf02a60634325406dadba065400a8b31027a2c9459f884d170d00c607f86f300621ca419f87bd0dd21814036897502b2068a036c0ff0de600c419f87290f7a180c302962f00da) (ReplayFast.packedGroup 6 0x39947178e5705922a640988b9c8053004c73f8e6507c2385a00ec003011200140c180130e721bc451185dd04b5002600b893d000a000c39e87390012003c0c480170499003e001873d0199002600484df000a000c009873d0db61b8439c86f1140e0ffc00781830312022451181c72f7a0e140f8831301d5003e001873d0039002600280030e7a007400186db0dbe060c29f4005800a002400186db0dbe0b840bd929c8013000c36d86df05c25a5408e929c800b39ec01180051ce611bc73b40058046001473884751ced001600186f322e9000e00480050006004c39e87390d86134427c84fd0095002637083a300120284002800300261ce436184fd061e0262004c0090dba1b6c007865b0de200bc6ce8d9100523692017c02f0142000c00284fd01320bb427788b109f2003c23380130de61bc40198083013600e495e801124122c1c58785491cc900e601d8039007a36c40db8dce805f00140048484805318e4296402180261ce4361400f80261ce4361800509f213f400184d10e7a1b84189804b001e028c04c83a2801f1cf400184d1000a13e427e804b020d002600980090006136c002873d0db61b8439c86f10d86369427c84fd0052012c6d08d891b32010c6c88385011a0d6455540098006136c002846700261cf439c802909fa13e423e86c3005e012c0048e7d1cc637c4bc180f7008a05ac0108f750102390c3cb8313100a1cac46b8e128013004c39c86c3008239ac00482a70542388c0a18e38801300a4002847d005e004c0208deb02d61cf400184db09fa13e439c86c30096398401f846700fe1e3c3d891cb009e38e49a2800f0011013e00280131cd6008439c86c3062604fc0c640418e7a000c26d800509fa13e400987390d860104025c755062a0ad2022c2a900e50106020804380261ce400286c3062611f4ab484fd0006136c09f94e28083001427c80411c96390417982051745010601f800508ce04ac1638925000900be00987390d86001427e80031d1239946fa8e9d26a603dc01082a90f2e1c9c4028e7f05e6235c1908e1707be1cac456831302be3dd472340298a6a000a002c005008200bc2798028800b00140118043005d010636d80050dbe000c011802f08e201042a0804388f601d2020c0bb0de2277429a8ddd02fa39ca017c005005e362405780bb1b0e05f46cb402f804604f40178d9b012e3692017c0050de61b6c36f80bb0a8200bc6c340059b42000c00986f3000a01047328e89087e24dc2068535094637042b18baf1bea377c03c80b51c5d01064e580228053008c379843f00510016748802308e63a72001c6db0dbe14ec00280ab000613cc01186f3087e0102001c0ab000a008c001804180960112001c09f0082001405580130e7a1bcc21f84b9081a128c19c8563175e013c03c820b011e37046ef804300060bb445a8e16813f001401180ab0026399423d8e6a80f30aa41518e3280e70a741518e4b028638ca020ce9b000a008c055847b1d3d001636d86df0a761b6c36f853f00261ce4361847d09f213f403980ab008200147348e8b1d3e3a0407b82a905e64d4c3cb88050642235c1ef8e1903025ad2020c5dd25610016055807309fa13e400987390d86029423e84e90db61d6c0028e7d1cc2384474180f705524d4c0c081e700421e5c1138431100a0f7c1768320800b02ac03984fd09f2004c39c86c3014a04f423381e3018200fc0208e651d3a03dc15482f324120014069404180261ce436184f909fa01cc370804100f2386a020c0ab00261ce436184ef09f213f423380730dc2010403c8e0c808300fc0f1813d01ee0aa4179935301a61e5c44a8041018a02ec04f40c58de61bc42e082530b4621a433c40c188fa1b8470980798302079c03c94f7044d029623e8467002603d405297831cc63a2401082a902e64ac40408e7d2dda1e5a052c0130832399474e82a900424d4c95887972dda39fa039c0ab00261ce40608e5f00e6383c05284fd1cee229423e8e710d8639ec062802105521e5c958880511ae39ba052c02300e602ac39e86f30e721bc473b85ef08ee11c414b8e711ce600bc0cb4073815603040398e77014a008c238847b00ea39ca052c1e7021613e4113817905c101ce05280130e721cf4a4d80730d85029639e8739014a211413540c18db61b7c29f40b5859e058a055c6db0dbe14fc0558da1015f004c6ca86f10176361c08e8d33280236141758d8f059e18cc10784f9004502ae6cb817d14150296009817d02f2067a04fc09f030e05f46f1409f9b9a06046e4409b8136027c6c7829d1c3d027e151863c8137004c6ca8e23053238e204bc47508f23682008c013002236d46d882c91b65023e011854d2c6d01d639e87390046012c03a805d01760932046c01305420a7c6ca408b8c72035a03ac6f308fa4aea019c05f00261bcc136803326aa111c25c810c80e7004c39c8576805301cc014817e809711ec23b8e8c808b272c744402980523d546ce402988d611cc6cd4027852a0ab200ed2b70399004e022801d0dc2009c36d807506fa0fd4025815b02a6004c39e86dd0e721bc411a865b08c614d42f780290cfd01d600e83bd0089012e013801d008a004c36d86e107020facbae4027803a09dc1a9804507be0c5c378807507d60fd41c3836f00963a0c70d8df703aa022c012808d028a))) (q (ReplayFast.packedGroup 6 0x2460008a00811f00044e1408d800231ea045c001185d02260008d348107000465c40818002349a03fc001182501e60008c0280eb000466d407380023282031c0011ac901860008a6880bf0004531405d80022dc202bc001170d014e0008cdc80a3000469c404f80023162025c00116b501260008d7a808b0004592403980022cfa010c0011661000e000801f001200546bd80111aca4a6c0108d3500a600040018025004234d400b804d003200a409880b11705000e000801714d208640228003018e0cac077818c8007000400a8d7b003e00446b28039001206641d683ab0005011600083df2ded00e60008ca12d9a0ef400880028067000400a8d651af61554004929b0095005e00082551aca5a3c000801704da00a402682551aca2e5c69a84f90089005e0008b82802b00740008763001e34d4b2f80091aca160c05497b914d2019c014805d0e1e10b428282d7288257440a4818c80030054000801901510056b478000800f17e40044001803a015c0038a05002e02a401c80490002005401987710656164c004804f193235c469786fb05f5013e00a80170e320274b01400180ae02a401c804900020cfc45e90ef009e014400495790b2606a41d5938d26e1013e003811f000222fc5028d71039e34ba01cc0a9007201260108031002900e602b8243002e001c6ae9219117e28140484007800e09ea005ca4b0071001e00e8057023e001c027800b2c3e012481c823116b90126003805709e9002e02780570016012402f868f0d2a2d6465b804d000223244159589025a139a02fc68f0d2a34da024c04f00022304004804901c61a3c00080570c1a0cfc1218d3700a3167c1d8400b809e0824128800b009e001c00088bf00a210b4441952903b63e9c098841b15ad0146441952925da0132027c00b006209ea005c00b0ee2183400785cc801702a430685f9001200545cb918f00ae156c005404980ae0024005c585001500feb6882e6805300fc0148cd30022356c12a80511ab6312c0278025001235cc02482290262175c30e404f8052334c028801d01521dc4007804e80530144014405d8aca505a028c03f0012141439887630e1e15946968a4f1ade505c2eb91052e1a166c44f87c70eae1a6c32f403f803e334c01f8763005335cc00e8028809f35cc6ad804f043234b4527832b00a200243b8953f01de0efc0c680538f76008a028c219149e164ca9781a7035204e413380348053017c02e872d015200a408f8053253100a66ad8c4b023e07ec027805d07be00a402889ec805335bc69694170e96551c364812d220a00a202fcd5b192e013c02f82bb04022bca02fcc9702be01746ad804f115e0aec47088e303f62024430881718962664a4593ef025a5fdc014405d87560ebc64b833f07460664abc80091ab6013c0688409075e325c029c031282d01466ad8cd30332293c0d481a1009e002402983e300a22f9c05e81b10bb1014e412882310c243bcb4184fa80a30cec669404f8ba6166c9db8648809714142c480fc8093174c08f8092808b008c338825d08524094251860d087d010e84a90910ac23faa001c0030369010600186a2807f000c7d0403d8006143201dc0030a2500e600194d88067000c9d7402f800617aa015c0030e7d00a6a978008803f000c4bc401383520022008c00311510036396800c80135504004802b00c5002600f8011002a000c0ff80130052004400c802f0e6a1a3c0048031817a06c419f87290bb206841e883a2805f000c4dc802f1a76145c008402f80520044396811f049100a60018955000626e408f80190022000445f88551012220c00380291a8e0cfc02681150476074a014c0190022000445f872d0052351a015c0570021007e008801f0092000445f8883000e00c4031872d004208241289529005308ac68d40218006583a00fc01f012a589200fc0030022007cb0785cc803f000c16380110062018c9d7960f0b0200246a34011987600b46a481711aa200b46a480110ffe347200ec0031371004e0018954802328742778b97026e004c215801100be01740304013972e02f40d8859909ca17640d089ed03962444b394011888a10aa007c003220d0036029806e8013005cb0f86911782006468c4005800619f405440038042000c00280090de609b402893550dbe004c08692070db614fc001800500121bcc136805126aa08fc4a681890026043490380fb28ba4a14006800f0db61b8439383850039002600880bb1d3a004400480050006004c37986f1005600bc7328e2f003e0a9459289cf02620b8c01296a300d6062c1c38029167d00be05d80108057003c2408002803f391c74e86dd0db61bc4748865b01150046001873d0022097c009801f05d6002437986f10055007e00892b7000500460078009000a000c009873d0de61b6c39c86f10dbe060c0c48dcf1baa09341528b790c324c246ed400f800653ac0018005001e062400890bc801f003c008c0050d5a000a004c011000a000c004818b076a000c36d86df23650046002800300124a140c581030d36004c2cd81eb133e0b8c0088efd0bce007a008c013000a000c0049285020607ac4cf82e3031600bc0199289002100ce02b877c805f00bc001800924b6377a017c00500060024942810303d6267c2cd818b005e1a6c05d8efc805f004c17180570176) (q (ReplayFast.packedGroup 6 0x6c001801900021a5400780170e5a4404bfc401b8032000400780af00a21a5400380030bea006c24588ed0332000c28286828037003c05780190002004c00a8007074a0e8c15886ed0006002424395c4801f003c00287711d8202f40d8801b016e3f6c39589ec8037001400787711d8202f40d88599026e17642f280e7034213bc0e589ed1222124200bc5830b0e0202004c57d001100562c980088023002c03f8005009e001c00e8055002209140048015074a0e840cc833f17ba01e200ac007002209140048005001601fc00e80550006006400085f5009e0ac400a80790dfe0ebc03683ad0666584200ac007002209140048005003a01540018019000217d4027950b00620664042808a8023001c00e801b0006006400085f50d1e0014027848700d202dc20e84150b363f6cadb83a3074a542c05d86e727d201e442486ff0e6500160a480050e1e0b5a002c011003a1d8c00a818d0bb2008c0028067002e4f7c36181010d360b9c17582b104a2548c05d80030002198c46c40178ec61a9435f8705000e1d7200ac01d0152019ca4940118ec61ac43619541062e15948ca83ab003a1f1c08f809100061cbc34883c32216023a003c00b000e004417182e9014e0c94196831728de005400e811f0756000c00c80ab0e5e000400b801f0012599405c802107a24c4c0cc8025091600da010c0090dca1b344a583910dd60e6c1098651120a10345b280a50085007e00f86e512960e6c0fb89fa803f063c5e580d4802f001c00882e328de0f5c0564011800e00441eb83d50032524c387883f00b1004600e8251002a047c00383ab0006006404c80ab0002004405d8017033206a4004801f01020144467869d0e8d005e04c8003023e0e9c199919b295e013a008c019000e00440d488c7229207e41384011800e002c1d5801d002a09440018019013202ac0108001023e002400881990736005c03d8317003e00968858082803f141441d4011800e00441d3801f0172093a010c34704f1007e00c834504e1005e003801929260fe401e823d002e007c0c7890317a1007e35984630bd1005e003801929260fe401e823d00161b9418a8a94802b001ca5e86c1001d001e008839d13da001c16e831700061cbc1ce80110756002c00c8001015607240e285810b2604b40048015002e08940454017a21600e40588082802b001c00c8001065a000c05182b10756005400f80bb016a1bf400b401f8022001c16e839d038a00640e4839907560ac400180010b265994051832d002a007c0208009061a00841e8818f0d661c8c0c688b9014a196403580428043004400382dd073a071400c81c90732002c1d582b1000600042c9966501460cb400a801f008200244a583910372010c0f980a4803f1bd438980178176064c05a401587ae1c3c0434007800e00240128015073a00442c980210391001e0128019003a005401182c10022156c049800100060ac400f82eb014e005c003808a804b0e7400889ec804300641cc82c1073a0c34051801d149603742c981a7016602e49b88035007610fc0fb870d09ae136c20f40178bea1a3c24581c30852112200ac0030032000434782c1061a028c00e8011003e0bac0598015023e005c1e8818c802f002c0b783912196005c022401f85be09c402d803e802f008401c800d00ad00561eb80148023002c0f48017003e252c192832d0032524c008401f803a007c1e9800b03f60eac00c800100fe000c04c868f0185007e0f48017064a0cb439480eb07a6002c18b83ab003a006400080030132007c347811f221600e433884e90045007e00c80010016000c04c868f023e00c4885805300720974013857f04ee033c05d845d0135005e00b800b072e005c00f82e7073a523c0c381cb00fa2faa00fc01f079e00bc00b800b291e00640f480b3103e02f4113818b031a133c011843f076d007e0058391002f00bc0f4800b0216523c00b8859003e06342ec8a2d2ae1007e00c801e802f006400b801f861a06c4171807b03664caa00bc1e9005e0064a47818d0bb2042c9748023087e0dda00ad48f07aa0046387896280170044005832b012a1dc400a800f08020864524819127be04047b0810d26c25b4200ac77100162774032802b004a008c04a801f001e16ac00480a51e2a01dc02e804b0f72000a005d109001648dc195877109d213f432e953f005609d40e0893105cd002e91b832b0ee2442427e84e90d6a03ac13a820d256227bc22f853c800f011c025400380520024001800701da025a003c0030052002403080f101da02aa001c017058e005400180750092026402f804d001601cc1d786ff000e018c08f88cf22164a643a58a1900de204c07c81fd0b461aa48b580be800f00a4003400b805200242fc8029001255e41d5833f000601d402680150132047c1f8800a8053007401480a9005a0054024855b013a161402680d1033200cc1d5950a8067000c03a80150092027404c83f12532551c04481fb025a00cc0e2851f2fc100b600a804900c6000c03a8073075e1bfc4f44029802a012400e80630b0a00b404f80ab00e213bcae84001800200a2012c001004902ee00080d6816b00043c040af800217f2055c001282d029600080e081430004228409f8002102204ec0012535026e0008bf0813300042aa409780025e6a049c0012eb1) (ReplayFast.packedGroup 2 0x1541003a02a4002801d001e006400080030bea002c00a80130142001c1d186ed023e002424388ec8017003c00b801f0036006400080030142002c003950b002200842458083001a0232010c5f511d9007e0cc801b00320004007801f0102167c05080d0803f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41968 : (runProg 6 (evenMask 217) (s41968,get4 s41968 0) p41968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7465,(R u1 Z4 1)⟩,⟨Z777,Z4548,Z777,Z777⟩,⟨(R Z1658 u94 94),(R (R Z5323 u90 90) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2530,Z6258,Z2530,Z2530⟩⟩,⟨⟨Z166,Z3775,(R Z7716 u116 116),Z166⟩,⟨Z938,(R Z4762 u84 84),Z938,Z938⟩,⟨(R u104 Z1851 104),Z5482,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2735,Z6590,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4004,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1149 7),(R Z5060 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2078 104),Z5692,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z578,(R Z4306 u90 90),Z578,Z578⟩,⟨Z1391,(R Z5186 u84 84),Z1391,Z1391⟩,⟨Z2348,(R Z5915 u28 28),Z2348,Z2348⟩,⟨Z3326,(R (R Z7032 u108 108) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7529 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u78 Z800 78),Z4647,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1712,(R (R Z5359 u90 90) u117 117),Z1712,Z1712⟩,⟨(R Z2584 u58 58),Z6354,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z980,(R Z4788 u90 90),Z980,Z980⟩,⟨(R Z1923 u117 117),(R Z5504 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2838,(R Z6710 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),(R Z4130 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u56 56),(R (R Z5083 u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u42 Z2154 42),Z5732,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6868,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4361,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5211,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2405,(R Z6014 u108 108),Z2405,Z2405⟩,⟨Z3382,(R Z7126 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z4675,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R Z5398 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,Z6414,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R Z7812 u108 108),(R u7 Z304 7)⟩,⟨(R u93 Z1054 93),Z4837,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6756,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4183 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5127 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5821,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3211,Z6894,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z693 78),Z4463,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u93 Z1582 93),Z5260,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z6086 u108 108),Z2435,Z2435⟩,⟨Z3441,(R Z7198 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7644 u28 28),Z88⟩,⟨Z882,Z4707,Z882,Z882⟩,⟨(R u107 Z1805 107),Z5443,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2668,Z6498,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),Z3882,(R (R Z7851 u108 108) u116 116),(R u71 Z328 71)⟩,⟨Z1114,Z4881,Z1114,Z1114⟩,⟨(R u104 Z2057 104),Z5656,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,Z4252,Z547,Z547⟩,⟨(R Z1365 u28 28),(R Z5166 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨(R u126 Z3291 126),(R Z6992 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4505,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5297,Z1614,Z1614⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6162 u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3505,Z7282,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7490,(R u1 Z12 1)⟩,⟨Z783,Z4627,Z783,Z783⟩,⟨(R u1 Z1669 1),(R Z5344 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2547 121),Z6298,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z185,Z3782,(R Z7735 u28 28),Z185⟩,⟨Z958,(R Z4767 u84 84),Z958,Z958⟩,⟨Z1874,Z5487,Z1874,Z1874⟩,⟨Z2743,(R Z6614 u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z368 71),Z4026,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5067 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5697,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6844 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z586,Z4318,Z586,Z586⟩,⟨Z1427,(R Z5193 u90 90),Z1427,Z1427⟩,⟨(R u62 (R u42 Z2360 42) 62),Z5962,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7553 u108 108),(R u65 Z28 65)⟩,⟨Z811,Z4654,Z811,Z811⟩,⟨Z1724,(R Z5366 u90 90),Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u118 118),Z6370,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z263,Z3823,(R (R (R Z7764 u28 28) u108 108) u116 116),Z263⟩,⟨Z989,(R Z4794 u90 90),Z989,Z989⟩,⟨(R Z1945 u40 40),Z5591,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2843,Z6719,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z431 65),(R Z4140 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z5090 u84 84),Z1222,Z1222⟩,⟨(R (R u42 Z2161 42) u58 58),Z5737,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6880 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4365,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5218 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2417,Z6030,Z2417,Z2417⟩,⟨Z3388,Z7149,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z4680 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u106 106),(R (R Z5404 u90 90) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2652,Z6438,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R Z7821 u116 116),(R u7 Z315 7)⟩,⟨Z1077,Z4843,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5633,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6766,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z520,(R Z4189 u90 90),Z520,Z520⟩,⟨Z1296,(R Z5133 u84 84),Z1296,Z1296⟩,⟨(R u42 Z2254 42),Z5826,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3233 u64 64),(R Z6899 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4482,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1586,(R Z5264 u117 117),Z1586,Z1586⟩,⟨(R u107 Z2440 107),Z6102,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3447,Z7221,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R Z7656 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z4716 u117 117),Z909,Z909⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨Z2675,Z6522,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4885 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5661,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2961 121),Z6812,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4282 u90 90),Z553,Z553⟩,⟨Z1372,(R Z5171 u84 84),Z1372,Z1372⟩,⟨Z2319,Z5852,Z2319,Z2319⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4510,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5302,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6186,Z2490,Z2490⟩,⟨Z3515,(R Z7339 u108 108),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z7506,(R u1 Z16 1)⟩,⟨Z790,Z4632,Z790,Z790⟩,⟨(R u65 Z1694 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2566,Z6314,Z2566,Z2566⟩⟩,⟨⟨(R Z191 u84 84),Z3789,(R Z7742 u28 28),(R Z191 u84 84)⟩,⟨(R Z967 u84 84),Z4777,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5492,Z1897,Z1897⟩,⟨(R u62 Z2780 62),(R Z6638 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4042,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5072 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5703 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),(R Z6852 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4325,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5200 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z5978,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,(R Z7078 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7566 u116 116),(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R Z4660 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u42 Z1732 42),(R Z5372 u90 90),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2613,(R Z6387 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R Z272 u14 14),Z3833,(R Z7772 u108 108),(R Z272 u14 14)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z5597,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2856 120),(R Z6727 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4160 u84 84),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1229 u84 84),(R Z5100 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2230 107),Z5745,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6886,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z679 78),Z4442,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1563,Z5241,Z1563,Z1563⟩,⟨(R Z2427 u43 43),Z6046,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3422,Z7157,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7614 u108 108),(R u65 Z64 65)⟩,⟨Z864,Z4691,Z864,Z864⟩,⟨(R Z1789 u43 43),(R Z5410 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2658,Z6450,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R Z7829 u108 108),(R u71 Z319 71)⟩,⟨Z1089,Z4848,Z1089,Z1089⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5639 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2944 57),Z6793,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4235,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5140 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2258 42),(R Z5833 u117 117),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3246,(R Z6955 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z707 7),Z4487,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1591 93),Z5286,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2451,Z6118,Z2451,Z2451⟩,⟨Z3471,(R (R Z7255 u28 28) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R Z7676 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4751 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z5456,Z1827,Z1827⟩,⟨Z2682,(R Z6538 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z336 7),(R Z3980 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z4890 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2069 104),Z5682,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6817,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z561,(R Z4290 u90 90),Z561,Z561⟩,⟨Z1376,(R Z5176 u84 84),Z1376,Z1376⟩,⟨Z2325,(R Z5859 u117 117),Z2325,Z2325⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7013,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4531,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5309 u117 117),Z1640,Z1640⟩,⟨Z2507,Z6202,Z2507,Z2507⟩,⟨Z3522,(R Z7379 u108 108),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7518 u108 108),(R u65 Z20 65)⟩,⟨(R u78 Z796 78),Z4642,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1701 65),(R Z5355 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6338,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R Z7747 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,Z4783,Z973,Z973⟩,⟨Z1919,Z5498,Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z6666 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4047,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,(R (R Z5077 u84 84) u90 90),Z1184,Z1184⟩,⟨(R u42 Z2145 42),Z5726,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3071,Z6863,Z3071,Z3071⟩⟩,⟨⟨Z599,Z4351,Z599,Z599⟩,⟨(R u93 Z1484 93),(R (R Z5204 u90 90) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5994,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3359,Z7100,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7586 u116 116),(R u1 Z36 1)⟩,⟨(R u1 Z830 1),Z4668,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1750,(R (R Z5393 u90 90) u117 117),Z1750,Z1750⟩,⟨Z2623,Z6406,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z290 78),Z3850,(R Z7799 u108 108),(R u78 Z290 78)⟩,⟨(R Z1047 u29 29),Z4830,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u104 Z1963 104),Z5606,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2860 120),(R Z6744 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4170 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1245 57),(R Z5120 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2235 107),Z5752,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3200 126),Z6890,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4451,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1578,Z5252,Z1578,Z1578⟩,⟨Z2431,Z6066,Z2431,Z2431⟩,⟨Z3428,(R Z7170 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z7622,(R u65 Z68 65)⟩,⟨Z875,Z4701,Z875,Z875⟩,⟨Z1794,(R Z5417 u90 90),Z1794,Z1794⟩,⟨(R Z2662 u116 116),(R Z6479 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R (R Z7838 u108 108) u116 116),(R u71 Z324 71)⟩,⟨(R Z1102 u30 30),Z4857,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),Z5646,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6799,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4240 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1358,(R (R Z5144 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2262,(R Z5839 u117 117),Z2262,Z2262⟩,⟨(R Z3259 u125 125),(R Z6972 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1597,Z5292,Z1597,Z1597⟩,⟨(R (R Z2475 u40 40) u64 64),Z6134,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3498,Z7275,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3762,(R (R Z7693 u28 28) u108 108),Z162⟩,⟨Z919,(R Z4756 u84 84),Z919,Z919⟩,⟨Z1834,(R Z5460 u117 117),Z1834,Z1834⟩,⟨(R Z2692 u56 56),(R Z6558 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3988 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z4899 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5687,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3020 57),(R Z6829 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,(R (R Z4297 u90 90) u117 117),Z573,Z573⟩,⟨Z1384,(R Z5181 u84 84),Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z5868,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,(R Z7020 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z754,(R Z4539 u117 117),Z754,Z754⟩,⟨(R Z1653 u94 94),(R Z5319 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2516 57),Z6234,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3530,(R Z7419 u108 108),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z7470 u108 108),(R u1 Z5 1)⟩,⟨Z778,Z4551,Z778,Z778⟩,⟨Z1659,(R Z5325 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6270,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z178,Z3776,(R Z7719 u108 108),Z178⟩,⟨Z940,(R Z4763 u84 84),Z940,Z940⟩,⟨(R u104 Z1857 104),Z5483,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2738,(R Z6594 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z365 71),Z4006,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5061 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R Z3043 u43 43),(R Z6840 u28 28),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨Z580,(R Z4307 u90 90),Z580,Z580⟩,⟨Z1392,(R (R Z5188 u84 84) u117 117),Z1392,Z1392⟩,⟨(R u62 Z2351 62),Z5923,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7535 u108 108),(R u65 Z25 65)⟩,⟨Z801,Z4648,Z801,Z801⟩,⟨(R u42 Z1717 42),(R Z5361 u90 90),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R Z2585 u58 58),Z6358,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R Z7756 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R Z4791 u90 90),Z982,Z982⟩,⟨Z1924,(R Z5505 u117 117),Z1924,Z1924⟩,⟨Z2839,Z6713,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z424 65),(R Z4132 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1210,Z1210⟩,⟨(R (R u42 Z2157 42) u58 58),Z5733,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6870 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z629 78),Z4362,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5214,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2409,Z6018,Z2409,Z2409⟩,⟨Z3384,(R Z7130 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R (R Z7593 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z4677 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,(R (R Z5399 u90 90) u117 117),Z1761,Z1761⟩,⟨Z2636,Z6418,Z2636,Z2636⟩⟩,⟨⟨(R u7 Z305 7),Z3861,(R (R Z7813 u108 108) u116 116),(R u7 Z305 7)⟩,⟨(R u93 Z1060 93),Z4838,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1992 7),Z5630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6758,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4184 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5130 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5822,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3228,Z6895,Z3228,Z3228⟩⟩,⟨⟨(R u78 Z696 78),Z4464,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u93 Z1583 93),Z5261,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2437,Z6090,Z2437,Z2437⟩,⟨Z3443,Z7208,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z885,(R Z4713 u117 117),Z885,Z885⟩,⟨(R u107 Z1808 107),Z5446,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2669,Z6502,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z329 71),Z3883,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4882,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u104 Z2058 104),Z5657,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,(R Z4254 u90 90),Z548,Z548⟩,⟨(R Z1366 u28 28),(R Z5167 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2313,Z5846,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6994 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4506,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5298,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2482 104),Z6174,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3506,(R (R Z7288 u108 108) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),Z4628,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1672 1),(R Z5345 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6302,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3783,(R (R Z7737 u28 28) u108 108),(R Z188 u84 84)⟩,⟨Z961,(R Z4768 u90 90),Z961,Z961⟩,⟨Z1879,Z5488,Z1879,Z1879⟩,⟨Z2744,Z6618,Z2744,Z2744⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4030,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1167 71),(R Z5068 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5698 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6845 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z589,Z4321,Z589,Z589⟩,⟨Z1430,(R Z5195 u90 90),Z1430,Z1430⟩,⟨(R u62 Z2362 62),Z5966,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,Z7052,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7561 u108 108),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4655,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1726 42),(R Z5367 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6374,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3824,(R (R Z7765 u28 28) u108 108),(R Z268 u14 14)⟩,⟨(R Z991 u28 28),(R (R Z4795 u90 90) u117 117),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z1948 u40 40),Z5592,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2848 u56 56),Z6720,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z436,(R Z4142 u84 84),Z436,Z436⟩,⟨(R u120 Z1223 120),(R Z5094 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z5739 u117 117),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6883 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u93 Z637 93),Z4422,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6034,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,(R Z7150 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7601 u108 108),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5406 u90 90),Z1765,Z1765⟩,⟨Z2655,(R Z6442 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7822,(R u7 Z316 7)⟩,⟨Z1079,Z4844,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5634 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6772,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z522,(R Z4191 u90 90),Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5134 u84 84) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2255 42),Z5827,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3234 u64 64),Z6900,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4484,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1588,Z5266,Z1588,Z1588⟩,⟨Z2441,Z6106,Z2441,Z2441⟩,⟨Z3449,Z7231,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R Z7663 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4719 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1821,(R Z5450 u117 117),Z1821,Z1821⟩,⟨Z2676,(R Z6526 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z333 71),Z3895,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4887,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5662,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2962 121),(R Z6814 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,(R Z4284 u90 90),Z555,Z555⟩,⟨Z1373,(R Z5172 u84 84),Z1373,Z1373⟩,⟨Z2320,Z5855,Z2320,Z2320⟩,⟨(R u126 Z3302 126),Z7001,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4511,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,(R Z5303 u117 117),Z1637,Z1637⟩,⟨(R u104 Z2495 104),Z6190,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3517,(R Z7354 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R Z7508 u108 108),(R u1 Z17 1)⟩,⟨Z791,(R Z4635 u117 117),Z791,Z791⟩,⟨(R u65 Z1695 65),(R Z5350 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2567,Z6318,Z2567,Z2567⟩⟩,⟨⟨(R Z192 u84 84),Z3794,(R (R Z7744 u28 28) u108 108),(R Z192 u84 84)⟩,⟨(R Z968 u84 84),Z4778,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z5493,Z1899,Z1899⟩,⟨(R u62 Z2781 62),(R Z6646 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4043,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5704 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6856,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4327,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5201 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5982,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3353,(R Z7091 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4665,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,(R Z5390 u90 90),Z1735,Z1735⟩,⟨Z2616,(R Z6394 u116 116),Z2616,Z2616⟩⟩,⟨⟨(R u78 Z287 78),Z3835,(R Z7783 u108 108),(R u78 Z287 78)⟩,⟨Z1030,Z4806,Z1030,Z1030⟩,⟨(R u104 Z1952 104),Z5600,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2857 120),Z6735,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4162 u84 84),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1235,(R Z5101 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2232 107),Z5746,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3181 62),Z6887,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z680 78),Z4443,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1571,Z5245,Z1571,Z1571⟩,⟨(R u107 Z2428 107),Z6054,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,(R Z7159 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z7616 u116 116),(R u65 Z65 65)⟩,⟨Z866,(R Z4694 u117 117),Z866,Z866⟩,⟨(R Z1790 u43 43),(R Z5411 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2659,(R Z6454 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R Z7830 u116 116),(R u71 Z320 71)⟩,⟨(R Z1097 u30 30),Z4852,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5641,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2945 57),Z6794,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4236,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1341,(R Z5141 u84 84),Z1341,Z1341⟩,⟨Z2259,(R Z5834 u117 117),Z2259,Z2259⟩,⟨Z3256,(R Z6961 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z710 7),Z4488,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1592 93),(R Z5288 u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨Z3472,Z7265,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3757,(R (R Z7683 u108 108) u116 116),Z141⟩,⟨(R Z915 u90 90),(R (R Z4752 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1828,Z5457,Z1828,Z1828⟩,⟨Z2686,(R Z6542 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z337 7),Z3984,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z4892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5683 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6818,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z564,(R Z4292 u90 90),Z564,Z564⟩,⟨Z1378,(R Z5177 u84 84),Z1378,Z1378⟩,⟨Z2332,Z5862,Z2332,Z2332⟩,⟨(R u126 Z3306 126),Z7015,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4532,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1642,Z5312,Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z6206,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7384 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,(R Z7520 u116 116),(R u65 Z21 65)⟩,⟨(R u78 Z797 78),Z4643,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1703 65),(R Z5356 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,(R Z6342 u116 116),Z2579,Z2579⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R Z4784 u90 90),Z974,Z974⟩,⟨(R Z1920 u117 117),(R Z5499 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z6690 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),(R Z4123 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1193,(R (R Z5080 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u42 Z2147 42),(R Z5728 u117 117),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6865 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4352,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1485 93),(R Z5206 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨Z3372,(R Z7105 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨Z833,Z4669,Z833,Z833⟩,⟨Z1754,(R Z5395 u90 90),Z1754,Z1754⟩,⟨Z2630,Z6407,Z2630,Z2630⟩⟩,⟨⟨(R u78 Z291 78),Z3854,(R Z7801 u116 116),(R u78 Z291 78)⟩,⟨(R Z1048 u29 29),Z4831,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u104 Z1965 104),Z5607,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2877 u117 117),(R Z6746 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4172 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u57 Z1250 57),(R Z5121 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5817,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3202 126),(R Z6891 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4452,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1579 u29 29),(R Z5254 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2432 107),Z6070,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,(R Z7172 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R (R Z7628 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z877,Z4702,Z877,Z877⟩,⟨(R u107 Z1796 107),Z5436,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2663 u116 116),(R Z6486 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R Z7839 u108 108),(R u71 Z325 71)⟩,⟨Z1103,Z4858,Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5648 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),(R Z6804 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4246,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1362 u28 28),(R Z5146 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨(R Z3260 u125 125),(R Z6978 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1598,Z5293,Z1598,Z1598⟩,⟨(R Z2477 u64 64),Z6138,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R Z7276 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3763,(R Z7694 u28 28),Z163⟩,⟨Z922,(R Z4757 u84 84),Z922,Z922⟩,⟨Z1838,Z5462,Z1838,Z1838⟩,⟨Z2722,(R (R Z6562 u28 28) u116 116),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z361 71),Z3990,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z4900 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2074 104),Z5688,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z574,(R (R Z4298 u90 90) u117 117),Z574,Z574⟩,⟨Z1388,(R Z5182 u84 84),Z1388,Z1388⟩,⟨(R Z2345 u125 125),(R Z5871 u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3321,Z7021,Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4540 u117 117),Z758,Z758⟩,⟨(R Z1654 u94 94),(R Z5320 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2518 57),Z6242,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z7430 u108 108),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7472 u116 116),(R u1 Z6 1)⟩,⟨(R Z779 u14 14),Z4622,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5326 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6291,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z180,Z3778,(R (R Z7728 u108 108) u116 116),Z180⟩,⟨Z942,(R (R Z4764 u84 84) u117 117),Z942,Z942⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5484 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2740,Z6599,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z366 71),Z4018,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5062 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5694 u117 117),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z3045 121),(R Z6841 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z583,(R Z4308 u90 90),Z583,Z583⟩,⟨Z1393,(R (R Z5189 u84 84) u117 117),Z1393,Z1393⟩,⟨(R u62 (R u42 Z2354 42) 62),Z5954,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3331,Z7044,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7544 u116 116),(R u65 Z26 65)⟩,⟨Z803,Z4650,Z803,Z803⟩,⟨(R u42 Z1720 42),(R Z5362 u90 90),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2586 u58 58),(R Z6362 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3820,(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z983,(R Z4792 u90 90),Z983,Z983⟩,⟨Z1930,Z5508,Z1930,Z1930⟩,⟨Z2840,Z6714,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z427 65),(R Z4138 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R (R Z5086 u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z5734 u117 117),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R Z3119 u116 116),(R Z6878 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4363,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5215,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2411,(R Z6022 u116 116),Z2411,Z2411⟩,⟨Z3385,(R (R Z7133 u28 28) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z4678 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z5401 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2638,Z6422,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z306 7),Z3862,(R Z7814 u108 108),(R u7 Z306 7)⟩,⟨(R Z1072 u117 117),Z4841,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z5631,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R Z6760 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4187 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5131 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2241 107),Z5823,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3231,(R Z6897 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4466,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1584,Z5262,Z1584,Z1584⟩,⟨(R u107 Z2438 107),(R Z6094 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R Z7649 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z888,(R Z4714 u117 117),Z888,Z888⟩,⟨Z1814,Z5447,Z1814,Z1814⟩,⟨Z2670,(R Z6518 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),Z4883,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5658,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,(R Z4263 u90 90),Z550,Z550⟩,⟨Z1369,(R (R Z5168 u84 84) u117 117),Z1369,Z1369⟩,⟨Z2316,(R Z5848 u117 117),Z2316,Z2316⟩,⟨(R u126 Z3293 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4507,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2488 104),Z6178,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3509,(R Z7322 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R Z7499 u116 116),(R u1 Z14 1)⟩,⟨(R u78 Z787 78),Z4630,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1689 65),(R Z5346 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6306,Z2560,Z2560⟩⟩,⟨⟨Z189,Z3784,(R (R Z7739 u28 28) u116 116),Z189⟩,⟨(R Z964 u84 84),Z4772,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z5489,Z1893,Z1893⟩,⟨Z2745,(R Z6622 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4034 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5700,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3055 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z593,Z4322,Z593,Z593⟩,⟨Z1439,(R Z5196 u90 90),Z1439,Z1439⟩,⟨(R u62 (R u42 Z2365 42) 62),Z5970,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3341,(R Z7072 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7562 u108 108) u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4658 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 Z1729 42),(R (R Z5369 u90 90) u117 117),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2611 u118 118),Z6378,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3825,(R (R Z7766 u28 28) u116 116),(R Z269 u14 14)⟩,⟨(R Z992 u28 28),(R Z4797 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1949,(R Z5594 u117 117),Z1949,Z1949⟩,⟨(R Z2849 u56 56),(R Z6721 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z440,(R Z4144 u84 84),Z440,Z440⟩,⟨(R u120 Z1224 120),(R Z5095 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2226 107),Z5741,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6884,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u93 Z641 93),Z4426,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1558,Z5221,Z1558,Z1558⟩,⟨(R Z2424 u43 43),Z6038,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3413,(R Z7154 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7605,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4687,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),(R Z5407 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2656,Z6446,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R Z7827 u108 108),(R u7 Z317 7)⟩,⟨Z1082,(R Z4845 u117 117),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5636,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2942 57),(R Z6783 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4226,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5136 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2256 42),Z5830,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3235 u64 64),Z6910,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4485,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1589,Z5267,Z1589,Z1589⟩,⟨(R u107 Z2444 107),Z6110,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R Z7669 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),Z4731,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨Z2680,Z6531,Z2680,Z2680⟩⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,⟨Z1129,Z4888,Z1129,Z1129⟩,⟨(R u104 Z2067 104),Z5680,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2963 121),Z6815,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,(R Z4286 u90 90),Z557,Z557⟩,⟨Z1374,(R Z5173 u84 84),Z1374,Z1374⟩,⟨Z2321,Z5856,Z2321,Z2321⟩,⟨(R u126 Z3303 126),Z7009,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4524,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z5305,Z1638,Z1638⟩,⟨(R u104 Z2500 104),(R Z6194 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3519,(R Z7359 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7512 u28 28),(R u1 Z18 1)⟩,⟨Z794,(R Z4636 u117 117),Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z5351 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2572,Z6326,Z2572,Z2572⟩⟩,⟨⟨Z194,Z3799,(R Z7745 u28 28),Z194⟩,⟨Z969,(R Z4780 u117 117),Z969,Z969⟩,⟨Z1902,(R Z5495 u117 117),Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z6650,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4044,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u42 Z2140 42),Z5707,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z3059 121),(R Z6859 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4342,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1445 u84 84),(R Z5202 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2388 126),Z5986,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,Z7096,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),Z4666,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,(R Z5391 u90 90),Z1741,Z1741⟩,⟨Z2619,Z6398,Z2619,Z2619⟩⟩,⟨⟨(R u78 Z288 78),Z3837,(R (R Z7792 u108 108) u116 116),(R u78 Z288 78)⟩,⟨(R Z1044 u29 29),Z4811,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1954 104),Z5602,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2858 120),Z6737,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4167 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5115 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2233 107),(R Z5748 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),Z6888,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z682 78),Z4447,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1572,Z5247,Z1572,Z1572⟩,⟨Z2429,Z6058,Z2429,Z2429⟩,⟨Z3425,(R Z7161 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R Z7619 u108 108),(R u65 Z66 65)⟩,⟨Z868,(R Z4695 u117 117),Z868,Z868⟩,⟨(R Z1791 u43 43),(R (R Z5413 u90 90) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2660 u116 116),Z6462,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R Z7832 u116 116),(R u71 Z321 71)⟩,⟨(R Z1098 u30 30),Z4853,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5643 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,(R Z4237 u117 117),Z531,Z531⟩,⟨Z1352,(R Z5142 u84 84),Z1352,Z1352⟩,⟨Z2260,Z5837,Z2260,Z2260⟩,⟨Z3257,Z6964,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1594 93),Z5290,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2461,Z6126,Z2461,Z2461⟩,⟨Z3481,Z7269,Z3481,Z3481⟩⟩⟩,⟨⟨⟨Z153,Z3759,(R Z7688 u28 28),Z153⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4753 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1832,Z5458,Z1832,Z1832⟩,⟨(R Z2689 u56 56),(R Z6546 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3985 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z4893,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2071 104),Z5685,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3018,(R Z6819 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z569 u28 28),(R Z4295 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1379,(R Z5178 u84 84),Z1379,Z1379⟩,⟨Z2336,(R Z5864 u117 117),Z2336,Z2336⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4535,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5315 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z6218 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R (R Z7393 u108 108) u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R Z7522 u28 28),(R u65 Z22 65)⟩,⟨(R u78 Z798 78),Z4644,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1704 65),(R Z5357 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u58 58),Z6346,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z4786 u90 90),Z976,Z976⟩,⟨(R Z1921 u117 117),Z5501,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,(R (R Z6694 u108 108) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),(R Z4124 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R (R Z5081 u84 84) u90 90),Z1203,Z1203⟩,⟨(R u42 Z2149 42),Z5730,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6866,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4354 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),(R Z5207 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2403,Z6002,Z2403,Z2403⟩,⟨Z3373,(R Z7114 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4670,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5396 u90 90),Z1757,Z1757⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z293 78),Z3858,Z7802,(R u78 Z293 78)⟩,⟨(R Z1049 u29 29),Z4832,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1975 u118 118),Z5625,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6751,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z493,(R (R Z4176 u84 84) u117 117),Z493,Z493⟩,⟨(R u57 Z1251 57),(R (R Z5123 u84 84) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5818,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3205 126),Z6892,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4455 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1580 93),Z5256,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2433 107),Z6074,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3433,(R Z7192 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R Z7632 u116 116),(R u65 Z70 65)⟩,⟨Z879,Z4703,Z879,Z879⟩,⟨Z1797,Z5437,Z1797,Z1797⟩,⟨(R Z2664 u116 116),Z6491,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3880,(R Z7842 u116 116),(R u71 Z326 71)⟩,⟨Z1105,Z4876,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6805,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z540,Z4247,Z540,Z540⟩,⟨(R Z1363 u28 28),(R Z5147 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,Z5842,Z2297,Z2297⟩,⟨(R Z3261 u125 125),Z6985,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4495,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1604,(R Z5294 u117 117),Z1604,Z1604⟩,⟨(R (R Z2478 u40 40) u64 64),Z6142,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3501,Z7277,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z164,Z3764,(R (R Z7695 u28 28) u116 116),Z164⟩,⟨Z926,(R Z4760 u84 84),Z926,Z926⟩,⟨(R u104 Z1845 104),Z5463,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2725,Z6570,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z362 71),Z4000,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z4903,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5689 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3029 57),(R Z6835 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z575,(R (R Z4299 u90 90) u117 117),Z575,Z575⟩,⟨Z1389,(R (R Z5183 u84 84) u117 117),Z1389,Z1389⟩,⟨(R Z2346 u125 125),Z5895,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3322,(R Z7023 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z768,Z4546,Z768,Z768⟩,⟨(R Z1655 u94 94),(R Z5321 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2524 57),Z6246,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,(R Z7447 u28 28),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R Z7475 u108 108),(R u1 Z7 1)⟩,⟨(R Z780 u14 14),Z4624,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5340 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z182,Z3780,(R Z7729 u108 108),Z182⟩,⟨Z943,(R Z4766 u84 84),Z943,Z943⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨Z2741,Z6602,Z2741,Z2741⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4022,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5066 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5696,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z3046 121),(R Z6842 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z584,(R Z4311 u90 90),Z584,Z584⟩,⟨Z1426,(R Z5192 u84 84),Z1426,Z1426⟩,⟨(R u62 Z2356 62),Z5958,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,(R Z7049 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7548 u108 108),(R u65 Z27 65)⟩,⟨Z809,Z4652,Z809,Z809⟩,⟨(R u42 Z1723 42),(R Z5365 u90 90),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2596,Z6366,Z2596,Z2596⟩⟩,⟨⟨Z247,Z3821,(R (R Z7763 u28 28) u108 108),Z247⟩,⟨Z986,(R Z4793 u90 90),Z986,Z986⟩,⟨Z1931,Z5590,Z1931,Z1931⟩,⟨Z2842,Z6717,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R Z4139 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),(R (R Z5087 u84 84) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5736,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3120 u108 108),(R (R Z6879 u108 108) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z632 78),Z4364,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5216,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2415,Z6026,Z2415,Z2415⟩,⟨Z3386,Z7145,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R (R Z7595 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z4679 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u106 106),(R Z5402 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,(R Z6434 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R Z7819 u108 108),(R u7 Z314 7)⟩,⟨Z1076,Z4842,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5632,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6762 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4188 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5132 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u42 Z2253 42),(R Z5824 u117 117),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3232 u64 64),Z6898,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4467,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1585,Z5263,Z1585,Z1585⟩,⟨(R u107 Z2439 107),Z6098,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z4715 u117 117),Z897,Z897⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨Z2674,(R Z6519 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4884,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u104 Z2061 104),(R Z5659 u117 117),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,(R Z4266 u90 90),Z551,Z551⟩,⟨Z1370,(R Z5170 u84 84),Z1370,Z1370⟩,⟨Z2318,(R Z5849 u117 117),Z2318,Z2318⟩,⟨(R u126 Z3294 126),(R Z6998 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4508,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5301,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2489 104),Z6182,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3512,Z7326,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,Z7500,(R u1 Z15 1)⟩,⟨(R u78 Z788 78),Z4631,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1692 65),(R Z5347 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2561,(R Z6310 u28 28),Z2561,Z2561⟩⟩,⟨⟨(R Z190 u84 84),Z3786,(R Z7741 u28 28),(R Z190 u84 84)⟩,⟨(R Z966 u84 84),Z4776,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z5490 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z6626,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z387,(R Z4036 u117 117),Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z5071 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5701,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4323,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5197 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z5974,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7074,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7563 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R Z4659 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u42 Z1730 42),(R Z5371 u90 90),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6386 u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z270,Z3830,(R (R Z7768 u28 28) u116 116),Z270⟩,⟨(R Z995 u28 28),(R Z4798 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1950 u40 40),Z5596,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2850 u56 56),Z6724,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4148 u84 84),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u120 Z1228 120),(R Z5096 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2228 107),Z5742,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6885,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4439,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,Z5240,Z1560,Z1560⟩,⟨(R Z2426 u43 43),Z6042,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3417,(R Z7156 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z7612,(R u65 Z63 65)⟩,⟨Z859,Z4688,Z859,Z859⟩,⟨Z1788,(R (R Z5408 u90 90) u117 117),Z1788,Z1788⟩,⟨Z2657,Z6447,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R (R Z7828 u108 108) u116 116),(R u71 Z318 71)⟩,⟨Z1088,Z4847,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5638,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2943 57),(R Z6789 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z525,Z4232,Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5137 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2257 42),Z5831,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3245,Z6953,Z3245,Z3245⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨(R u93 Z1590 93),Z5285,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2446 107),Z6114,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3470,(R (R Z7253 u28 28) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R Z7674 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z913 u84 84),Z4732,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,Z5453,Z1826,Z1826⟩,⟨Z2681,(R Z6534 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z335 7),(R Z3978 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z4889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5681,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6816 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z559,(R Z4288 u90 90),Z559,Z559⟩,⟨Z1375,(R (R Z5174 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2322,(R Z5858 u117 117),Z2322,Z2322⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7012 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4526,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R Z5308 u117 117),Z1639,Z1639⟩,⟨(R Z2503 u108 108),Z6198,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3521,(R (R Z7360 u28 28) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7516,(R u65 Z19 65)⟩,⟨(R u78 Z795 78),Z4641,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1700 65),(R Z5352 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,(R Z6334 u108 108),Z2573,Z2573⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3800,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z4782,Z971,Z971⟩,⟨Z1908,Z5497,Z1908,Z1908⟩,⟨(R u62 Z2790 62),(R Z6658 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4046,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z5076 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u42 Z2141 42),Z5725,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6861 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4347,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5203 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5990 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3357,(R Z7097 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7584 u108 108),Z35⟩,⟨(R u1 Z827 1),Z4667,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R Z5392 u90 90),Z1744,Z1744⟩,⟨Z2620,Z6399,Z2620,Z2620⟩⟩,⟨⟨Z289,Z3841,Z7797,Z289⟩,⟨Z1046,Z4826,Z1046,Z1046⟩,⟨(R u104 Z1961 104),(R Z5604 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2859 120),(R Z6738 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4168 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1244 57),(R Z5119 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2234 107),(R Z5749 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6889,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4450,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1574 u29 29),Z5251,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2430,(R Z6062 u28 28),Z2430,Z2430⟩,⟨Z3427,(R (R Z7168 u108 108) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R Z7621 u116 116),(R u65 Z67 65)⟩,⟨Z869,(R Z4696 u117 117),Z869,Z869⟩,⟨(R u107 Z1793 107),(R (R Z5414 u90 90) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2661 u116 116),(R Z6478 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R Z7837 u108 108),(R u71 Z322 71)⟩,⟨(R Z1101 u30 30),(R Z4855 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z6796 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4239 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1353,(R Z5143 u84 84),Z1353,Z1353⟩,⟨Z2261,Z5838,Z2261,Z2261⟩,⟨(R Z3258 u125 125),Z6965,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),Z4491,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1595 93),Z5291,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2467,(R Z6130 u28 28),Z2467,Z2467⟩,⟨Z3489,(R Z7274 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3760,(R Z7691 u28 28),Z161⟩,⟨Z917,(R Z4755 u84 84),Z917,Z917⟩,⟨Z1833,Z5459,Z1833,Z1833⟩,⟨(R Z2691 u56 56),(R (R Z6554 u28 28) u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3986 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z4896,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5686,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z3019 57),Z6822,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4296 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1381,(R (R Z5179 u84 84) u117 117),Z1381,Z1381⟩,⟨(R Z2342 u125 125),(R Z5865 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3318,(R Z7018 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R Z4537 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,(R Z5316 u90 90),Z1651,Z1651⟩,⟨(R u57 Z2515 57),(R Z6226 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z7413 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R (R Z7527 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u78 Z799 78),Z4646,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1706,(R Z5358 u90 90),Z1706,Z1706⟩,⟨(R Z2582 u58 58),Z6350,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R Z7753 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z977,(R Z4787 u90 90),Z977,Z977⟩,⟨(R Z1922 u117 117),Z5502,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,(R Z6702 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4128 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),(R (R Z5082 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u42 Z2151 42),Z5731,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6867 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4356 u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨Z3375,(R Z7124 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4671,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u106 106),(R Z5397 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2634,(R Z6411 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z296,Z3859,(R Z7804 u108 108),Z296⟩,⟨(R u93 Z1051 93),Z4833,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,Z5626,Z1977,Z1977⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6754 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z514,(R Z4182 u84 84),Z514,Z514⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5125 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5819 u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6893,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4462,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1581 93),Z5257,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2434 107),Z6078,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3437,Z7194,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7639 u108 108),(R u65 Z71 65)⟩,⟨Z881,Z4704,Z881,Z881⟩,⟨(R u107 Z1799 107),(R Z5439 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2665,(R Z6494 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R (R Z7849 u108 108) u116 116),(R u71 Z327 71)⟩,⟨Z1108,Z4877,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5655,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z546,Z4248,Z546,Z546⟩,⟨(R Z1364 u28 28),(R Z5165 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,(R Z5843 u117 117),Z2304,Z2304⟩,⟨(R Z3263 u125 125),(R Z6988 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4498 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6154 u108 108),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3503,(R Z7279 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z165,Z3765,(R Z7714 u108 108),Z165⟩,⟨Z928,(R Z4761 u84 84),Z928,Z928⟩,⟨Z1848,Z5481,Z1848,Z1848⟩,⟨Z2731,(R Z6586 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z363 71),Z4002,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5058 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5691,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3031 57),(R Z6837 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z577,(R (R Z4300 u90 90) u117 117),Z577,Z577⟩,⟨Z1390,(R Z5185 u84 84),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z5903,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,(R Z7025 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z775,Z4547,Z775,Z775⟩,⟨(R Z1656 u94 94),(R Z5322 u90 90),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2525 57),(R Z6254 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3545,(R (R Z7449 u28 28) u108 108),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41968 ok41968)
