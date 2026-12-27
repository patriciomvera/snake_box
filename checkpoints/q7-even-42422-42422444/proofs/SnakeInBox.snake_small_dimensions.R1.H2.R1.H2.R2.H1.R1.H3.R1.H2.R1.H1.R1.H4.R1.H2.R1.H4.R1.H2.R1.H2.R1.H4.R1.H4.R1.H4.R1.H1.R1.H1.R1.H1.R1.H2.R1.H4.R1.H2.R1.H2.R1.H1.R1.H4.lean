import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s19408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94564711301164) (lf 57349) (lf 57349)) (node (lf 100066766635142) (lf 828752500516749320) (lf 100066766635142) (lf 100066766635142)) (lf 102762974726246480931749908) (lf 3260715)) (node (node (lf 106507) (lf 1008922871206674484) (lf 106507) (lf 106507)) (lf 11879686289) (lf 15101321435) (lf 3391859)) (node (node (lf 7748434236364146507923) (lf 1008911876493148224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575609) (lf 2105553) (lf 954863185621057590)) (node (node (lf 990895282450497676) (lf 1103496267982045206) (lf 990895282450497676) (lf 990895282450497676)) (lf 59928820162629) (lf 140203773386943) (lf 10201530392))) (node (node (node (lf 1204359) (lf 11543707692) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7231790286609372577804) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3375425)) (node (node (lf 13758472325) (lf 12214648886) (lf 13758472325) (lf 13758472325)) (lf 11437512784544503578662) (lf 1585320401457348696) (lf 3539325)) (node (node (lf 10256632915856673923078) (lf 981901273710936148) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 14161633475) (lf 2007267) (lf 14630871130)) (node (node (lf 14966579351) (lf 1103478676869480486) (lf 14966579351) (lf 14966579351)) (lf 5436465223) (lf 3260675) (lf 954857684640038952))) (node (node (node (lf 2483134469) (lf 954857687056285740) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 972878684514615316) (lf 846773498580074636) (lf 846773498580074636)) (lf 104576584825608357357961290) (lf 3244363)) (node (node (lf 1433735) (lf 12885721152) (lf 1433735) (lf 1433735)) (lf 9076653868811560468630) (lf 107598678076771388835266596) (lf 83571944243224)) (node (node (lf 10268893321) (lf 1103472077786349576) (lf 10268893321) (lf 10268893321)) (lf 12027736546106338197510) (lf 8523817079) (lf 981901276059746388)) (node (node (lf 11208532131) (lf 1103492971191943216) (lf 11208532131) (lf 11208532131)) (lf 12396644407632502292496) (lf 3162383) (lf 13690830888))) (node (node (node (lf 188423) (lf 15033172020) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 855785095410728998) (lf 11745452199) (lf 11745452199)) (lf 6241820749) (lf 3318163)) (node (node (lf 11879456905) (lf 14630568026) (lf 11879456905) (lf 11879456905)) (lf 140200686117039) (lf 1957999) (lf 425995)) (node (node (lf 10671579283) (lf 1103500665357533196) (lf 10671579283) (lf 10671579283)) (lf 50032947060803) (lf 1711434936395595868) (lf 83569594925080)) (node (node (lf 94569074278532) (lf 134703328313412) (lf 94569074278532) (lf 94569074278532)) (lf 1712273) (lf 3162395) (lf 116556286296104)))) (node (node (node (node (lf 155659) (lf 100067101294636) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 828759097586614280) (lf 22542605918217) (lf 22542605918217)) (lf 9003002018649834406036) (lf 3178801)) (node (node (lf 1155211) (lf 1144030862041055284) (lf 1155211) (lf 1155211)) (lf 3691421747) (lf 140202833862863) (lf 3424633)) (node (node (lf 10182981059645284720644) (lf 8265096220299510841420) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12953559217) (lf 140753461969072) (lf 100064618807350)) (node (node (lf 6375596059) (lf 1103473179177041956) (lf 6375596059) (lf 6375596059)) (lf 100344827939107644646129676) (lf 1153061708313116862) (lf 918817893578801176))) (node (node (node (lf 1335435) (lf 864785693166534700) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 7969660049559096819724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 66526963769369) (lf 3547567)) (node (node (lf 253969) (lf 8265060179407863906358) (lf 253969) (lf 253969)) (lf 105015777091751) (lf 15101321433) (lf 3441023)) (node (node (lf 12282175639) (lf 116556286427220) (lf 12282175639) (lf 12282175639)) (lf 55531042086981) (lf 2023635) (lf 1138788)) (node (node (lf 1843359) (lf 1103489671985922086) (lf 1843359) (lf 1843359)) (lf 6375989323) (lf 3514795) (lf 1144008871808172072))) (node (node (node (lf 9463472261) (lf 1008900882584829996) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 972878684648833046) (lf 4228259887) (lf 4228259887)) (lf 122610245066955) (lf 3211601)) (node (node (lf 1695919) (lf 119860458373196) (lf 1695919) (lf 1695919)) (lf 105565532897432) (lf 16040878283) (lf 100059182333963)) (node (node (lf 119309428007063) (lf 1103486371437723656) (lf 119309428007063) (lf 119309428007063)) (lf 1712325) (lf 8523800631) (lf 1144030862645379156)) (node (node (lf 11476983971) (lf 134702926594110) (lf 11476983971) (lf 11476983971)) (lf 14027448525) (lf 3293455) (lf 983080))) (node (node (node (lf 1237127) (lf 17046683700) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 936849888703545382) (lf 16040452263) (lf 16040452263)) (lf 1810651) (lf 3514795)) (node (node (lf 1204243) (lf 15033221216) (lf 1204243) (lf 1204243)) (lf 864796144030826654) (lf 2089199) (lf 119855827861556)) (node (node (lf 1269909) (lf 1103473178103300116) (lf 1269909) (lf 1269909)) (lf 13893214411) (lf 2007261) (lf 7822194189957278826520)) (node (node (lf 11544076420) (lf 1103512763743715396) (lf 11544076420) (lf 11544076420)) (lf 14698586323) (lf 3293467) (lf 123152013983784)))) (node (node (node (node (lf 548883) (lf 819749697026965548) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 5534689831825006821388) (lf 1400875) (lf 1400875)) (lf 14967005335) (lf 3424565)) (node (node (lf 1155085) (lf 123152148201524) (lf 1155085) (lf 1155085)) (lf 12282388627) (lf 14967070879) (lf 3539321)) (node (node (lf 14295441557) (lf 8265123241897275113548) (lf 14295441557) (lf 14295441557)) (lf 9445602264933595545776) (lf 974899) (lf 13691314252)) (node (node (lf 1302683) (lf 101166076616740) (lf 1302683) (lf 1302683)) (lf 121509793849485) (lf 2105569) (lf 1008889886260592664))) (node (node (node (lf 1597603) (lf 8265060173910305767468) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 909828289194442764) (lf 103915460059301) (lf 103915460059301)) (lf 1777877) (lf 3162439)) (node (node (lf 1187979) (lf 9371900852629469298742) (lf 1187979) (lf 1187979)) (lf 105015642841239) (lf 6913040483) (lf 819738704125280280)) (node (node (lf 13745439023113) (lf 123152148234336) (lf 13745439023113) (lf 13745439023113)) (lf 13758931139) (lf 1728691) (lf 983051)) (node (node (lf 1581201) (lf 1103500667102363686) (lf 1581201) (lf 1581201)) (lf 7449862223) (lf 3211529) (lf 116553870114856))) (node (node (node (lf 11074117765) (lf 1144008871808647212) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 828759099465662500) (lf 7449468971) (lf 7449468971)) (lf 999920078253801626) (lf 3391829)) (node (node (lf 3288473613) (lf 139651667968076) (lf 3288473613) (lf 3288473613)) (lf 12953559213) (lf 15973761226) (lf 11543085067)) (node (node (lf 12416393353) (lf 1103496267042521096) (lf 12416393353) (lf 12416393353)) (lf 1613961) (lf 1693419988264583256) (lf 9060532324)) (node (node (lf 15235113123) (lf 134704134553680) (lf 15235113123) (lf 15235113123)) (lf 15101206735) (lf 3227925) (lf 1008911876090232872))) (node (node (node (lf 22541666164741) (lf 954875276826345524) (lf 22541666164741) (lf 22541666164741)) (node (lf 91880723694654925561987088) (lf 972878686393663536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832804045) (lf 3506533)) (node (node (lf 10134659219) (lf 17046683748) (lf 10134659219) (lf 10134659219)) (lf 9371810785588483047582) (lf 17114718383) (lf 9060679732)) (node (node (lf 10403094669) (lf 134700107087892) (lf 10403094669) (lf 10403094669)) (lf 14698537163) (lf 2089087) (lf 10200973336)) (node (node (lf 56628540153895) (lf 1103496271471706186) (lf 56628540153895) (lf 56628540153895)) (lf 1728659) (lf 3260711) (lf 139646433263656)))) (node (node (node (node (lf 1138821) (lf 116559775957036) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 6272559594774731063308) (lf 11745468587) (lf 11745468587)) (lf 1108007568621060246) (lf 3522871)) (node (node (lf 11611021453) (lf 139646433263668) (lf 11611021453) (lf 11611021453)) (lf 11363716796102272647188) (lf 9371954918371161129118) (lf 3391869)) (node (node (lf 30238247673875) (lf 112158239916108) (lf 30238247673875) (lf 30238247673875)) (lf 5033746499) (lf 811059) (lf 14227767307)) (node (node (lf 10671579287) (lf 1103492970386636836) (lf 10671579287) (lf 10671579287)) (lf 990904631520952460) (lf 3187075) (lf 819749693805658152))) (node (node (node (lf 1409359877) (lf 8043735273822407524396) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 828752501322055700) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101272277) (lf 3293511)) (node (node (lf 1695889) (lf 1144014369366769718) (lf 1695889) (lf 1695889)) (lf 9076653869361651925158) (lf 59930162274341) (lf 954846692946640920)) (node (node (lf 1261056275853262856) (lf 139646433280100) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 14295801989) (lf 958549) (lf 954868683179196480)) (node (node (lf 1335331) (lf 134702523875376) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 3326217) (lf 139646432870440))) (node (node (node (lf 13221798021) (lf 12885426228) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 972878685588357156) (lf 11879702699) (lf 11879702699)) (lf 6241869909) (lf 3277145)) (node (node (lf 5436219409) (lf 14228062292) (lf 5436219409) (lf 5436219409)) (lf 69823350956087) (lf 130857051963562) (lf 94567328940076)) (node (node (lf 7969822186296669536392) (lf 1103472078054785036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1777801) (lf 1040507) (lf 774702701744554008)) (node (node (lf 55528357437477) (lf 1103489673596534846) (lf 55528357437477) (lf 55528357437477)) (lf 15101206733) (lf 3227927) (lf 1144026463994478632))) (node (node (node (lf 9740061023700435124228) (lf 112157031759924) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702701) (lf 1071975470918910040) (lf 11879702701) (lf 11879702701)) (lf 53332690034767) (lf 3285391)) (node (node (lf 12013723795) (lf 954868680830386240) (lf 12013723795) (lf 12013723795)) (lf 21475369022) (lf 1958097) (lf 12214919222)) (node (node (lf 1548429) (lf 1103478675795738646) (lf 1548429) (lf 1548429)) (lf 44535388921925) (lf 14093884496544902398014) (lf 83570937200664)) (node (node (lf 88859811120685952352403462) (lf 1103512765488545886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48933972369429) (lf 3457321) (lf 918828887084269612))))) (node (node (node (node (node (lf 155653) (lf 94564845518892) (lf 155653) (lf 155653)) (node (lf 100067236438150) (lf 7969732104954111623176) (lf 100067236438150) (lf 100067236438150)) (lf 117112149942421) (lf 3309867)) (node (node (lf 221195) (lf 116554944118836) (lf 221195) (lf 221195)) (lf 12953460881) (lf 140202833862875) (lf 3252619)) (node (node (lf 1220629) (lf 9371954901322555981888) (lf 1220629) (lf 1220629)) (lf 12953575601) (lf 2105521) (lf 981884783385329718)) (node (node (lf 1302559) (lf 1103500666028621846) (lf 1302559) (lf 1302559)) (lf 44535388872717) (lf 1153061708850118878) (lf 139648178307096))) (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 666609715362562060) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769429) (lf 3408193)) (node (node (lf 13758734477) (lf 12214796342) (lf 13758734477) (lf 13758734477)) (lf 11437512784544503578646) (lf 1585320401323098192) (lf 3359103)) (node (node (lf 10256632915856606773254) (lf 9371927890719907987540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1613893) (lf 2007251) (lf 15033491552)) (node (node (lf 14966841503) (lf 101166210785318) (lf 14966841503) (lf 14966841503)) (lf 6376005711) (lf 3318163) (lf 1008900880973791272))) (node (node (node (lf 4630618117) (lf 9371900847131911159852) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 7674755343157132083220) (lf 1433647) (lf 1433647)) (lf 104576584825608357357895706) (lf 3342667)) (node (node (lf 1695879) (lf 12885737536) (lf 1695879) (lf 1695879)) (lf 106115288719513) (lf 13134604257418382180388) (lf 83571944390680)) (node (node (lf 12416393367) (lf 1103473177297993736) (lf 12416393367) (lf 12416393367)) (lf 1468229558381068294) (lf 8121147495) (lf 116557293060180)) (node (node (lf 11476967587) (lf 1103496269726875696) (lf 11476967587) (lf 11476967587)) (lf 1513254010252525584) (lf 3211535) (lf 14227767336))) (node (node (node (lf 319495) (lf 819252) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 882806693175001126) (lf 12819226795) (lf 12819226795)) (lf 15101305051) (lf 3408225)) (node (node (lf 1450129) (lf 14630715482) (lf 1450129) (lf 1450129)) (lf 140200686117023) (lf 1648378493358686254) (lf 1138740)) (node (node (lf 14698143899) (lf 1103464382010146836) (lf 14698143899) (lf 14698143899)) (lf 12175202411205714526218) (lf 2105589) (lf 774702702281457688)) (node (node (lf 11544076450) (lf 1103496271069052996) (lf 11544076450) (lf 11544076450)) (lf 1728595) (lf 3195163) (lf 1144030862041055272)))) (node (node (node (node (lf 286731) (lf 7084369473998944649260) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 7969786148149640167432) (lf 26940786663433) (lf 26940786663433)) (lf 9003002017000365523092) (lf 3244337)) (node (node (lf 1269899) (lf 1008926169741606964) (lf 1269899) (lf 1269899)) (lf 3557187619) (lf 140202833862815) (lf 3449251)) (node (node (lf 10268876947) (lf 954875277900152908) (lf 10268876947) (lf 10268876947)) (lf 12953526449) (lf 1007735) (lf 1144014369970962486)) (node (node (lf 4228112407) (lf 1103475378200330276) (lf 4228112407) (lf 4228112407)) (lf 114912724082885) (lf 2105599) (lf 918817894920978456))) (node (node (node (lf 1597579) (lf 864785693300752428) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 8191020978444014092300) (lf 97318390292645) (lf 97318390292645)) (lf 1549291054346960920) (lf 3178821)) (node (node (lf 253963) (lf 9371864823832450269238) (lf 253963) (lf 253963)) (lf 105015777091735) (lf 15101321425) (lf 3539327)) (node (node (lf 12282159251) (lf 1144030862041186388) (lf 12282159251) (lf 12282159251)) (lf 55531042021381) (lf 2023603) (lf 1106022)) (node (node (lf 1253521) (lf 134701315047462) (lf 1253521) (lf 1253521)) (lf 7449731147) (lf 3547567) (lf 100059182432296))) (node (node (node (lf 10000343173) (lf 9371954890327439704108) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 828753601236353050) (lf 7449485359) (lf 7449485359)) (lf 122610245001371) (lf 3244369)) (node (node (lf 7600842271574581133446) (lf 123158993305676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12416630936) (lf 16040878251) (lf 1105960)) (node (node (lf 10268876937) (lf 1103489669972656136) (lf 10268876937) (lf 10268876937)) (lf 14027366537) (lf 2089207) (lf 119855827943514)) (node (node (lf 12013854883) (lf 134703329247300) (lf 12013854883) (lf 12013854883)) (lf 14027448525) (lf 3326223) (lf 17046683688))) (node (node (node (lf 1368199) (lf 954868679756480564) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 972878685722574886) (lf 16040583343) (lf 16040583343)) (lf 15101305045) (lf 3391845)) (node (node (lf 1543675923) (lf 15033368672) (lf 1543675923) (lf 1543675923)) (lf 1144019871287656622) (lf 1958095) (lf 9060515892)) (node (node (lf 1269901) (lf 1103478675661520916) (lf 1269901) (lf 1269901)) (lf 120410282221763) (lf 2007229) (lf 8264916047727113371672)) (node (node (lf 1368103) (lf 134704133701702) (lf 1368103) (lf 1368103)) (lf 14295916739) (lf 3195173) (lf 123153356161064)))) (node (node (node (node (lf 548899) (lf 9371765739143089799212) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 5682263784414951669772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 16577716375) (lf 3473717)) (node (node (lf 9887652990688889487364) (lf 123153356161076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 29140480991253) (lf 140202699612367) (lf 3187075)) (node (node (lf 14295408773) (lf 981896875664425036) (lf 14295408773) (lf 14295408773)) (lf 1597507) (lf 1007715) (lf 13690830859)) (node (node (lf 1302679) (lf 1103486373316771876) (lf 1302679) (lf 1302679)) (lf 990906280989769924) (lf 2105537) (lf 1143997876692353048))) (node (node (node (lf 7158066364012550996100) (lf 918828888695078956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 936825693676290060) (lf 95119232770189) (lf 95119232770189)) (lf 14564368537) (lf 3211591)) (node (node (lf 1187975) (lf 1008906378800791606) (lf 1187975) (lf 1187975)) (lf 105015642742935) (lf 1859779) (lf 10201653272)) (node (node (lf 48929945346069) (lf 1144037459110953056) (lf 48929945346069) (lf 48929945346069)) (lf 14295802051) (lf 1108019663920054450) (lf 1138808)) (node (node (lf 1843345) (lf 1103503965637296166) (lf 1843345) (lf 1843345)) (lf 14027448523) (lf 3227913) (lf 123151745187880))) (node (node (node (lf 13221601413) (lf 1144008871808794668) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 7674638258362913259556) (lf 4228243495) (lf 4228243495)) (lf 990912328639266970) (lf 3424597)) (node (node (lf 5435957261) (lf 119860995244116) (lf 5435957261) (lf 5435957261)) (lf 1581245) (lf 15973761194) (lf 11543863340)) (node (node (lf 14563877001) (lf 1103500665089097736) (lf 14563877001) (lf 14563877001)) (lf 1777873) (lf 206716307161204) (lf 9060679780)) (node (node (lf 8338730055520019054755) (lf 134704671424600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15101206733) (lf 3326229) (lf 105559827677224))) (node (node (node (lf 22541666230281) (lf 981896874993221684) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215841098488869093392) (lf 882809992917844030) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1810645) (lf 3539301)) (node (node (lf 12013707411) (lf 983142) (lf 12013707411) (lf 12013707411)) (lf 1144019320927797406) (lf 17114718415) (lf 9329115188)) (node (node (lf 1220749) (lf 1103500665894404116) (lf 1220749) (lf 1220749)) (lf 14698504387) (lf 69826438225983) (lf 954846689523826712)) (node (node (lf 56628540203047) (lf 1103512764146368586) (lf 56628540203047) (lf 56628540203047)) (lf 14698569923) (lf 3309863) (lf 819749693805723692)))) (node (node (node (node (lf 1204357) (lf 119858310889516) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 6493920523659648335884) (lf 11611234467) (lf 11611234467)) (lf 135254427451542) (lf 3277119)) (node (node (lf 13758505101) (lf 139646433427508) (lf 13758505101) (lf 13758505101)) (lf 1387172460461588500) (lf 1843297) (lf 3416479)) (node (node (lf 30238650343447) (lf 1144026463994675276) (lf 30238650343447) (lf 30238650343447)) (lf 13624713411) (lf 679987) (lf 14228217940)) (node (node (lf 12819095707) (lf 1103496268921569316) (lf 12819095707) (lf 12819095707)) (lf 990906280989720716) (lf 3195139) (lf 11543085096))) (node (node (node (lf 2483101701) (lf 8265096202707324796972) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 828753600833699860) (lf 792728653582860428) (lf 792728653582860428)) (lf 14564368537) (lf 3342663)) (node (node (lf 1302667) (lf 1144014369366786102) (lf 1302667) (lf 1302667)) (lf 9076653869361651925142) (lf 13134604257418382426180) (lf 981868290710913048)) (node (node (lf 10268893333) (lf 1103458883646619656) (lf 10268893333) (lf 10268893333)) (lf 117111747289221) (lf 958517) (lf 112159514984524)) (node (node (lf 2617548835) (lf 1103486374122078256) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 3195149) (lf 12214255656))) (node (node (node (lf 7231862348606289805445) (lf 13690830900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 828755801064947750) (lf 11879702695) (lf 11879702695)) (lf 6241869901) (lf 3391835)) (node (node (lf 9731940489) (lf 139652204838996) (lf 9731940489) (lf 9731940489)) (lf 11732417495893667069982) (lf 7315693645) (lf 1144008872681259052)) (node (node (lf 1269787) (lf 134702523580428) (lf 1269787) (lf 1269787)) (lf 118761216049288) (lf 1007707) (lf 83566373699608)) (node (node (lf 55528894308389) (lf 134702925660222) (lf 55528894308389) (lf 55528894308389)) (lf 14027432081) (lf 3277079) (lf 981901273039798312))) (node (node (node (lf 9740061028098951421958) (lf 112158239719476) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 12953460911) (lf 69825498701915) (lf 3309935)) (node (node (lf 14161207443) (lf 954868680964603968) (lf 14161207443) (lf 14161207443)) (lf 21475369008) (lf 1958065) (lf 12214255627)) (node (node (lf 1810573) (lf 134702523662358) (lf 1810573) (lf 1810573)) (lf 59928820162635) (lf 141304358756543) (lf 112160387203096)) (node (node (lf 100617059360931) (lf 5460866824533992112136) (lf 100617059360931) (lf 100617059360931)) (lf 48933972254741) (lf 3162411) (lf 954857684640104492))))) (node (node (node (node (node (lf 286725) (lf 94566053478444) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 828753600028393480) (lf 819750800901554310) (lf 819750800901554310)) (lf 119311307415701) (lf 3326251)) (node (node (lf 352267) (lf 116555078336564) (lf 352267) (lf 352267)) (lf 864788446912544912) (lf 15101321423) (lf 3375481)) (node (node (lf 46732801155093) (lf 1144019866924908608) (lf 46732801155093) (lf 46732801155093)) (lf 17248559295) (lf 1712305) (lf 100064618643510)) (node (node (lf 2080595991) (lf 1103512760656707606) (lf 2080595991) (lf 2080595991)) (lf 51132727140365) (lf 1153061708850118846) (lf 7822338305145354944536))) (node (node (node (lf 1597575) (lf 7822284272944942678060) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 7453151215494289850380) (lf 26941055131661) (lf 26941055131661)) (lf 53332287332377) (lf 3440961)) (node (node (lf 7527046280383705464964) (lf 864791190724673590) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 101717107957927) (lf 123710025212121) (lf 3383707)) (node (node (lf 100615582834835) (lf 1008922871475208276) (lf 100615582834835) (lf 100615582834835)) (lf 55530505150531) (lf 2007219) (lf 15033524320)) (node (node (lf 1302681) (lf 134702523793446) (lf 1302681) (lf 1302681)) (lf 7449747535) (lf 3326211) (lf 94564711235624))) (node (node (node (lf 4630683653) (lf 8265123224305089069100) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 828753600967917590) (lf 3288719403) (lf 3288719403)) (lf 104576584816600607743361050) (lf 3391821)) (node (node (lf 1433759) (lf 12885884992) (lf 1433759) (lf 1433759)) (lf 105565532897432) (lf 61029808136231) (lf 1143997877296545816)) (node (node (lf 14563877015) (lf 1103478674856214536) (lf 14563877015) (lf 14563877015)) (lf 1468229558850871302) (lf 8121147447) (lf 116557561512020)) (node (node (lf 12013838499) (lf 1103500667773452336) (lf 12013838499) (lf 12013838499)) (lf 1513262256791076880) (lf 3244303) (lf 15033172008))) (node (node (node (lf 581639) (lf 835636) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 101166210400294) (lf 16040452267) (lf 16040452267)) (lf 14832853205) (lf 3440993)) (node (node (lf 1712273) (lf 139652607492186) (lf 1712273) (lf 1712273)) (lf 140200551833775) (lf 1648386740299874350) (lf 112159246352436)) (node (node (lf 14698111123) (lf 1103466581033435156) (lf 14698111123) (lf 14698111123)) (lf 12175256455500754599946) (lf 2105565) (lf 94568200896536)) (node (node (lf 94569074278532) (lf 1103500669115629636) (lf 94569074278532) (lf 94569074278532)) (lf 6107603027) (lf 3244315) (lf 1008926169741606952)))) (node (node (node (node (lf 548875) (lf 7527091331768779194412) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 855785093397463048) (lf 26940786647049) (lf 26940786647049)) (lf 9003002018649834291348) (lf 3309873)) (node (node (lf 1400971) (lf 119853479051316) (lf 1400971) (lf 1400971)) (lf 3557187603) (lf 14967070927) (lf 3473785)) (node (node (lf 14295408787) (lf 954875279242330188) (lf 14295408787) (lf 14295408787)) (lf 141300197695665) (lf 974947) (lf 12886007872)) (node (node (lf 6375596055) (lf 1103478676735262756) (lf 6375596055) (lf 6375596055)) (lf 121509793849541) (lf 17249067233) (lf 954846690597830680))) (node (node (node (lf 1335443) (lf 864785694508711980) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 8781316788803793485836) (lf 103915728511147) (lf 103915728511147)) (lf 1549304248486494232) (lf 3195205)) (node (node (lf 385055) (lf 954863183272247350) (lf 385055) (lf 385055)) (lf 101717107859607) (lf 17248821465) (lf 9060024331)) (node (node (lf 6715326495144419672198) (lf 1144030862041202772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11953868503918561476612) (lf 1859795) (lf 835595)) (node (node (lf 1581209) (lf 1103492970520854566) (lf 1581209) (lf 1581209)) (lf 6375989319) (lf 3383707) (lf 105557411659816))) (node (node (node (lf 11074084997) (lf 94566053871660) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 828753601907441700) (lf 3154468903) (lf 3154468903)) (lf 999920078253867210) (lf 3293521)) (node (node (lf 1187857) (lf 13691027532) (lf 1187857) (lf 1187857)) (lf 105565532897432) (lf 16040681643) (lf 327691)) (node (node (lf 12416393365) (lf 134699301781512) (lf 12416393365) (lf 12416393365)) (lf 1777861) (lf 17114783927) (lf 119855828107354)) (node (node (lf 15235080355) (lf 16443179078) (lf 15235080355) (lf 15235080355)) (lf 15101206735) (lf 3178773) (lf 918839882200645672))) (node (node (node (lf 1122313) (lf 105559827677236) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 999900283486847014) (lf 1450033) (lf 1450033)) (lf 15101305037) (lf 3424613)) (node (node (lf 1812111379) (lf 835684) (lf 1812111379) (lf 1812111379)) (lf 1144019871287656606) (lf 1958063) (lf 9328951348)) (node (node (lf 1548443) (lf 134702523645972) (lf 1548443) (lf 1548443)) (lf 13758980291) (lf 1810621) (lf 774702705502683160)) (node (node (lf 30239321546787) (lf 134704670638150) (lf 30239321546787) (lf 30239321546787)) (lf 14295916691) (lf 3162407) (lf 1144037459110920232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564659515436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342097980676988938) (lf 6051198665889813790732) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 135254830153938) (lf 3522869)) (node (node (lf 9887797105876965343236) (lf 1144037459110920244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1387172460461703204) (lf 17114587343) (lf 3219847)) (node (node (lf 954846693886673028) (lf 1008918473428697164) (lf 954846693886673028) (lf 954846693886673028)) (lf 4765294659) (lf 1007667) (lf 13691347020)) (node (node (lf 1564831) (lf 1103489671851704356) (lf 1564831) (lf 1564831)) (lf 936861435992506508) (lf 17248821441) (lf 1143997876692369432))) (node (node (node (lf 1089541) (lf 918828890037256236) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 828744804740546580) (lf 103915728511141) (lf 103915728511141)) (lf 1843417) (lf 3227975)) (node (node (lf 1302673) (lf 1008906378935009334) (lf 1302673) (lf 1302673)) (lf 135802505322647) (lf 1859747) (lf 864774700399067160)) (node (node (lf 48929945346057) (lf 1144037459110969440) (lf 48929945346057) (lf 48929945346057)) (lf 14295867589) (lf 991349) (lf 17046757502)) (node (node (lf 1843393) (lf 134702523826218) (lf 1843393) (lf 1843393)) (lf 14966989007) (lf 3260681) (lf 6711312424))) (node (node (node (lf 11074183301) (lf 100062269456436) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 7969786163542802956324) (lf 7449468967) (lf 7449468967)) (lf 1810525) (lf 3490133)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 1548461) (lf 15973564586) (lf 918828891312324652)) (node (node (lf 14564139161) (lf 1103503963624030216) (lf 14564139161) (lf 14564139161)) (lf 14564335753) (lf 1693419988264583256) (lf 139647037456486)) (node (node (lf 1351717) (lf 134705074077790) (lf 1351717) (lf 1351717)) (lf 1712333) (lf 3162391) (lf 954875276826345512))) (node (node (node (lf 79790579942186610048679940) (lf 1008918473160097844) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681310224) (lf 972881985465417790) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1810637) (lf 3457383)) (node (node (lf 14161191059) (lf 17046683750) (lf 14161191059) (lf 14161191059)) (lf 1581121) (lf 17114718383) (lf 139647037456436)) (node (node (lf 1548437) (lf 1103472078725873686) (lf 1548437) (lf 1548437)) (lf 8043708269824413548682) (lf 14093884496544902529118) (lf 1008889885857579032)) (node (node (lf 88858040197222780681601030) (lf 1103500669920936016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14698569875) (lf 3326247) (lf 11543150636)))) (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 828743704692031500) (lf 11745452195) (lf 11745452195)) (lf 135254830153878) (lf 3309887)) (node (node (lf 112711552868493) (lf 112162400469046) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 53332690018385) (lf 3441021)) (node (node (lf 84022336846697872777953286) (lf 1144026463994691660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14161584323) (lf 111830139851395718072385586) (lf 14630838362)) (node (node (lf 14966579355) (lf 1103500666968145956) (lf 14966579355) (lf 14966579355)) (lf 1695823) (lf 3227907) (lf 864785690750451752))) (node (node (node (lf 4630585349) (lf 954857685714108460) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123788) (lf 101165002440724) (lf 846773498580123788) (lf 846773498580123788)) (lf 1794139) (lf 3162443)) (node (node (lf 1695883) (lf 112163071557696) (lf 1695883) (lf 1695883)) (lf 9076626847213796245654) (lf 13134604257418382426148) (lf 1008889888475185176)) (node (node (lf 84122774184073) (lf 1103463281693196296) (lf 84122774184073) (lf 84122774184073)) (lf 954875284410613892) (lf 2007253) (lf 112159246565452)) (node (node (lf 2885984291) (lf 1103489672657010736) (lf 2885984291) (lf 2885984291)) (lf 16040845519) (lf 3244301) (lf 100062269456424))) (node (node (node (lf 1105927) (lf 14227767348) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 828759099599880230) (lf 12819243183) (lf 12819243183)) (lf 6510321749) (lf 3440987)) (node (node (lf 1187981) (lf 123159932829786) (lf 1187981) (lf 1187981)) (lf 11732696719070564040734) (lf 7315693613) (lf 100064618266676)) (node (node (lf 1270031589404983306) (lf 1103492968776024076) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1663051) (lf 1007725) (lf 10200875032)) (node (node (lf 55528894341157) (lf 1103496270666399806) (lf 55528894341157) (lf 55528894341157)) (lf 1843409) (lf 3293463) (lf 1008922871206674472))) (node (node (node (lf 10268778629) (lf 1144026463994478644) (lf 10268778629) (lf 10268778629)) (lf 106114751766673) (lf 69825498701855) (lf 3342703)) (node (node (lf 12013756563) (lf 9371900858127027437632) (lf 12013756563) (lf 12013756563)) (lf 12953575613) (lf 17248936145) (lf 12214951990)) (node (node (lf 12684796045) (lf 1103489670912180246) (lf 12684796045) (lf 12684796045)) (lf 44535388921869) (lf 140204310388959) (lf 116558433779736)) (node (node (lf 819750800901554310) (lf 828743704423596040) (lf 819750800901554310) (lf 819750800901554310)) (lf 102762974726248130400632900) (lf 3195179) (lf 981879282806980652))))) (node (node (node (node (node (lf 548869) (lf 1144008871808237612) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 7969741112153366380552) (lf 26940786663461) (lf 26940786663461)) (lf 9003002018649834406084) (lf 3391789)) (node (node (lf 614411) (lf 116556286296116) (lf 614411) (lf 614411)) (lf 1466419) (lf 17114603743) (lf 3408249)) (node (node (lf 10182981044251920580612) (lf 8043735291414593568844) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106115557171377) (lf 17248690353) (lf 100064618659894)) (node (node (lf 4228112411) (lf 134702523695130) (lf 4228112411) (lf 4228112411)) (lf 59928820162573) (lf 1153061708849987774) (lf 8265060162915189489688))) (node (node (node (lf 1204363) (lf 8265006130714777223212) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 7674512144379207122956) (lf 26941055082509) (lf 26941055082509)) (lf 66526426865689) (lf 3522881)) (node (node (lf 139275) (lf 9371810780636921724982) (lf 139275) (lf 139275)) (lf 101717107957911) (lf 123710025179345) (lf 3408255)) (node (node (lf 10268893331) (lf 116555078467668) (lf 10268893331) (lf 10268893331)) (lf 55531042021443) (lf 2023651) (lf 819211)) (node (node (lf 1581215) (lf 1103486373450989606) (lf 1581215) (lf 1581215)) (lf 5302214727) (lf 3350935) (lf 94566053412904))) (node (node (node (lf 4630814725) (lf 1008900881242652716) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 855785094336987158) (lf 3288719399) (lf 3288719399)) (lf 122610379350219) (lf 3178833)) (node (node (lf 1695903) (lf 116561923440716) (lf 1695903) (lf 1695903)) (lf 12886417590) (lf 13208400242012121219110) (lf 3489988619)) (node (node (lf 101715094462601) (lf 134702523547656) (lf 101715094462601) (lf 101715094462601)) (lf 12027736546106338197510) (lf 8523800679) (lf 116557293224020)) (node (node (lf 15235063971) (lf 1103503966308384816) (lf 15235063971) (lf 15235063971)) (lf 1513262256791060496) (lf 3260687) (lf 819240))) (node (node (node (lf 1122439) (lf 983092) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 909828290939273254) (lf 12819226791) (lf 12819226791)) (lf 14832853197) (lf 3490145)) (node (node (lf 14027202705) (lf 15033204832) (lf 14027202705) (lf 14027202705)) (lf 140200551833759) (lf 13503584176538181550126) (lf 116557292929076)) (node (node (lf 981871590588432522) (lf 1103472078591655956) (lf 981871590588432522) (lf 981871590588432522)) (lf 120410416455883) (lf 2105533) (lf 7527046284777389129752)) (node (node (lf 11074289796) (lf 1103503967650562116) (lf 11074289796) (lf 11074289796)) (lf 1745107) (lf 3277083) (lf 119853479051304)))) (node (node (node (node (lf 286739) (lf 819749696892747820) (lf 286739) (lf 286739)) (node (lf 1333091880732508196) (lf 972878683709308936) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14967054487) (lf 3391797)) (node (node (lf 1663115) (lf 123152013983796) (lf 1663115) (lf 1663115)) (lf 12282388643) (lf 17114587355) (lf 3506553)) (node (node (lf 10268876933) (lf 9371900864724097204300) (lf 10268876933) (lf 10268876933)) (lf 17248559281) (lf 974931) (lf 13690830855)) (node (node (lf 6375858207) (lf 134702523777060) (lf 6375858207) (lf 6375858207)) (lf 112713566560397) (lf 17249067201) (lf 1008889886126374936))) (node (node (node (lf 1597587) (lf 7822338316140471222316) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 828753600296828940) (lf 97318390292621) (lf 97318390292621)) (lf 15101272277) (lf 3342661)) (node (node (lf 81605370723245044590002182) (lf 954863183406465078) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 135802102669479) (lf 9445746397716005191888) (lf 83571943833624)) (node (node (lf 1253401) (lf 1008926170010091610) (lf 1253401) (lf 1253401)) (lf 11953940565910645915652) (lf 1859763) (lf 1106040)) (node (node (lf 1843353) (lf 1103496269055787046) (lf 1843353) (lf 1843353)) (lf 7449731143) (lf 3178761) (lf 112155286732840))) (node (node (node (lf 13221568645) (lf 1144008871808630828) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 7969741127546529169444) (lf 4228243499) (lf 4228243499)) (lf 999920078253867162) (lf 3342673)) (node (node (lf 1140957193) (lf 13691191372) (lf 1140957193) (lf 1140957193)) (lf 12886417560) (lf 15235375275) (lf 116553870016523)) (node (node (lf 101715094446217) (lf 1103492968507588616) (lf 101715094446217) (lf 101715094446217)) (lf 14564237449) (lf 2023607) (lf 1144037459715145824)) (node (node (lf 12013887651) (lf 134703731900490) (lf 12013887651) (lf 12013887651)) (lf 1712335) (lf 3195157) (lf 954868679756480552))) (node (node (node (lf 22541129293829) (lf 105559961894964) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737416605737) (lf 1071957877524906022) (lf 35737416605737) (lf 35737416605737)) (lf 1843421) (lf 3457381)) (node (node (lf 1812127763) (lf 983140) (lf 1812127763) (lf 1812127763)) (lf 1144019871287591070) (lf 17114718415) (lf 9060532276)) (node (node (lf 1810587) (lf 1103486372243030036) (lf 1810587) (lf 1810587)) (lf 14698520779) (lf 140753864720572) (lf 774702706844860440)) (node (node (lf 30239724216359) (lf 134705073340486) (lf 30239724216359) (lf 30239724216359)) (lf 1794259) (lf 3227943) (lf 8053882920)))) (node (node (node (node (lf 1106053) (lf 112161729380396) (lf 1106053) (lf 1106053)) (node (lf 1342097980609806346) (lf 6124985642184786214924) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 122060287918230) (lf 3359031)) (node (node (lf 81000834017446539126980612) (lf 8053882932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1387172460461703188) (lf 17114587295) (lf 3375485)) (node (node (lf 1237015) (lf 9371954907919625748556) (lf 1237015) (lf 1237015)) (lf 5033730115) (lf 811091) (lf 14228185172)) (node (node (lf 1826975) (lf 134701180829732) (lf 1826975) (lf 1826975)) (lf 990906280989769868) (lf 3162371) (lf 94561490010152))) (node (node (node (lf 872488965) (lf 9371864818334892130348) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 828747003763834900) (lf 97318390243469) (lf 97318390243469)) (lf 1777817) (lf 3260743)) (node (node (lf 1433745) (lf 9371954895824997842998) (lf 1433745) (lf 1433745)) (lf 7010591510958326464662) (lf 59930162520133) (lf 918817895927611416)) (node (node (lf 48929945329673) (lf 8053899364) (lf 48929945329673) (lf 48929945329673)) (lf 13758931077) (lf 958565) (lf 17046790270)) (node (node (lf 1008911880251703440) (lf 1103500667370799146) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 16040730831) (lf 3293449) (lf 8053489704))) (node (node (node (lf 13221666949) (lf 1144014369366392884) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 855785095276511268) (lf 7449600047) (lf 7449600047)) (lf 6510321755) (lf 3539285)) (node (node (lf 5435957257) (lf 14227898452) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 15168258218) (lf 954857688062918700)) (node (node (lf 119309428007049) (lf 1103463281961631756) (lf 119309428007049) (lf 119309428007049)) (lf 1712265) (lf 206716307144792) (lf 139647037456504)) (node (node (lf 29140078370853) (lf 134706147819630) (lf 29140078370853) (lf 29140078370853)) (lf 14027432081) (lf 3211543) (lf 112156897542184))) (node (node (node (lf 9739988966106397196292) (lf 112156897542196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106114751783085) (lf 972891881070067792) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 3162479)) (node (node (lf 10403111059) (lf 17046683768) (lf 10403111059) (lf 10403111059)) (lf 175926223028272) (lf 2105583) (lf 139647305891892)) (node (node (lf 1810581) (lf 1103473178237517846) (lf 1810581) (lf 1810581)) (lf 1679437) (lf 14093884496544902529086) (lf 83569595023384)) (node (node (lf 88859811084653856798556166) (lf 1103503968455868496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1744981) (lf 3408169) (lf 864785690750517292)))) (node (node (node (node (lf 1597573) (lf 11543543852) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 7010429357724455305228) (lf 783720904639398026) (lf 783720904639398026)) (lf 135254830104726) (lf 3350935)) (node (node (lf 11610988677) (lf 12214632502) (lf 11610988677) (lf 11610988677)) (lf 34638307581975) (lf 12986944728738600517712) (lf 3473789)) (node (node (lf 10256524826167014998022) (lf 8265123246295321624660) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 15235326147) (lf 2023669) (lf 14630469643)) (node (node (lf 12819095703) (lf 1103503965503078436) (lf 12819095703) (lf 12819095703)) (lf 5436465227) (lf 3252619) (lf 918828887084204072))) (node (node (node (lf 1409392645) (lf 954857685848326188) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 909828289731313684) (lf 846771849111306380) (lf 846771849111306380)) (lf 52232909840411) (lf 3195211)) (node (node (lf 1302663) (lf 116561118134336) (lf 1302663) (lf 1302663)) (lf 9076653869361651826838) (lf 13134604253569890156580) (lf 83571944226840)) (node (node (lf 101715094462613) (lf 1103464381204840456) (lf 101715094462613) (lf 101715094462613)) (lf 1468216364241534982) (lf 2023543) (lf 112159246712908)) (node (node (lf 2886000675) (lf 134701986136112) (lf 2886000675) (lf 2886000675)) (lf 1712209) (lf 3326221) (lf 12885426216))) (node (node (node (lf 73735) (lf 14630469684) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 7969786164642314584102) (lf 16040468655) (lf 16040468655)) (lf 6510321741) (lf 3277151)) (node (node (lf 1187977) (lf 14630551642) (lf 1187977) (lf 1187977)) (lf 140200686117047) (lf 7315497005) (lf 1105972)) (node (node (lf 10404368998033136959498) (lf 1103496267310956556) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 50033081294923) (lf 893021) (lf 918817891967893528)) (node (node (lf 88255274378863047984037892) (lf 1103500668712976446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15101206673) (lf 3490073) (lf 116554944118824))) (node (node (node (lf 684626317392527492) (lf 981901273039798324) (lf 684626317392527492) (lf 684626317392527492)) (lf 12953460909) (lf 12913288357382577569822) (lf 3482023)) (node (node (lf 14161240211) (lf 1008911876358930496) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 17248936113) (lf 918834388602028086)) (node (node (lf 14832279693) (lf 134700241305622) (lf 14832279693) (lf 14832279693)) (lf 42336231399437) (lf 140204310388927) (lf 10201366552)) (node (node (lf 95668720124038) (lf 828744803935240200) (lf 95668720124038) (lf 95668720124038)) (lf 102762974726248130400632852) (lf 3244331) (lf 1008900880973856812))))))
set_option maxRecDepth 524288 in
private def p19408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130e29b84c2897714dc25d44bd8a6e12f203fc06900fd19e60a18b4e8cdb1a2c33646778d361a62322c69b0c89181e34d86068b3b1a0c2ce45d18d061742334c693163d165e34985968c7b1a4c33b46298d2618f2313c6290c4d185631486148ccf19a433346558cd2195233ac67f0ce919be33f866e8c3f187c33e464f8c3e193a317c61f0c5d1986330867a8cbf19e432f46598cf219622cdc6950b3518b634a862c8bd71a542f545618d42158234cc6990ac11a7634f85608b4b1a742b040158b4a00522d0c5a1002916762ce80148b37166c00a45978b2e005216dc187049e0b6a560c06315812b7e077806115bd2bf606d804915b52bde0338afc954f02345534231811a08c21bac08f06e9029604480a4840b01ac102420180d60802101c06b0405087e046821e881314f4204412d80d204b2206c53d0819101e29e8406881714f4205413f827e2bda53dc06b14f52d8e034804915f92d860348193028604b2565c19300d204ec5654b5f896600ca2d9c5b30d06182c13a4b5d85a208e25adc4f70add2d660348193028204b209ec0690326050409e4b57840e09ca572c04901b6019c5724b55893218061f784528b1313a42c585888bcf18042f3461d8cc21872321c61f0c852a7e0268a9e80ff012c03f45e18d2617825a9c08b033a2d0a5a8c1db15052d3e0358193055a04b25a6c1c1169709a40ffc06b03fd2d260c980ca8bfb17f410b479b84461e6a5a3c3b50a11171e0248a90815f171c0574b45809a2a425a1c0e7164b0ed4065413d825a006c57e407f827a01fa31ac0850b3d171605785c50d0618d45924b2795b216ba2e0c0af164e17022ccc05f010e1664596468180be1a025a0c31906c92b061268ac0967f18cc31fc6950c7d2cf6046825901952cee14080ca8c6318c4349864707892ce6035825b01952cce0c3808316652cde06e80ca966b038c0654b3381de2cc614f859e965f00dc04b468184161a02596c39f00be2baa595c2811653026412046818d022b02591cb23015d2c9e349864707852c9602f8344964717142f680788b97172c0574b218ae611fa58fc5c1015d07a60f481f68d032a7413a451d8d361a0428e4b1d80be082401d807495d317b43054ac9814608fa2f9c05f15d219842f981f5001e00145644ae980be16dc2ee8ae88c3719e430d4b1b84420a12569c015015e2b4c2cd46038cc2180a58cc1e303ce2c5e0e1823c95ef03c457b463b8c3e18ea58ac05104662c4e0e181e08b87170c0574ad5815e2b540ae4b1186160b3a0fec1c103f92c3e0a682ce961b017c067809300ee2c2e2f685bc8427021410946a58a6a1a92584c26f05f5180633c8600960f193c30f85be960b1a243124b0380a20602580c55315ff1584343869b0d3117e633f85f88aab14d41f2842708b2155255dcaa109411a962a085528cb71a6c32d46898d161a222e4c5c9015d194634d86508d471a943518aba8b9f173c34a85b095fb037c0a0807e95f70edc0654af9877a126257bc069033e0aac09645fd815e2b4c2fe45fb8d2617ea253c4a708352bd60d180ca95db06fc26281f88bdf1a0c2f745ed8d0616ca08fc061023d167e030859e8b7714ec14a8ab90aa516b634a85ba8af316b42bc45a78d2a17f22d1c06315d9166631d80af0b4e172a1a0c5ed0be616642d185af0c720d02579c5c5015d0d061a0807895e31a0c31a4aef8be6198431c4aed837e07da575c319068d2ba603a800302392b9e04783b30195176634185d88b3f02bc2e2859f0bb2048a306c5a30c190d0600383408bab1a4c2ea4ae5825e01fa34bc075015e1a5c2d741fd84ce01ac15481fc95c719e42f34ae1828e106a563cac70bd92b7e0c2811c95bb1a4c2f64adb80ce01fa2f1c6950bc52b66349863095af02bc2e2859f0c6a0cfa56ac5e315a71a542e14ad186060bba567c0b505092b3605785c50b3e176408f4acb81e204b22edc5db0cf217c2564c11d00ea1754563c6930b5d2b1634a85ce9587168c2f941e98be602bc2d185c883c7078c00e81e882cf022c0b34ac1837e07d20b3c0f702cd1a5e34985c08c3301ac13381c103f916b635185ad0d2e15822bbc08b02cd0bb62a0857685d70bb406282ea8b5714f419a8471080d16a62d586188397072c0e685328aab0ffc32a85550b521a3a55fc53d0add2af6191839a957715045594ab98d0e183e34d860e956f09b417b4621838e00ca2a4c5490af1185e31086a50c2d2ad629e83e7086611cc0888408956715642bc4a9588e615ba308c2970ac22a543084ab188ce15ba557c3db0a11194e34586528bbf16a42ef4aad8d161842555c28304f6032a542c52115092aa6169856e954f098c10f4aa588ce0dbc1c94aa3893e2a86344868b0cc908c60e18231043d2a7e03380e100fd2a762f686930c110006003800300020e8419f811f153718dc54cc6790bb52a5e2b0866d152b1a2c34e41c7838a071c2994a93877a032a548c0df00ce054403f441d88da0e6a20bc41d0a52105a1c5c08f06360e2a547c19709560ed424c438b87160ecc1ba4a8d8ac20bdc34c869b0c452a2e2a284290aa92a2623a8a8785aa15ba542c2d308ea15ba541c5350aa612f4335c68707bf1a6c33543cd879a0f7c06545778aa615dc3428a818d4a1a8a53fc5350a8a155253ec3eb07da00ca53dc1c904c208122a8c5350aa1) (ReplayFast.packedGroup 6 0x143c28886568e6f153416f8c628e670fbc20f45d1832a1742394c36f07311c962b28369072d1c8622b847b08811c6e16a80a304791bf62d28aad052911b639985350dfa1b4c39481b50e4a300423686870cee1564629873688db117422b871b18d21c821ecc46d07b1195632a83fc990302240138019011604540c04c7d88e60b4c63e4c7f88ea0e5a39dc4df0e7531be2318c6e94630e0c1bc8a3098fb14f45f34c7b852e1854348855098f32f9425046d989b61b6263bc089011a08f263ac439080d31ce337861298e30a2414b4c018a8a154a394c4dd0e510d862358c0086bf0d7c1b08ad287b3023c04483d9072d31be047808b0906114239dc4dd0e7531b62128c6b87ca0ffa634c08f01161194634465787fe0a5c30a865698d30fa42294c67835a0b2a632c089011a08fa631c58f0b0d31861688c5f81120064046802903ce08fa62ec69d0cde12ea62dc0190052079a629c08f011a2e4a151c545054516a630a8c5285470a8c2a885a90d21316601b8077161619ea62bc4e90a1131561ef86770a2612f2629c6910aa531461308c4f839207fa626c25b167d312e02980a4839f073c0e88532967f07040ff4365874e0c641a38b3f06c9165e03181bb0b2d3126071830b05090eae1d58319098a0d1a623c4c506893116129818f15e5294e06a80d714a5310e0718195019531060718c3f832e032a61ec1c3043d30ee0ca825d06060ba261cc0df16cd1a8e3518684986f19ac2a94c3580d2105a619c37d06f22882618ca29026a2842617c0e501ba289a616c0ed02620572615c05502292dce0228b728ba3023413180ca820f17440834bb982f62ee22e7c3fb0b9e01da614c25d05d1173e2e78106984f03f42bb4c2586020ba2611c44703012b360308acc963f01640f3415d830a2c7c2f2815c984301640194c1f848a30760de82230425306e0cd826305d130665568624982f12c425e4c1588d615ba609c46b080d30461f48406981f028c1204c0d8a321302605c2890c2a0a52604c47b180f115c2504c0588ca0fa42044c038ca20f7c25d851707f90e262308329071130061f3842f08112ffe2a7841e97fb153c15d4bfb87ce10225ddc36f17752fe62c8856e97ef1974344855297eb153c09482ba97e7119c1b7844c97e311cc2034bcb88f6110a332cbcb0cc92fbe32a868f0aa12fb632e865307fd2fae2a0855097d31a1c2a84be78b2615ba5f2c6630cca194434483ff0a1e15425f1c11308152f861df849e97bf108c1fe832307360efc2514bdd87de113a59dc27916752f6e5ed8582979311645e44bdb89e213bc5eb4bd989e2032a582cb0505f12f5e0d981a901952f56088840897a70b5c17c423184c608c25e8c5610a1615425e7c4e90b092f3657f855097971a242a84bc987ca11125e3c0630c722bc45618af3001607da59bc089166d2f162338452978716b43194bc1868e2c9c03c4b25832e0394592467f80c219fc54d8122977f00f41a38b2700ed2d6607b8b58891b12341f7844c977b0cf41a6846508112eee1f78463090211325dcc1790add2ede0c98303036d2ed601d807896bf12d45af4bb3890e12ba56ac63b067d17f6042824f15a90c3e042824f0bf90c2618783090add2ec60bd81790a0d2ebe1f38406975b09745d4c0e317512eae1f28440958f06ec58e8ac703e92ea61818284833f01a40cf80ca860f0c1c2b74ba78a9616342438586974b00dc1c18077161602525d1c077174316e45cfc64f07892e760d0812c973713fc2b74b9989e6160a5cbc2ff05d12e560cf825d05fe0aac1744b9389d213525c8c4570b492d260348b48971f163c2c24b8d83460ba25c5c4710add2e2612785e10bf62e1c0078216970f061c0ae45078a0e15ba5c2c25d03462d0a549c1a3152516ae21883e70b552e0e18a833e970313ac0654b7f85aa08fa549c26b15252df62f0815e96f70e0c04a45a1823e2a642d04b7982fe05f42804b778cd2172c2d7863b00f22dd6003833e96e70fec0834b718af615ba5b7c66109c9078601181e096db05e40bd85018a0215ba5b5c5ed00f12da6256856e95df03545774b67809a2b6a5b2c58105dd0b1618082c4969f152c2c14b4181e204b2599c18501de047a597ca9709812c8617a82e8963f176408f46098c1209ca18fc5610c4e0be218ec31f063a14ca586c1890cd12bbe1d283c295db16342a584870b052bae06f814b00962b6a2f8c5f11532048a15fc54f05810ade15b852b057d1a8657783468d3f00dc049469b81de048a0f4c06303d115e62ac85788d3303641e14599874e1662340c2470d010d0603283408d2b021c5a0469387622c82345c25316651a0e0328aec8cff0ea4575467d81022c32176c55905d919ee0408b2e8a9315642a4407980be01e203ac05f00e901de02f807680f7017c03d44438ab6110a220c55b088112fe29b84be898314dc260415d810605720fac06303e9025e040809682bf020c0af434380ca0d0a049c08101250d8e0438362867f019419f434780ca0d1a1a2c065068907e603181f883ef018c0fb412380c2048a090c06102410476030811c812b020404a42998a760a6214bc53b052d0a6e29d829a880314e420043ff8a720ffa14ac53b0529085e042821686cb021c1b245538a6a154a2bac5590ae911162ad84448aaf14d42ab43fd8a720ff210ac0850429)) (q (ReplayFast.packedGroup 6 0x24444834aa38a8a2fbc1fe491f9546154215fc129057d241e48f845f08ae241a48fc90908b6247a288cbd10c2a0a5428a85111799367e13782f6917715042a285431175367604580890301184629d861097a31a445e8440d88e6044421d840c9b37075c14a444582b611126ccc1d71ac9356e2a28d5a9b2f1a946caca830d0e146465c4cb18a2232c26c9c5590a82136c5804c7398e6305a489c45f08ae244a3d1c1dd03b61e8a6c8c1dd03b61e9a57fc53515fd24be48a845b125d363e29a8bcc8fd3075c3f44d8d887610226c5c93308be246a6c4c2d91991302e29d8c0a951b09bc54648399072115c41d4d878a7619da6c2c1db131d19c626e86768cab1954338479d83ba076c3ce4d8388b211844894d8188b211844394d7f8cc218e21ffc10507fd353e0828d4e9af718546bd4d7d8652300a6bdc511052935e61ea8cbe9117116422e888a92231164230845d122135de08286569167108c4594d759962305a37ec53b0df935ce0ed87a89ae312c42a18a829adf34643db48918846224255bc2d7156d35b63138b089ad7150c2a94d69877e13842844b018a6a2c026b3c4231ab5359614482949ac716943368cf29817302c2b04d2d8846195e32b8d2c9ac30ecc1dd85089abf076c60b4d5d89b6320a695cd2b0801356e29d8bcc952f2a5c25e4d5984d614226a7cd4f0aa12f8e0478a7d080e102418d810d0065199633284a0867711c419d8be29a730b6469c419b83360bba1ebc3d701951556082855497bf108c5ef85569aaf0b3c4c74d55834a032a5efc4750d0e1a3c328866717bd354e2c785829a6f34dc3544d2d8aa21a1c30786511a59354628d83fe997732ec2ab4d2f8ab234ba6a7ccc30d0d35361f2872097ef0f94390854117ed352e296812b020135261f881009a8f11ec6644d4581b217026a1c01f03cd350628f856e9a7f09f41204aa19542155a351c6a30aa134f602c839a9a770cdc1cd4d39960a29fa69bc6890d4934d629a8539110d34ce0c880ca9a6309fc6834d2f8cee1a1c3524d2d87fe34ae28d82969a5315642a08bcc95ff2bfc2ab48578a82151442b4d27858e274a3bcc423084a1de264cc0d71931321e2148c86977b01645de45fd830e17f2187c187061d328606b8ca0988b018c622467f831a19fa668c24f05b92ede1d286988b33035c2cc468181aa1a02186c0e3176d0106020830c991f018c6684c6d88b231b2631c189191d1ca62338728988f14f46314c43875e311a5bdc0d316f5057612e8c4281df03bc0ae4bcb88ae2f2a5d2c0d31749349612782129a470e9c34a4693831e1a4a341c2510d0519f601b867c85db14d41764c7588d631d2684c0591a1134160ce8d04980b0d846024cbf88ea32fa642c54b1909152616c85488cf7033c33d4a8b8a6a2a2a16fc58f05bd1b6626f86d8868313141a04baf88622eba690c3bd04ca032a68fc1dd0451347621c84ae8d8f076436342df85be324268dc437082d34660ec84dd182d345e12d82029a2b00b400d81e6971f152c5c74d1383820802688c0d50681343e29882bc97830c541a1434197820d02686c3bd0346160424c4c8b837e322a685c1bb04a607d2684c22b1625341e2c985089a0b0ee422584989a0712cc1b684d09a03038c0db828519ff11bc16a8bf897e3007c18d8bf099fb07041024cfb8a4e148429681cb19f3096c0ff4cf78706010c06983a1062a2e0c3198af10c5a192c196842507812b4e04180ef030a2b4a67acaf1067d33ce26d84ba9907150c2588c830aa533c626d8a8299df12c42a9868707be14742ae84ba8d7b1af421186c29937131464d4ced88e6102a1fec45907ca0ff264fc1bb193d33ae081836099d3148c28f841e99cf11d41cc4ce58b16160a667c29d1835139e27382ff199d338e22e84a2980b01a420b80c3017e301465e849899c305bc2b74cdf8b1615ba66ec52919b714c41604cd98c7e0d8a66bc0eb023d33560c6811e99a7119c1cb41e1802e0782668c085037e166a667c57105e133362398bfa82430a74090430d844e025a183c30d060d2ae655c82968007035410582470cd22b342d7800300e9332e0df81e88b4709342d14ac784122b1a664c6a30d49327e1038c9e98270f9c6094c718b5231c2635c45918d5331e31b8af115322bcc004811e998b14b4293841a9987183c14d45758a8215d2660c36f09a132fe051839a997b152c6564cbb8d0e32e63078294996f077426e84c2996b02fc059812f036d2f06009800517812f0e2d78ad9067d2c765e1809483e72c742d781f30cd12efe18a8bbe996701a420d4a0b840e08245054cb198e60a52657cae904e532ae06180bf00d232ac24c4cad80d20f9c20d4cab87de106a2f8c5f103f132a616981b68d570b642a482f70c4e1aaa653c22b05093296234856e94a3082c1048a50994701ac03482df056d32862da8637067e001c03b4c9f848e07a21a0c34103ed32760dd8c9b84aa07da5f8cbf1022932661e08b6b96d6192a64bc58b173132561c78c9386360dd2648c54d0b09323e21f815e8d37061434d4c8d80c206342e44c8b849a07e2644c18b0245187e23383670919181610986050c3e138a643cb050aad0f3621a84af186a0f32642c487085e0f9c20a402980d607fc01480ca99071a1c1ef84ba98c70f9c600c54f0a650a6628c82988e6704a42a787328caf) (q (ReplayFast.packedGroup 6 0x150c2a98cef0d0e0a4c1ef84be879b15a42b183cd019538161c7833c97a30ee41c78bd0963b034c55c837d163936fe2b585690302112c6df4dff939e2f462b4856b0a7a0c6c649833d08962f426f9c0d71be500ae0158dfe9c0714842694e0189de2bb2582c5451609125624a8c96912710940828892890b147c2918197032610621e6c48507991e4621184270f21367608185690ad63672659c51f0a4632ca6ffc5690a7a0064047839706791d5e0228756952b14f416a8a94980707746584bfb98062fa2203c40717f537f60ed8cb09bdf0ef46f744978a96125c2c34dfb87de36da138c075041a09c26c4c3e71b8915d623d8574954715b411e485588e6362206dc04901b51ede2118aa2880f015c2034341875e0d023d3c7ef0f6e07743d3480f83ae076444b47f38fe621540eb880e8fe7076c0ec87f280eb00ec03a4ddd807601da0e5c20303fe0abc0e54ae98772324a0e7c1cf154d09c6574827080eb083403a4a33806e01da49bc3a5075e28ca498c62f0b7d012e0258114924f24c44938423126d07a6006801303d135fe6bf84e29b2b0dbc5e24d1d84d2080a658cd1d0a1a32c268ecd950aa532be06a8caf00f120ee1cf83c288d711ac1ee85911a391dae1dc83748ed320ec3b584230ed121264208849084a1dba41dc429084e20ea6c6c4710735362653e840695eb358427584d087b70f6c57a4d5b80b23742688c2471a212b460ca8ad09647017c5914c05875a2e0a5eac3a117052aee046826101952ae61d38aa986320cfa0e8c21f03a213422e7c0390b9d0bf618282fd0add2a2e0c681228eaf0c541fd832c8eab13a4269474f94d60a7c53a473981aa01e2383c6671bb91ad622f84db1b1d14fe22e8d2c88cb1c8c29f872f0852108c23286b50a961c1a35ac739156a1ad2383c7230a7e1cbc21484230842153c61a84770e0e36243808ab50d611c1e3a78ab50d8914fe39784650a7e1c1c65a86b48e0f1c1c23b80691a3514fe383853f0aa21a4431382f905ae11dc2c487551a721cd23aac54f0df11d4622f86768e7b036417d470788ca1c342a7854b0a7e15443428a810df2152439a470586ba134237fc47317a91bae23981111b191b7e6ae86be8c2311cc55444658dbe1194378854f0e120a24391854b0eae156421885ab180a1cfc081845f0ea6136c30844658dbe152c2a785290e46030c05f86eb0dfe1d543838559086216ac61a873d0932117c232875109b6356a37fc54f0a961b7c375854b0a9e030c05f84310b5630d4602849902062fc419186ff05122ae46b546ff8dfe357438246eb8e46030c05f86ef151610cc61a849917e20c8c2d586e51aba1baa545c6dd0d5e10a454584310b5630d4372847708be2aea6d4c45d0846199236fc0c30a9602fc36f8c351bf6126236fc72f0dbe14fc21087230aa2152c6fd871d086e1a1c3288da90e922f343624da988ae36a26fdc2d30a3e11a45f34df78a9601a41f78df69bf310c46564df7891e107a27fc56709fe0902650c3a1194133460c38cd099cf028c673404181a201026c0c4631b0130462ac8de097e31194608432186422fc20f9c06303e50d7e043835e99df14dc6774cc780c2331a6fac4c50d42326a6f9c03d00ed19c629b867098ab14dc62a4df184fa09dc0654bd988b6169257dc0e515f52c16582855289df13bc5ec44898912325a6f7c25f188137b617182e1019537ae21b8158948329045078131149134fe04c8d3e9bd314a429581009bcf026c1cb40db81b60292229c46908a536ce2a7841a88a736cc229848d033a032a6f2c1811a9b06442bb472587961c925f7cbef1a99242621489089bc713b46ec85089b0312045ee487f9b0221fc22d88709bc3156c4724ddf832a372c0db4dd1811e37426eec4770941202616c88089bb70ae415f82ce980337241f78c0088a32d542284dd78192375a6ecc25904be134a567c0c5159d375e05c828496f7010c5bd4dd5833203dc0964dd389f6134a6e8c31b0065373e13f82409b9b050c20d4db786420dd269ac53b1a6905860b081930201294658286a482c7058c22747bf807201da3ddc7bf0f7528266db88c4940328245008a511499083e0eb820e9b9702dc05a82ee9b930a3c6e44db180d603046d84dc58a9e04a420d4a099b8a28226e4c29100651efe16c87be8007018c0014dc782ca114a6e2c20d040e28123a7c7490eae108c3a74dc38a9e0fc414885329b8311cc53e8033021a10226dfc181034a15da6dec4771a6d36ee0518c7e941329745288a089b73015c08a4db785b2228a6dac0b9018e06da6aac1ab1aa936ce234844c861f06fc1874db180d202fc17782b69a6f34dc2ba4daf813208f26d6c8bb0aa136ae292856e976716345d94d97835e0b125edc58d17b5356e1448d971ab536a623d8aba9b2f108420481030c2132c665884bc8d47150435147db88ba1f6a260c54109ba07746cb440b8cda2ab414d829502061464260840a9b4f10c45fd4da587aa0e6a6d1c58b0b0935ce2c58c909aa307746b988068ca7109408285a50c22194c6a844c1864613026d0c45d107115e62a385789833117422b887e8eb707643ad429785f2306414b43d7866a10321e4c3c907ad34a629a8d2898db2b143194bef8cba194c1fe4bd180a6060233ac45f08ba21c2263c68d0cea131a5e6c10518d924462138d76920f) (ReplayFast.packedGroup 6 0x3bc521837f144d03be1c183791449024e06b8b6b03bd01b613f809300da32e46ff8093128e01b613f806d02a20b3a036c06d06b2274a036cd9d00da14f40a5804a815b36744e94093824e09fc1678143029a04bc04980ad12c605ac0778964815b049c13f82cf02860554163829d025e024c11781610076017c08489b7130602140de80eb015a04742eb859b062614f404f80a3067a279418a89ec824f024c117828104f209fc0b982bd1c0e049c4bd816b185a261a093c9b50112017c0348b4903260e746da83d102d638044e8898705de035c0768126857b04bc0498173045e02240b0828104f209fc11089b5037a25b40b581a5130e042407689d3028a0af44e48d250bce2e1a15ec97b130e26d428f852505d20bbc14e82bd0ae22b7c0358b390bba13bc1ce86611806275a049c27f0126256c1928155161e255c0848960812716fc2cb80d70ad6058401d827f044204bc1678325012616f42f68079041233bc4d2459784fe165c09782cf0a0a27422cbc2210cfa165a367c059067917ae0678c588b7f088433e45978a0a257a192c2cf12b505860b0822b0a42374a0b0c32504fe08840b08958864b13ec19242bb85760f0a1fcc0530a7a0a4a192c22f1c050aee66c864882c3058433e4293863638120efc379107505860978d5680db09fc036816102160b3a0b0c06d07f20584067817312b50586010802702c22cec03683f91a2a263c01d828104fe0884085839d02e606dc4ad849b07a2024c4e88b9f0b7d05861fc8d15131e00ec03680f112f60084013802d0a3e149413c8221018e05740b982bb1392256c10280cf012626942de8209053e17bc685406d8042009c2928523050209e40368161019501b6149832507f209fc03682cf1a2a263c28289d101ae077a149c0f7032600840138b3b073a09fc03682cf130e0fe470489d30a0a274406b805f01d215a428f856b050209e414981b6864b0fe413f806d059e381c70489d30a0a274406b805f01d2008401385690a3e15ac1408279026225ec07b8b490326261c1ce8db5052712a45ed8181045e26d417781278bfa2722036c06d0a4a148c0b0406d824e03a468a83f900da09e40108027167626c44ef839d025e00bc00d853d0526266c4b38975007201dc2d785b90baa193c66a83c3133e0ddc1dc833d13320de44ca429387f201b413c8021004e2cec4d889df025e165c0efc3f900760e74074802f003600b429e827904da088403b85af0b6216e42ea8add0c9e0f0c1bb833d09f607fc0ef898512fe25dc262829283bf077c4d48cd506f226cc1dc89ac83bf17ac01d805f0a7a08240dd81df1302278419483250d9e166a4c0ccd5193627a44fc8379077227ca2cbc3f9007603a403682790042009c59d89b113be04bc0168981158e16bc2ea89eb19aa27dc1dc89f103fe021c18c8597135d2b1e6ee83f893bf035c0aa89d093630084013851f0a462d0c093841e80db04bc70483f900da3454074827f133a00ec693829d024a05644c180ad023a2a642da807701ae14144fa40ad853a02b4054818b158e277c15489b09c13147c291827f0842042470381270835381e167896c9747035c5d14d9d821225b21fcc01b050209fc6ce8e0706b2049c1fc4969936204244b44971821225c2703c27f050209e400d8d9d1b7e0494016851f0a4a07fc15e8dff82aa053449ec953021224f26dfc2c7128d367656d8cb89b0b2c1c1e14cef98a2313411f4cb9859e251a601c25109c92fb65668cc717a3004419f4bb387ca2fb42204b7f893202ec0654b4f8f5a1e743e94447871a111c574465788ba195a228c089011a2dfa05dc0bd0176023c045845095f7023c04684d6958b157c6fe49cf891e2d3a4becc5119f6134a4bcc36909a10a4e149897f12fa035c5df492987be224e65c8519097d1ffe26d8cb0878f035c06a89c28213042421083f885272604282897882130a4c0a18141128e00e4097810312521ffc4e880d70212272c44983c68fff0a4c0a18141128e24a44e7810901aa1ffa084c293028605044a38039025e173c03b801101da16c42da89870c5a2b1432c816b065a0cbc084842d12b6136c601867c92530a4c0a18141128e00e4097810307f624a41e3c9cb139e274406b80770b72193c1e2839d078a0f1c1d1839f06ee37fc4ea49cf8692272a494c1431396224c1a489d09127049c0a18141128e04bc06b849d00ee27542d78ad9139a2ae44e78bd11b7d1ffe28289b88b5315142d48d648fd31ecc44781d90ffd1e8e3d187e9108d1e4625f84ab8a320a521fcc51f0a46106a149c2930956109c214813711261e444948afd036a0fe4167895b06ae274467b89cc925314f449287dd03b622023c8c0df0f222bea449c2930956109c21481370a7a251c16781b511a912ae09b84ab112624a257dcadb1872013c4ca49298a7a23623c8cafd187225641ab899b19ee265a255c53d036a0fe416783fb128e1f844438929187236121fcc1b5059e272c1a8894685271e043b882930a7a1df2149c77f09560fe41fd82930f2112ae21083fb1b3a32cc57d83f90efe12ac1498794895710846ce8cb3079a090c1fd8ba707f21dfc1498477036a12ac1678d3713a227341d08d7f06892e9e28f852308292c9e5938ab8890b137460143cd890a06cc1e64afb8ad22e9c5768bb304d6121457d42938962)))) (q (q (ReplayFast.packedGroup 6 0x94c03185c48c370e741de83bb144628ac51284cb887e1a52187c61b14521a4c07b8a130902285c07c80fb0d42018c4ab84130a66132c1874a298c361a4c07b8a130902285c07c80fb0d4228a457180e914562a7c6318a24953f284c03184cd061f0c3c50c46a1953e1a845154a9f92ae288c54f83a714492a7e26484130a6528a630d869301ee284c0c38481142e018c0418253015e27cc30d80f71426061c04182530902285c0318693015e009c0108183073a1ce661780ca8d430eb451146938042009c0c180cd068a032c1db8a268c3703dc5098481142e00840138183145a1a8406683450196289c1da83b3144628ac512843f0756186c34946a1945a03dc50981870902285c031808304a60ec42e2caf315e2310c511448192ca00b4102425384a6090c13ec02d03fd094e50b82471436060c01382430902094c50f80210196093450c8255145a00b44ab8aa7099609f46e182e88903285c1238a1b04a6287c1218ad104aa13cc5164325893a0c920caca1f031e28ac0718a1f031628440c38a1301ee060c0a1830b036e12042bb414584161ce209ec13d031e063450f8a110d4209741d785c5068a060c4ab8d01028a28a424e81948b8b131450b82b31a2d04f61a283af00ca094404280af0cd2172c54c85af0c7617142628a17189a345c50a829d007601e409e8a1117a22a2a2e2c08504a20ebc03283450b892a7662881ff143206e4548c2510425290e6288a169413331c19f46319586322a1a2c0d70be1060e0c18a2284af00f45104183830628220cac6310689060e12b8a270742060c50b804d032206544fd8a13143e035c34542578be2095c4fcc4f91459277e06a89de8f3703542f8c04d13f5060e0c9804d0be228b4508818313f517c64fc81c1039217c427d823b9432285450d823b0f35212e4258ada8be3031402689fb04ae28b459f85f09413064c50849f9818a07fa2f8ca15041a17c230dc65f0c6d095e1d88193032206545088a13143e060c50b82570d150ec61d78a22830701840c1825781aa035c4e98a1a8307065450f8257032e28ac2b983b10322284c0418183018a02bc30d820318a20a746688a189363314450c469994f6021450c436381ae2c8a0a0c0e3143504f612d8c4d040626c450a40ef873e0c5c1b1404d9446013451685f1009a28b407783a109f2289a077c351144203bc50b804d145a261c5c186990c722844561813d02820a7461c8a15037607d410385f189f6286a0fcc18b00c20a7c0048af30b3e17bc00781f88013002400585f092db0364121826704c6285c50c892512be28542d18a9d12d91a6e121825b04ba285c50f81bf053e07e42ed869a84e728441598a1e84470914111827293e70e8451149f1825a2842138c24504462c8413849e9831a06245088a1316b2260e4c189fa93cb2e5c50e49df8a0a286a4e9c505144d26de042824f15e526c61048a1d055a285a4cfc31d1841261e1218245048e28646278a16930b081c0dd824701b20ef41dd8a2b144a021c1d08065157218e45788ac315e607d40c68189053a28445ac8a129307286c06c820d007601e42d78ad9130a285c45c8982930b286c06c820d007601e42db860d0b5e2b644bd8983945a0eec55c8a2492f7286c10680d9049631441398223143125de06f8c2f13f6083449bc03b12fd1a8617f8a1c8d3303bc50b824700ca0d445108315143a2d145488a15006a0d5c0dd8207144e0e8406c8bd515a618cc31c8a130b4e2b0c0fa829d053e287c60e830118362862077c04d145a09a40ff801d12ed01362708699142203bc50d897b009903be4bd835114420ebc5c186391586037c54f8adb142a007467c8957142e095426281bb03f2287414f830b143e09740ca8d00809b037c56d80df06a228841d78067009a28543508a1706b228a41ab8b83144e18cc57880d90b4e192c1e183c501de1274515819707722aec60f8a188d43081c42484c50c722b0c64e4699926e28b406f81410326255c34c8a1b15ee006435080c91a0226061858a1c8d43019c59c8b3d142e1a8450c4699945a0ebc06f814106a2288418a833f15e2192c1df819306b2036434c8a29027a0f14077849b093a06dc51582df05a60ee424c8d05184525fe06b807892f7054450e4977952228724b6c22316ad25961568a1c8c0b09443024963855228724b0c0851995257e103820b142a27ec4adc925126f0d5c5134925917227ec5a28a1c91f313141d78af10bde230e1a38013193522e606c825504160d02450c1831142287c0c3818b1426284422581669143060c4ab858105fa0bba429ca1d0d072d840a180f71426061c186c2c5143d01be1d784c5037e021412a80631bea0d1c10586330c722bc450d8ac30d060a740378af302860c32037c06f191e03a45b0430d9baa284c0c38a1f1b2e0c32350c35114420d5c5118937098a0c543508683053a04f2425c147143921262628315075e0d1a41dc2d5154d20b62c580cb09de2d1c64b48278eda209626f87889013137426d88368ecf136c3b34769884e10a449245e791fe108c47c45bf91820b6444f459b91860b644504597902a20244114491941223da1e8ca7f11710e4e429884b0846210a0a6c49102990c961d18ba2857b209441384231059058e3b4884882c30e8c1e1414d88d2058a093c58b092d047623a839281df) (ReplayFast.packedGroup 6 0x2bc50980fd01fe00241d783ad074e0e845168a2b144a289c22584c90a6615f454740098246039c0748a2d061a002451580a701f6285c5118063142201841298021004e01346f789fb14362ddc0e586390c762b0c2dc82db023601ea0e5ca2301d228b40048a2b024601344fd80631422094c03080e7014e0c345bb83bd015e284c0178ab9067e289418a844b06ea28841c688a0824703a451680fb142e00245158021004e01346f789fb0416286a074c0fb142e094c51184c51afe310a073c0fb142e288c0318a1104a6072c07381e5145a13140fc8a1f04ba098c50d8a1912be25b42d18a270bea18ec1d58849144a0e2c51040e7819203ec50b80091456288c0318a1101d202a41a2879b144e286c073825f04b2048c5168a190bba131431841e581f6285c0318a1104a603a41358265143e28640c5829f0c69072e07d8a17001228ac0578a1300c6284412980e90896289404381cb03ca28b41358a1f03162cc20f2c0af14260024515844b144a10f407d8a17144613141b241cb819200245158063142203a405483450f36289c50d80e70246175c31f80af1426288c21e844b1a46289207dc27d04b6286c3cd80631422099c50f818b04c22864042823a814f00840138183019a0d1406583b5144d00260048a17014e099c13e40a78012285c01681e5143e03ec07480631422029c54585d90012285c0c680af142603f4030802d136e28641308bfd040903ee07480631422029c54585d90012285c0c6806101f626dc4d840fb815e284c07f89570f36286c12d81ca814f002450b829d005a0802004c0fb1436288c1878a2d098a095c0318a11031a094c0c181e9014e00240fc829d0b8907a607d8a1b14460c3c51684c504ae018c5088183068e07a4240425780c62844074825904ba286450f829f04ae2a2a1a3ca23061e28b426280fb1436018c508818d04a603a40c1895703f22b3450f8a1d025e0bfc680430f81f6286c0318a11031a094c074818304be1a4c186859f03d30a742ed40fb8be21e6c0318a11031a288c129820b01f6131451681e9061b02140438a19099a28920f4c0631422094c0c68a1d01d22b342cf812f053a0a7c18640fb978e07a41a340af815e0c3c5168021004e060c12f8693166a0c3c5168063142206140418a2300c2094c1ce83bb0b96289431d8aa8815f286c0318a1101f6285c1d48a1d053e287c14e80af030630921d4ca1b015e288c010802703060ea450d879b07610ea61ce83a10e7102be3cd830f145a03ec50b806302b637a450881851446094c074818304d6099450f8a19053e02bc1d8815f075a0e8421e8a2b144e13d457c83f1094d0c3e07d8a1700c628440c280831446094c26283af0996139c50d879b075211fc4fd829f061e287a273c4cb144603ec50b84c500c6284412c869b1431132e51180fb142e13140318a110306132c273879b0902286c2edc29f0b8b279450f44e794460ebc07d8a17098a018c50881850106018412985c90b962b0c31d84e71436257c46144e780c6284407d8a1708fe287414f8a1f14460ebc0c28253010601842e48661099613140c184e688ff11fc51144cb94460ebc07d8a17098a018c50881850106094c074829d0b3e12065118063142203a40108027030603341a280cb144e0ed41d98a2b0cfe289207dc02d01f607963cd8cf9143503ee0ad80fb005a07941d840fb9446018c01683af145a09a407d820488ff0ebc1d8c0631422020c0c280e904a6167a187c25d04c6286c50c879b04162582073c063142200840138183170a039c50f8b39053e285a148c29100f10b6e1058145052300140fa42578bb6322a11dc25301d200b42cf81e5853a080207dc2911a9102be2f4861d0c0617942f781bf053e34940fa826f05b5018e51180af061e28b41348a1704ca28640df801b016e097c50d847f01ee284c1358a1f01f603a4016823b00c6057c2f486031a4a08840f24063803602bc05b830f145a09a450b825f14362874129848113f6018c3cd80fb01ee284c041843d076216c42e183a70742289451381450716095a1d8c0af061e28b41328a1904d20ec2240c14715b511fe105884b13f50c3e07d80af01ee284c0418253061e286c12d847f1446285c03183af0b860d144e9447f815e0c3c50d82591432096c1d8ca17037e094c2d38216861f0c3c50b8a1d005a0ab4100430f861e257c51143a98f36131464f895b14290c3e1d8879b01f6018c07b8a130106094c57988f9144503ee05780c9016e03dc50982530042009c0548189030e28ac50f8a93009a05741338a2d13f6286c50b820b0682288a057ca23015e28b426580270042060c2e280cb0902285c12980cd009a0d044fd40af83060c3c50f80af02560bca057c0270042060c2e280cb019a0c3c50f8481142e018c07b8a13010603ec07c825312ae15c42bf85810a6628ac0c484c9144a0ea421f80af0cbe11fa265ca23061e287c2408a170996186c51644cb81ee03e407d85c5004e00840c180cb12ae120450b86a1019a0c3c50f80631426020c12986830a661a542c08a2b0312172c32184cb0992289234ac18305e60aac50e46838afe0ad4179461b92be28745ca8a1a8b8b17141a28a27009a277c4fd45c5861e287c2e28a1d05561a0a2e2c0f71426020c129839d0902285c03185cb0c86186c516839d0106)) (q (ReplayFast.packedGroup 6 0x9c0a08063009a27ec004820d041603ec50a81c1142d002601380cd009a27ec02f80071422287c0c5800915e617bc2ec806f142e0a7c07f800f191101be03180071422287c0c5804d13f6017c01380cd001219a42d780b719fa029c50a400980c6287c0038a11004e02dc0598009010a021c0058a19144a01bc50a81c31ab6288407d80e70b5e2b7407f8cfd142d03fe14f81f481f7009c05b804d13f6082c1028a1681cf009c02689fb01fe30ba037c063000e284450f804d13f608340378a17053e1b22037c69900c7287c0378063142d029e4bb802680c7018c04289b080c7001c508818b004e033405b804d13f6017c33485af01ce01d40538a1b1442018c07f40e7985e009a053c0071422062c02689fb00be009c06686690b5e02cc058800912ae01d450d8a1d054a0abc05389771429029e0e0899e80eb038c013406f804e001c50881eb143e062c06680090306153c34582c1142614c42bb804d13f6009c0718a1b0416001c0668a2317fe03a422580e6800f009c0718a23143601d450b8247009a27ec10580070b5e2b6456e80a700de07dc0098342814f001c2d78ad9143601d450b8247009a27ec1058add0012289c1d0833f002607d414e8b611439001e02689fb143601d450b820b004e03340048183000e04f40964007809a27ec50d8075142e082c01380cd016602c40048957053a153c0038a2b0822079403c807b142a00f407d81c7133e2882003c247009a27ec1058027075a30bc4bf82db000e2b542fa40758012060c03a8965025901d6094812f1436009c06680b7009a27ec50e8cfd142a08340538074804f009c51140ff807a25fa07dc009030604bc09682a7143902be14e8009030604bc08d89f080df13144fc4027815e289c0378027142e091c02689fb04161e6c1a089f8815f01bc0138a17048e01344fd820b0f36060c45c80ff074228b40578a19011a099406580691422048435680e8815f009c50b804d13f601bc1058247117228b407f81bf015e287c13580fb024228440cf808b14260624515840f024617fc10b412192ae061450984f702da338207dc027142e02141d0804d13f601bc123820b0f3603a602f8b76815f009c50b81bf010a0e8402689fb00de091c105879b00be2ddc1d0804d13f601bc0138a17048e082c05781f50bea2b742d78145000e2b52057c18b03c1009e02689fb00de1e6c013824304d228b41308a1901d2289c51180af142a09b41d280850306287407d81551a0e142425681b681d3009c1308a1904d228b4037879b009a27ec0578a15143a0d4c0748a22815f00ec10680790b6e1834111402780d601bc02689fb030602bc5138ae7144a288c0138063841a018a013c0af144e01ac0c1835d004e28ac1da8abb09f21352013c3a7010e02bc513806f0f3601344fd84f9145a092c0138b230076018a013c04d13f600240c18121031e063450f8a11004e04b42d7813d825e01ea057ca2300de09b402689fb03062cfc50a803b041a25fc2db860d12f607fc0f4802880df01bc50d4093807a024a037c5050456288c0fc804d13f6060c5138345074201bc5128b2d15e2192c0578a19011a2ce450b84fb078628b4619825504a634241048a14815f288c0fc804d13f6289c0378a25165a18e45618195015e285c1268c8b027a16640f0c29d10a62842057c21100de08ac0c180ae832b08440378a251446289c1158183032a285c057ccfb015e13620cac1f9009a27ec59686330b4e06fc126859909f6287451681951522097458d413d874201344fd834500be287417f8a1f032a0a7c4db85ef191501be1158183011e2ce450b8a27144601344fd84fb145a09541298209142a01bc13f81e1155501be02689fb09f628b4513825504a6082450a850312ae01bc2b7823503c501be02689fb04aa094c1048a15045a286409e8a2b143a0e841a281f90306111c5108315177e01bc0978c31094a06da116c259194d08ae51181f9045a15b412784fb0a0a28b4513822b19de285a115c221073a01344fd825504a6082450a822b143206fc3024253809a27ec1a28340849f26046eb422d92ae08b41278dd6845b08840fc839d12ae13ec51685030ade08b411a8a19142a06f4302424f860e28720fcc4fb145a07e450b84c5144508ee24e8ba112fd07f6593807883f3274c6288a19030613ec516825b0052288c02689fb19f604f451583b909ad03fe5118a1701fe28540fc8a2d117217c207fc24700ca0d141ce8925145a0eec1de8a251456021c18c8ad70012060c0c68a11009a27ec55c86390c762b0c2dc807b052204bc07f41f984da26144c141e984da28b41dd8a25077a28ac18c808700ca0d141ce81c10392285450c824515ae27a4090c18d031e09ca053c009014e19e450840a78b5e07a450f85d50316048406680b7014e27cc61741e9816e2cfc50a80cd03060aa453d82711431079601d80cd00f2072e10681408247082c123879b0012060c2f685ef00f60b6c0978c3101ff0a7409640e9875e092c3cd80e91432021407d8a1712be0d0207dc1fd1a26287c1568a111862062c5f640e984961e6c0748c5112be285a074c3411485039e0438a24815f09a401440a780be29ec67e8a19142a0214127803b0d2d009e6288a1904ce17ec0138c1f00c72cfc50a40279436099c2fd8a9d04422ea2004c9571446) (q (ReplayFast.packedGroup 6 0x19bc3468d6b0e5d0b6e2ad8bd8856f02a403b424d89b6093214fc2c70165056626d84b11ac5030603484371b6502ce05980c102b21b0c35c829f087216ac60986b706461b7c360429f816603040ac86b9049f10c417f4159835e056414f80c100d601a421b84d902061b9c232841b049e1c042a28c70853f03043a381598876044426c40c181821bc406080b30d5e05640d7872282b3030405986af0846117403484371a36136423b810318f10306059870d00d2019c0608103053e37ac23287230d861af415b847702b2150c360415988ba247c2a886870d0a1a3c328865b1502199c0ac86c51bee1aec2ad83e507fa363c1918381047e1ada15bc45d0a7201a4289841f0d620f8c1f78545051229fc35d86870ab61edc33b851d096e1afa14fc103086a0a7a0acc06b00d21a8c2a482d702b10a7e035806909b21b0c61a848708ee1b1466482d705b2056615b86b0818302cc060806900ce32cc61a829f0d8605640bb8175035e337c16d429f986a11dc1fb853f0e46121c0d7806b0042005c08a86c5147a28ec36084c51a6d03062108437086a1b0c32b8722816701a40338021002e04bc05983f7018102ce097806900ce008400b80b3018304540078435196902ce0598431197902ce397870d0a7604bc06080bf016601ac03481b7087215dc14e82f1053e1d3c524429f818202fc2bb829d05e2019c386806b0a2204d4506829f140915de6d886f88a7704bc035806900ce008400b81150e92003c2a084210aa234e434887010c4e2f4c15b451380d601a41278bfe8a2301a452382d90e6910162028db889ef16441ee8508898f35ac25884c689eb083450344e79bda067a26cc06700d20562093c2e7024d06ee0dd8ded01fd132e21187fa895b1e8c3f444a7811634ca174c2e91aa60bca006cbed001a2822224c449077236da04bc39f06fa0f045838096865f0fec022832e87e70fd41f98032878b0e941e244a5832e12ba24ac05103cd124e2ac88f6890312d410d84d282030fd4080447f811a3482229c083161910ce01d82091931107625881db097d106629e8b8a87e3203c3e443c39aa21ee41d8c1d903b6201a027c04f06790eae1f78418875316146f78586873b2a6c599439b810a0914579438d871a246426f884c871b137426d883483eb07d417c436586ae0e6a1a3c55b10bd0d166e48033096a311a1a1c3bb06e90bbe177825d1ab10d0610c84d4861f14bc6a542c985920d82186c8c70846232a183c42712110bfe2328cac85bf16fc47842db88ca32aa164c1691b010b1627489ce842f136c10b42af88b22eca153c2d31a7d0a961bc80ee8543162c5e74299819e28ca148c27f16b909f62198d8884e701ac55d41998a961252015c0890055059e0cc816684e30fbc22942698a761442133c4dd1a3d097e2398be284b30b446e74257893636820e1c1e303ce070c551425580aa1882129c2250d3d093e2948d0e849b117c194842317f508fe24f8441077e0d7408e419f8b1e067a11ac1b11bd908c62498c96845b09fc58c8dce845711cc5d7422387d21baa10fc2d5181d085e2308d7c842314d469742058a962f6a03ac53d00e907e62298371029a032a0fbc3a51a89067e0cf858683eb185c150413983b604e20f9c48f07de2fca0f4c53b0ab20c7a0f2c3a107850786021832d1262025209cc53b0d3a158433786150271072e26e81dd07be183c09cc4ab09790186030805f0271072622e8d668383117429d8652837f2d7c26b41bb9bda049c277419f8b1e0c446f78584832b13a416f418387660dd20a0c0ed0b9d04f64bf83a1178504ce02a8b028247169428984ba824313a407fc54b1b4503ee26b823f07763252073c031043e099468140af86de2e4a055c4b50011029e1ef860f053212f203ac591182901be2768b8080c7144c541404d811e0ee461f402787a61072007ca41001e28d409b89fe801f04d409989fc80171e143c384230f1500261b784d6800f149c15c40058746063c33440038006009c07189871435000e0018a23004e0e8461740038012000c50b800512c6009c02689fb0c32072c50a40058006285c0048005025e287415482c4800b01bc2db860d0012000c50b80751436001450a800714320724553883b0481001e01380cd0445001601380b7167d000e0048a1d060201344fd8183000628540dd8027019a02dc004800f000a16bc56e81f5053a002c03a8a1b04e228640fb80071422018c60d81f3030a284a005c003142a06ec00780050b5e2b740fa8a1d0012009c066804d13f6017c05786690602002a002c003142a01344fd803b001e009c4bf8c2e8007003c05385af000617d431d804d13f6009c6178a2316ea25fa001c00f004e000c61780a70b5e00140048a1d060204bc0fa829d0591001602689fb000a25fa053c009009a27ec0038a1100062874180800f004e033402f895715ba002c33480af030a06345608a1314562864118816f16e2372a005c0850106002c50c8a13199e07d2001c00f004e033403a8a1b00060bd42d9800f00dd000e03a8a1b001e00240038a11004e02dc02689fb0306018c001818d145630bc51188b916ca28b2037c027019a013403d89fa800701d450d80071422013400189fa80c7001c5088027019a01344fd8085010602ac50c8a13199e17ca007c027009a27ec10581408013) (ReplayFast.packedGroup 6 0x115c11f455d88ba2f7a07dc0fb09a5048e29b81228643034c304402f805e0c8211dc0d7047507de12581f683f30fbc0fc40638aba018a0a0c13702810f3621a83cc8c0b082c68845f5922624ba2f9c2df09ba165a29dc53b11a6115c46a411b8646046a2f8c87908c222122f7c56704710ede3d984230f610ba61da83b705d117a61238cae8bcb223c21188828bbb359444f459b8b3623d22edc1b10375116e6c1890b08b624822e8c8d708c223322e7c92b084e1e4a2e2c92d084e1e522dfc92d084624d22dbc891110915f63b4857c8b6719d4440846110e9168e45b84231161167e2118d288b33239c22f88cc8b1315141448105084e31ea172c60f1b31095e12b883908b22112092c09d072d042e17284f11ae50406092810b020103d607a8db889171534173848b0b0d15f63c784230f191076199841c8aef15042ac86b48acb136c3a8446388c615ba2a8cc51167e08e20a6c3ef029907460e884d48a9335443dc453f879e0f8406544958472125411e453b88b2117446e45398a82115c23d891e82030594080442f885e304a28ec59308e62afa289c37309a1046e23a811a817f162c27480bf05411446131806685070a0c557450f8a7a1842277c58b152902fe05f80668753163c18183a889cf0b54564447f850606ee0cc81ba801f003c23f43f3801e0fca1a2c00f0689095600782548753003c1d441f9801e07e20cfc00f033d06fe00781be809b003c026406f801e01ba0ddc00f037513660078ae6897b003c4cf44b7801e356a253c00f105912860078b7e879b003c1e64487801e2152241c00f1be111960078dec889f003c2774445801e37ba21dc00f1aa909c600782708873003c6e8441f801e300220ec00f1b810ffe0078dc88793003c1e4425f801e097a1edc00f0ba10f2e0078c4082bb003c0ae43ab801e2cea1afc00f166d0bfe0078bd685e3003c59242c5801e2a4a14fc00f16a50a060078aaa8197003c0654033801e00ca127c00f14f908d616b80fe815f13a41b780af19820744293823184c60a82116c00f05a611a42c58c530ade147c118823505410816274858b0b12160c29485270a9a113c60d875483df003c6378483040907b62308329049a1434287865519e5073e10b8be882df12e465d4133801e0b542c58a8900da31dc38d85210a3e13a41508af5043214241ed858282370b540518ce703020d74222411989d22bb205fc26303a202fc0e740679726019c3aa40c3801e06c427340bf8a5236dc2248b988167162c162407380d614ca038cc6900d7003c5af4069822e0eaa033c4b30ed501766a68132804b003c051821f04f20a0423a8181094e0f2c1b48dba801f003c365402389b60b6a010c5930831005e2c98a94801f093c010800f053e119401184550e460b2c3618df9002e1ae435d86bd08ea1adc01286c508f615045fb8d2906f6247a012c19501650086007829f08ca1c8c059812f059637e400b80210de21b9c012873708ee36a42a186ee804b030c05f802480430a7c2328df90046115439180210e2d009624c82fe80430414696872e802f11a4011400f853e1194011856908aa15b42b28723018601ac034806700ba00940108017087204bc6fc811502de2ee423a846906ea107400787090de21d1c39f874d020a27f451d8a35147e01cc03881ef03da046408d835e801f030c01283751bf2003c37386dd0dca0bc4374400f825e030c012837500d2019c00b80211bf204540078421016610ec53f86870d1e183c32886671b32128423b841f07c60ffc11686d6887701a4033800f08421c04381810517ca28fc51b843f094110e614f8465004615a422a8565018600946fc824f0d721b0c23a84690d6e0dd421c441d8166030c05f841c88731aec39180b3018602fc5dc82f10d62107617f8ca309310bc62118a7f0d0e1a3c328866707fa28c4251424f835a02ca011c023053e093a103c207128509f623d8da8804702cc0d686b30e2e0a7c391872f004601a417884390a8236a423b847b083a09f438142ff816601ac03482fe88731c8c22e84290e1610742508be5020a1bd220ec0b300d601a423b82ff8a26153c5ff830119b50bc614f87230e5e008c2a28da90e6a0a7c391847700d211ec38e827d87de119420f4023853e1c8c13e874705fe02cc0d686c308ba10942c7854b1bee1d34011830305e2161a011c06b00ce005c01181e714010bfe13e829f0e461d1c22e80b3035a1b0c212858f0602152c6fb85870e9a0bc623b84a10cc619445e686f084fb02cc0d682d3053e09f418082ff0e46108c22e80b30b1e152c17843819542128217fc0b30b1e01ac03482ff0e0215346d582c085ff1c8c35c842914fe1a3c33380b30b1e152c6fb85870e8211dc603427d8166163c0d6872300d2328c13e86b90e0210a453f868f0cce152c6fb874108ae128423b841f0b0e148c17e427d8e46108c22e80b30b1e01ac033846504fa280418182f18aae161c383868e853f06d4059427d8046005c0f340c187420cfa059c0b3059e10dc36580c10ea61bc4178872a81831cac14f806b00d235ac343865b05fe346c13e854f01820fbc66284770e860f8c298874b05821164220835d035e343426842ff8e56150c14f80691a3609f423b81af0e460bc46d486e685e3019c25881db05e2107425e832309b60d6c1ea871085e3))))) (q (q (q (ReplayFast.packedGroup 6 0x82062c0c50b1e09a423a82d3034e06b40d88c81059635041d484a7033d0eee35285570aa615141f7430785da0952053c8bb186e029a0b1c163090a0a0630b842708522202062c2690b262a1457d81b1050203140d382f2850309a42c98a8515f606c435c81a700de25e414042339bca08cc26b84d3077636da176c0311a85002e183800a84d3164c134801708ce316c13f86b905c20b8c29f42698b2609a454a846684d3119c13f85930d720b5c0da81b1079e1384176826904990f3e169827f1a6212041e783db09291006200891c8aeb121440c446783c6005a118c2310ea90fbe2d585a28683137434f4201864612fa0e6c20118a2073204ec36f08ce02ec1f7861f0c022fcc0ce8575072e0274250806f068115d627e834107911476405879d0b5114461ef81cb0f5a3464437450f8a8215142878856824b119c1b78ab10a4614842268bc519820674276806f07920492287c4851025143629b867718aa0d1c27ac1dd0d29132e2ba86c30e4112b61f48cc117e613846de4401926a07b449643b18b16315a164c55911e10a4626d832902450a0e0598510824714d4091850d0a163172062c0c504c6144a12cc91509be211a126c895111207b443e41d98b260a0a061c2d10185005e00b8195002e163c0ec827f18c20a9c35c82e3089e1a6a0ecc01708da176a00bc24d002e07641688259036a1474134c8d104d21f8c0f687ec84d3136c6fe4259849a005c0da8d8b0b26143c0d68400849b07642c98a950499073e23081ce849b07640da824d04fe164c3528685150209a412c89071b26231c2118217119109a60da824d04d2241c6c988ca84d3076412ccc610d7d09360ec82d10a3a07640d681b518c209fc2c986a50d0a2a042be88e7042e1afc46f41cf89b6361a00bc1cf03b2226443e81b5112a07b400b8888839f07640da8c6104fe164c352868515022a540e7887110ea108c35f8873042f15d46b48538839f076410b8593152a0a4413f81b504b20a9c6308541035a2bf40e781ed0f621dcc214824d034e01ba126c50906a613d20e7c881039e1dd210bc1d9002e21dc35286870ca2220c0da888f0bca085c44686ed0d7d085e5fb853906f20ff20ecc26903b2085c1e984851bfa1ea210bc26903b20f4c3dc887d076206d444a845f00c619fc58041d998fa1a94343855904d2085c26081d90d661ac20ecc4c103b2136c40b4217849a085c35286870b6615643384217849a085c352868707be34642ac85f10ce10936352868707be15043fc87fb09b606d4126426985920f4c44c87f1109e075c0da89331b1609a421481ad0f25100649587930b9e35da164c5590a82100435b85951602166425686a50d0e183c344853509961f5c16d82c90fcd165635b81b510ee1b0444744cb83ae33ac14d44ad8d6e1744108440198fa2004419883d08c206d43578d77035a1db2126c24d065212b426142178d6616542ac86a50d0e0b4c23784cb0d6213043d887af042e11841948401021215ba358c79f0f2e1e842308d8689971f5c3ef84610d690ede19484c283b337f410887fb08c21fe2053c0a7095a076421183b70d6213043d040a78986305c2db85bf0d4a1a1c26080a707f620fa0ecc4ad03b2076c26546b985a6319c18841cd839a134a359c6b90d65194e41386530ecd1abe3578846821f0b4c652405b813e043c02d409781a6025a361c4e10e09006e239801b02263792360c45f04211afe0a682a708d20b541b881f90906086411c46bd833a032a27acc5109e91aee5078a59041208345358a7109f625f20e7c427039d1ae626d84dd0f3d1ade46684df103d1ad62a085590d4a2c0434386b30ce2136c3cf46b38f4a137c3eb46b1925a24ac3f18d19108503ee10d80fa884b10943f046af884620f2356c3d506b51a8e57e835106c914fe274858b0a7e1422288c4e90b16152c28881208d431f4c3e687d103da1f3a288c6830a22160a34fc1d90c85056619481588d370b8417186998a7e34c234bc4e91726134429382308d2b156c40d423184621a0a349c537165d1a0e2c584e90d060a82345c4f309a11a0e5c685828a2701bc26943d390120f4a073c06b01ce00ca046c517011a01ac28980328cff1434321467986a60d3455240bf8b1613a42a580b3017d19d62c584e9017f02fc2c1466188c22352259c4db09ba20c2219c47506de379c0fc43d39236137c427433587aa0cd46c6436d874a10ca08ec33106da0f4c08e448d8966039e073848c8cbf15642ad89228caf195c26d84dd105d195e41e84df1215195639d86d90da9194e26e88248c8714dc54b463f8ab6238a31cc55b11bd12361b684d686e30dc424646359176154a09aca6b026a291228bc4d309aa023c03544f589ea282c501820b14a913d652f84f5149d129e17084a6800700e401b800284770e8c11d44bb916622b2091c5530d0e1a241ef812288030f7c32884bb0a2e100208dcc6b07fa040c08d407d88a20eac59480ca80b701f402d463181ae01da310c45f118d186e42e845d10c11576051855c8c330b6458246178ee6108c3ba461183b63592306c5571ada1a42304cd171a3a142211ac26d09f608d417b45e9841617a22c6ccbf087236ea201c79d169e07643fb41ed884607b2012c2d500490f1606c83c484a7033c12940638a16018a07ac40301e9122e2c6848a847f) (ReplayFast.packedGroup 6 0x16bc2ea8041148a2ccc5258c270362123c0cd404180260ac407c81ab17390036009852f0a5614c40728a69017202dc05889a514c2037451780df0796281452e8249001a29ac04b81871496299406282990b5e2b640608ab90626299c25380fd06ee0102062c13702d228ea04bca05006e020400980cd164628040e28b1e801b298405880b9016e0f2c52e824901ba28bc06f8a05006e017c0408013019a103c5328a45031600342e58b23026218ec5008a3b1572071407984b714cd004e062801314d60394534809714c603dc096ccf714c903de04b8a6301ee02c405c8005016e0f2c52e80df140a039453482990bd616bc2dc82250c52193c52d8aef14de13341528a66812f03dc05880b9000a02dc1e58a5d01be281409680970bd504b607b80b10172001405b83cb01be28140098a6b01ca29a44d28135026e28ec078841308220c7412a804081ef02c405c8005016e0f2c52e80df140a020402f847701ca29a406689a306ee0df41c283870706299c531831b15d2129c525812d14de0e9412580f7053216bc31e866909ca138c0c3857881ef037c502801314d602c44d2812f026a04dc51d805701ee03c4035412d86ee00140728a6906fa299c1c18a6306362ba422480b1017202dc1e58a5d01be281400989a5099a132452d8245044a08542ff85fb0bda0c8414c8a01025e04d45de80f7816a02c402b80f1083d004e5328013017603460728a69019a07943258af117a9010652e8a4d04e22c2c020401381ba28bc07280d114d100160028a65016a02dc05c80e514d229b41af8a2f093a29ac00980d1870602ee1a68a62812f08841138225149a296c02c8b128027004c53380b5016e02e40728a6906be28bc04080df140a017c0718a5d0746025c1128a5b099a29bc12581f7176e11f45b7864c812f02d405b80b901ca29a41af8a2f01be28141d180cd1b0a19ea009c0e514d202d405b80b906be28bc1d1831901ca29a41be80cd057500165368a6501ba28bc06f80e3000a025c533400581be28140718a5d000a039453483a3019a004c1e086490b5a19ec11280ba8027038c52e80df140a020403280e514d20e8c06680b9016a02c44d28377070613342648a6314b60c6c6498245002617fc2d386030bda170c646829904e20624522812f00b2292c07b841e8027089412280650426307c0dc8013149a12dc67a80d10312063452580f71489001653781f3010201940728a690746033405c80b5134a09b412583c50c96192432385ed0b5a19a4002845301be09c40c68a611496281404b8a45006e0a6453380f7012a04bc1bb8383025a298c15a8dfb038e12da138ca05140224dc5264097940a00dc52e80e514d20e8c05b837d012e32641108225140230f452d41f381c62972062c0dd145d02ee2668a5a8137125c29d81f30a76115405d8497018a0884246836f02ca0f540ac8cd3037e0fcc04d821d04e103ee051872902ca0dbc660848109aa14b429785210a4e08646ca829f097a0902062c49707ea131c22684c501460b5422a8c5f018a0ce40ea821f00da03ec2af83688673157c65883bb183103162af8367018a37f419c436785aa317c051845509d6075410f806d01f703ec1b3814d075513ae2af8cb11ae216da1ddc5570cd60eea263c4c707e90da60628dfd06d1131e262855f0c3637f43e243bb8abe0eec26144c591ce117446b43f591b2117447543f387e6371c019416582ca0fd46ca4497892e1984465449788ba1882226c81908ba2072171c2e3092d0a7e23a8dbb053e113225cc2d516550f261e483a90b1912ce1e48dba894f112c3b5449b8a86131a243c7a7090e203c6c88804890f1fbc407884c888315846bd8b00852f0a2416c82968007000c03b441f883e04b207ec533038e03f425b442580ca021c1d38af28807100c5a7886d03ae20a2044c089011e0e5a20ec4c50c0909662598258879f0f3c0f3440d884a1faa068c0d10735101e3dd87ca87df196c220423f864608fa1ebc5370ac90eee1918728872732fc6dd832306ba2fba1b6c55910450da619c87dd08b21f9219cc4570fb5073620381cc846708cc3ac81db0ec50af6065806f1ac20742127c431039a044c19c8cec82b30cdc0508728824b14dc2308158813b0b5404e8124846707743ad411186d2074207dc507072d027e239811105aa103411186eb067214b41f6824f046603ea00dc09f0035095e03786988463162c2748c570542160c0d183c8839b107424340a787aa029c0b1c16301460b5410f819f879e2c620b1c06d0a062a22053c3d5014d0486294852d0461029e01080a70232143c1ec859108ea048421084a50aa606cc343869100de189c284826d05f6144428e87f68243029c01081af03c60b1c1ec84750d46048427684eb05fd048624d8377039a10d453b8a5914d629e41b68a0e814f078c01080a7059a04840b183ef033d058e2d58162833f008417583bb0d0e095c52b8a750b560d340cf84b914e5029e1eb80210242129c05384dd0be60e4c52882bc894f0084163812105d60fbc12b843714e90fbe55281e305d619e41a88a7514b21aec3dd85488243162c62b8acf1852048212bcc11004217cc2cb8aff090a095a1e7c475014234f21d4c475014234ea134c2190e35095e430845710bd067e2868257090a03164458c1911010086062826905a6)) (q (ReplayFast.packedGroup 6 0x1eac3cc81dd0f79004e1e187f1109e075c44c40038466000a008c73d19c500361f48165095a0cec035400982ca0dbc6698dbb0866028403580e7043a0022002c3e50235000e3b6877703ae1d82000c00106ae28140098a3b000200345338a65005e26940688ab9145e18ec2dc87bf01aa0122000c003145e29a4000801101ae0012008c00d14ce299455c863b0b72000c5178001002628ec01787bf000b2d8c5024001801a299c5328001157200345338319074e33643194001802628ec522800d14ce29941d3802f000229a40028a6306fe28bc0088a05008a2e0c31b863b153216e415b8cd68023004c51d80eb001a299c1d3802f02d60d545258a6b030a2dcc06e85cc800b29140008a6914ca0014517801106962812008c00d14ce00bc0684005948a000453489a516d900061bb8013147603ac0068a6714ca0c640328087005e00141be8379145e298c625816b1496061400880d914ba08bc11b8a5b149a00040de85a0802306140098a3b01d629940068a670022175c2ec85e3084a057c121843f14da065c1af83bd14de092c1288a5d045e296a008c185002628ec0178cd6801b00441a98a69007e298c008802f008216bc6f98a0502a60032020c03f012e298a006c00d00220d4c001403f869a00460208a6d14d629940098a3b007e292c0768011145e00bc021805314c501265d88a5c8083004c0088a2f00820e3c5318a3b007e292c0768377005e29ac5b985d30c5e1d5c53240418772004c51d803f149603b40088a2f14d600bc002804114c6012405280db003e28145b9814106ea1734054843d16f901260098a3b0082298c022803f149603b40418011145e0014110804f009201445028a4d00be0134121821914b606f410985ff0b3a0c54532404f8082298c0098a3b007e292c0768011145e29ac0178b730b9a05ec16a8a4b011e004c00289a50ade013410c8a5b17122984162857b060a134c28b830f05d501060088053145d00fe038801194d6023c0098a3b005e00fc50280cf0532004452581410082000c02b8a62802300fc502802f14d6299414c85b50cb216c431685af15b2004453680131476112c001838b14c60fec18a8b83178210b419783af093500fe1ab8002802328140678a6b002628ec5028039005e00441928a688023004c51d8a05007200bc03b85af15b20d245318c0514c9000e53480d3002628ec01f802f017629ac0018a6307f62dec05885bd0022041a001c0bb14d2034c0098a3b007e02440178a65074202541bb837d14ce023c18d80b5088e129c2248ae91496102421e804f140a0104001404f8636013a05aca6914ca0e84535802f14da12745d180b4817729a40098a3b007e02ec53280c5069e298a062c3a10706025205dca69005e28145d280ba80a70d340098ccd00a60a4a038c16b145d01060098a3b01da16bc2d885e10b5a057c0028189030e29b453083b907b605740204057887a0e2a021cc0518da2dca020ca5b04a62972009c013005e010451783570a0a281452e80e50cf9010600989a516f1004e0388a6314d2010402b8a450026010a02bc05701e20312021ca6501de061402140ef94d200bc00080dd0b5e2bac3188a0481bb2b642ea833f0022047a062c13b022901c60218a6900e2291401780c514c901c6002807f00e22812062c39d17a901c60178173174a28ba021c169149501062188a6b008229a41fb802f134a0f9c2d58a650dd6044c086822b06a20ccc5028ca115321964215849d14da05cc0cb8169145e292c0688b3314ce2914047804300e2107a021c3750ed6031c1a28b41082d01061a480c514ce298c18b83f7175e05fc517804306fe0cb43158ad900810316062843114d5031606283b3069210845f883750062007c12f40c5818a05d420c40d186320e9c5e18298818b11c42b380d0805f2694002812f005e29a406e8a05018a04d40c98a6b026e28ec1ee81b7195205dc5f340e58442089c0f18a4c81bb00bc1ab8a6881a3269428040c5805e0d4c534402f94ca0e84032802f025e00140b9816b02f628ec52580ed018a2814098813700722914535819301a206dc06e8189081e29b206eca0501ae020c4d282fd0612298452e85fd0492296c1b18b1514010346017817314760314502813714d605e40bd89a516d10316572802e816b0d44502404195722992017c04114c628bc0978351140a00dc05a8a6b026e28ec062802f14ce2c7453240c5825e01045318351140a02d45358137147604d4565854f00ae03c4517803714ca2c74533808f07fe03d40478057134a01ca060cc5b060d02d602080ba812b034c6c28094808328bc1c18323077e010406080b50706034c6c28b7a8183023c1ca8714808303045028a5d145e01041c185bd0c82192c33d8bb7044a29bc52d84cd01de299a020caf1008103065178359025a29aa05ac3a5074629bc2228a6c81630e0c0f0400d95fa28ba002c00d0009025e56c804197aa2992006c00d14c603945348a65017202d405b835f145e0e0c068400d81ca29a4006801387422992006c01301ca29a405a800d008229ac2078a65148a025c06f8a0519422a642548b331496309c0d581b1091e377a04bc34f025e004c5028131147603cc2024041801a004c21080df140a010409a813705622b2c51d4041801a281400980b9016a02dc1af8a2f0532) (q (ReplayFast.packedGroup 6 0x80c0ff801d005a3124292853d015a04545d68bf4817311bc16a8c5f0b222fe404a852100da2bd417f40b788d2028c1b583310731020e23d80828167151c0f8828905b207d204ec3e508f608fc1fe409584f209a200fc1eb003d023e642801880e313bc00c40679776027200fc2d7007d006600f80190a96162c27482a10b06068c3418c2904c60ec405983d500cd007e2a582a105ce0b5c629810b01521a443138019003e22fc17b826d0a7d007e08c801f00a7108c022401f803e152c2c584e90b0611dc054868f0cce046404d8053077e127c022405389d2314c0cc8052803f046404d80710166007a038c0190a96162c274858318a6042c05486910c4e1a1c32d8071117e013c32b407189d207441ae8477012a02cc05b406b89e6044200fc0a90d0e14d433b801f068e13d431c401f8a6a19dc03583468033163c171801903620654072401985a608b42c7808f01720b8400c851f0a4e35042bf8a8909a2317c0c184d90766120c00f809903860a9a00cc0b9011e065403880c3035a0062061c2d308ea06c408d4019832a023c05c807105a608b406080190185023e0da81950b1e023c0d680cf0a96161c23b80490197026c1c08044817306540d682cb03620b4c2c7831104ee049c00b8c6508ea02e4065408f832a30ec0d881ad05c20b4c04783db08ca0d7c55180491901023e0d880bd011d033e02480ce817302e4543844f0a3e14842c183b90d15023e2278d3080330064047412798b611fa08fc58f0b0a0764232411b8b1e31846a0844f08ca1612089c0a90c69014e2c58c9100a61422086c55b1721041e17084f1171d03f605486870a6a19dc1088de081d70b7430e80ea815303f405485530aae1a94083807586c205d403a41078a8606bc2e240fd823202a605480fd00e6154c2a186a510a2003449c40fd8aae154c2a186a50b7d02a60548045024e066408585570aa6150c211874501fa0eac29f40fd924e003441f40f981d2235a054c557008a10a455a80a881ef236c21380b081d315d442e406b80d6142c28a85ba8103020407440f581022c8a079c081188903be04085c0802b020400a40ed81022bca075c0810b91039e47280b7816e238a072c46d037502de05b88df10be2324242881b11c213bc6ae832911a502de42f88df090a04cc40d4087821615341ea84750112122c24480b7019502161da86bc810700141c9866317c1020639880810d0e154c2a1872c81031b84041860f01021b440428d6500e61bea042c72703b61b32040c6070102021413387268107021c07280e70e26020c0ea86e106de183c1ef82950e4e14641008ce681cf1c4c041836f043e14146dd40878e4e1914043871881cb1c9c3038081010a1b4413384dd0d8e08a2043c0870102136c1c440dd97960112041c65b0106021c38c8bc90e3d024607d836f09fa31fa02bc1a30941006e1f683e907d6030400d8032809b037407280eb00ae136c6ae8329009a236a02bc0eb01ce039406e80a70802026c26d802101da015c2ac809081db03b40f688ae81db136c16c81e903da2212075c0e701ca136c06e800d009211cc1158da70646040c641885110220a5c40140e781ca136c010800d01ce01241158323190620aa073c0e501ba0084073890303da23f2073c02101ce150407284db11f612c401080a710d62d4435040e78136039426d80210652320c2cf890081cb008405388bd01ba029c00680e5009211cc41b880d1b4e1fe4081829681cb039406e80a701ce22ac48e8d6b0d0e183c43e86110fb1039e05388c7014e22742118d3881cb03740538917014e186445440dd8042029c141400d81ba1214434854109ba156458084c101ca011422f84570dc6216c006885e81cb026c06e84dd090a084443440dd890a011407285570d22189c073845f01ba216c053854d0216314c02740dd81ba2162073c0e509ba2bfc2ad885f01ba216406e804501ca155c23486910c4e1a3c333820508ee127c1df82350761039602284290ee2108c55a885c81bb065401040db8182079a061c2cb0185035e58b824080930b5462f85ab0a7a11cc024821b090213b40608b9b1b5e07e2060c031096a086c060408f83ce3192039c073051e035c047804881af01cc29784d108e60b5429e8b5a8183134c1a184d680e701cc2188ccc80e7153c08682d507ce14f40608c65022601ca069c5610c2a0a6c3e481d7104103462588340819f00842be40c795fa2d9c12040bb9a2a30aa05bc0b709120bfa05ac5610d26185425540b18efe1e0405487830ee213043b286a50d0e194430783df016a02c42af80bb0efa0094062c3231af100966958103004a07543c840bb8b5602d2058c78101621dc205ac7810ee21dec26d80b081531e043b8877f015212143ff876502661dea058cdfd0eb902a60ed875c814b136c22f813881430f7c0ed889280370b5400d409795f6144a038c0c700e1025622c8baa812314d418f407d885215da03bc2d500f901c606482e880d714d42204057916a24d416c8900800b194432d800480a70b9c1d5404f85422adc118404d81360842024c3e7049d01164758861008a207424288e6808b23a42a188610092011447340498aa61a1c30783df10c20a5428c88e7097e33c41918d79119501160ed87c480871dbc40281051081010626f85a4807f153c6ed402f8fe6) (ReplayFast.packedGroup 6 0xac64280128057007447188e5003213bc242881a804b042c2a6804e803b237c00088e3003a013467f881b004a238a00ec01d1036238c46f80258982217a00ec049003900860518334803b000467f801d11be026c47180a90d0e194430783df0a82156442f804511a600940e484230aba146c0b7401d91c602a4343855911be217c46481cf11a5004e3fe800d1119003e33281610945000e1cf8379062e0aea000c001001e2d1400083590026042400e800f0002000c2b5899d090e171c1204013803a003c01580210002055c009402b803a003c000851f0a46108457080218002000c2b58afd15d60904010401d801e00040a880df000615a42b580c715fa0d44167836508cd004e0a78972801f000428f853d0a460d64007841b015a03c4025400f805a00060018563002600041ee84350a120d6c135802b0799000600980030a3e158c291800f0a120d4c20d80010556050c16540018006251c4dc851f0a46000c2b1850906a6106c009801d00be275c0408000801f00f400981a3001e00740018569077a015c2c0826b16aa13341798dcb053a0bd401789471372000434089b4805f0c04009c013003a1494017803f00fd00be0018013137600744d3824712920354079853d05ea09d430585ed028a2ed403d8039132604bc05d896e802700bc07f84f9002500be2b580030a7a00bc1ee843506b60164017801d00da06d4292801d007e101a017c00f0a42147c00e803d000615a4292856b0ac6148c01782c11bb6030c0d0840f025600c435683d501120cdc198850900660ef45aa83f9099a2c640e940318006158c01e840f0342003c2b485210a7a2bec57a8b5509320dcc01880350d9e0d6c1f082f10432025a01ac0030ad6090411c821906bd00c600e853d03c6119c243806d016210344ce402f8ad6000c28f85630a4600c418882cb02aa3732009c0030761003e01e800f0116004c1f083dd07aa0214682810b020e0a0a009c00f00260fe401e800306b610d41d88d04802700f4007844b0772000c2b4856b0026090406b82ed1a2a0dd425b8da4802700f4007844b0a3e148c00981670835004e01e800f08960d7423b853d084210d421b8d050ae2006407380131082010c15740138a7a10d404d800f06ba00f423b815b089634142b880e7088619743368437003202c4479842111b20abc0828d6f112d003e01e801d08ee000c2b180cd006e003c036802f006a14241e384e100f216e43278065044200ec06781fd0026265a01dc0350126000c01e819d0ac6142413283bd06bd00d629084f909a1003e0498037019a00f40ce801d000615ac58a81e31632088401a8055001e0d4c02385e912d1003e00e803d000614942b1850906b6003c25483b1086e06c4177803f059e00c44e4403781260d242b4853d0196000c2b183490a121384066801d00da00f423b8037137e26ac4cb8247007632bc1108012806f000c1a480cd078e05ac00e806d019e07f401b803b12b1033e00e806d000627044d6899912ba091c01d8227195d033601e819d011614844a6894f074e0c64268806f019a0f844a882bb06fa0de449d894b069a05c449e40cb85da2c541cb86ce808f000c02389c480b3016417681e301962c62049c52109ad02061d7841c80bf27b44b8813f1399007600e83e1007a0ed4290805f04e6025a02fc197007900c6248804d05bd007601e8477000615ac2b1853d0a122d342708b4b0c12314411c801d0062004c4a0899b131a265c529898b131e017c1d08245055a0aa44ba899303160e6c0778af106ee0cf45ea8994802714f424380190025015e2c0826b00ad01fe16389c8802734dc0094065800601944de85e91351019600183c7012617a44d681df135d00f601e851f0a460d4c20a403d807a251c01e80e1127e01fc4a9894d00ca25444aa83a3019e0524040894b17aa2bc416582ab055a03b44a4408180fe00f41a68952807b01fc00185630a120f1c67480e301ca000c28f8523082a0d3404089cd139626e418a803d027a0834105898f169a0002040c00305960aac15680f513c226f44f389d913520e84124818f0416020207ac003007a04444f789bf13b626ac1d1818f0492082c07a4111807a017c00183a117aa0c54578813d01e603b44e3820b136503ce00189a7041626ea076c003031e03cc07682491341039600183c713ea27dc4e889eb075a0d3416589e305560ab45c189dd135e2bc407940e38a3e148c21b84148127000c4e1894501262702070c11719d1033e00183c701b22512065c0a30d9d01fe2108ba680db01b403f89410416262203fc20d040d01b60018945131a08244d04047821225aa017c02f1296011c4a0402f807a00ec4ca402d86b2052c05640038006038428f852306b2106c03f80ad028e2c42010c48712cd000e001806d01c614846ec8284800701b401680cb000600b428f852500420c0c15c402180da09ec624400383c614f41658947131e0004243802f0006082401087df0b121ed2065c1ad019600b4036826d0a0a14f40f182c71b7e00044e8898f086e121c017803b0412100c693801904761aac00940cb8a46030e21b8dc4805b00b4626825b040610d421b842100da14f4061801909f6032c15682b3081e263c4eb89c913aa15cc00940cb99d211dc29e80ca818701b42438d570616263a016c25b00da)))) (q (q (ReplayFast.packedGroup 6 0x16ac00780a90d1e199c3448535000e004c03a8045021a19541e9800b0ca610a4604400b800604bc00d4007801e000c16480a90d0e001429a822300ea011400386770ca610a4005400f803216ac03880588017000c40f860d1181001e0018598800b1f1c001c0030092001a001c0070062000c0258006800702a434383df0006075400b8005001600bc45e800500060754054868707be002c017801911a2000c005809b0a8202a434383df03aa00bc34886270d1e199c3078005008a108c008885b052a24a4387828d05160cac19380150c9e003a005c0a90d0e000c0ea80328007001c0258019013600140018211001637f43f182910fb1002e00c824c8007001400184db00161f0442d800708a202a4343860f0142076c1918295050e069425c810100de120402d808c8007006400280a90d1214d4009802311a214d40548689002e008c34886270d1e199c3438005118e216c3e08045117a0c345fb80a10022000a005c019000a02a434786670d0e194434485350052004c0108023001631ac0128105016100a6003800505aa015400b82cf013611440148291006a140c16a82410472026457e8a0104c207e201ac09b0ebe24443d74029802e0b3c00c8007000a0b5446a8503048208e457e8c5114021f8c3ae807d0fa9008600c80130cbe0082012c87d18120112010c01901521a3c3338687000a23541eb890f0016302200bc005002e164c00382d1000a008401284db006a015c014403581521a1c0ea80210067009403183d711a9009600288c680430754003800501521a1c010832905a200ac22a8025003221f42c9827f05a202a43428a8100aa06d40d68013008a0a0410b4025800a24440d6877a80430f7c49484bf098612c426d8878800b007400385ab000a029c054868705aa11d464080a30d22189c32d80b1004200cc6618103020a06040ad8191004a1c6c06b8219079212cc0b2835d01720374009402584da00dc0124033800e16ac00280210a8202c416a8475190207540ed84e70f8615540098159016e086c0b280328043001405380a90d0e001c05885ab00320b5423a8c810ca2236c07b810518d6004c0ac80b706de00841f9402585f622fa010c21b01550016003804b000e0b5405380a90d0e0114012857118be008442e800500ce004a010c021000d00960228007014e02a434380250026001401a8021111100d60998006804b04cc1b780a319a600f416a86f709fa03ea002c45708460012003c00708ce00362c9800985a611d401a4007804a0024003800d01160db402283d7102d009602c8009800e003402680a90d22189c004805f1046009440a405f98a61b6a004c007009a022c32d865107aa16ac054868f0cce11d4044800d008a2064211809d0012004a003c04d000e07bc043854d00bd001e0268061086a0f6408e83dd07520ffc0d7859108de12940d9808505de01bc1678de309ee25f40034061809a02a43488627011601840e58069035206cc17d826d0da601bc27b404d81160134053808100c2072c2cb81130d22189c17c806881171a1c35380a9009a06bc1ee846f0b22029c04088bb00ea022c21084af1ad611dc2e2859b1565022e0548dac810b16440d481b305fe375c15e4081803207bc34b812108d60ee46498c7480d3023c030848510290186030885b085e0c8c6ae886480c3018442d806911120ca4230812280d3084423080e880c313743fa40538852128c64382fb18120364124838100c2063c23c80ea8007000c29c402f89b60eda00dc5ab0a6a004c00d802f035e1e2432982da805f006c009855b086216ac29a85f50b4a09640178652803711cc21885ab003603040e6402f802616ac354865d0dfe027c1f185290a5a132c02f83d28053006400980a90d1214d416d80fd08b621fc22c8ac50fa900760d68029035e013421b8ab5003200bc29388bb05be014c00e88bf11fe21b445285e71b520a24151847700d1014e01481af009a2ad400c81ad05be014a017c02f035a00a40d7804d156a00640d581a505d60b7c57d8097087608640f182c7003a100c52b402f805206bc55a81ad017a06ac06481f9009a004c017801905be0072029c013003a00be00c88bf005e23fc13e8904803b013400c82f90c4a1a2400e8b05097500a60d68ab5015204a4348862700a6022c0408421084622fc17c82fb05ae235c13680e91b8a337401480c90aa100a60d281af156a04a40458081035a108c45f80a90d22189c0d5805305f609b417c88d705ae10842a7841b19ba3144014808503f61252045c1af0089020655a81af01360e0423b81291a35014e0548689035e2ad400c809b0a6a15b416a817902da014c006836d0b4a021402280f901521a3c33386870ca20202042c045084603a2029c0a90d12006404d85350592169446b805301521a3c33386870ca20114040c4a307020efc23b8bdd002611ec1fe8abd07a501fe02a82d5015e0e3203dc59300d901de2f7821900ed01e6169802a80db0b5402a400180022a1a032c001021d017e000867480b3000405f40578002118a02ac0011949012e0008cfe808f00045fc404380022e6a01ec001151100ee0008dc280730004283403780020c2201ac0010add00c60008cff009900be2a08545114d00b62748ce4805700045f3401d97d60f42009c8df003a238c472801909de) (q (ReplayFast.packedGroup 5 0x2c24007402980e60062012c4750006009426d801a804b11540028035000614dc34e866f007e008c6af800e80430ca400fc5370169004e02b8002800f00c400280110006137426d8009004a012c04a803d0146001c02287250026007c2af8031010610ec3bc401f80920082002c119007e001400184b1003e0fdc04d802d0052014a016c119003e0fdc04d805d00aa001401b810b0a9a162c02684e918a6013c016801303a2188c23b83e506ba0fba00fc037000a000c02c84dd0b56007a02cc005007200fc00280290232000c01b84b10c8616ac04d4037800a0162014c0030a2a008c00c80431ae9001608c858b007a13bc0368003006e017c46a8021000a00a202fc58b00da00dc01e8003007e049400d405d805e065402a4005814a001202dc289002d015602d813300a9016e2a58c5309d2015401682a103460f541d8825d185201ac08f40558036000c02a800f00af076c01140558006136c01f8c730046000c0078611002d014e01c864280a3136c001402b836200ac10c81a718c2095a015c2d10056318413f823d04720144029807b01b5014e02883911a2a06fa001c00311dd0136001807e8087000c1f840418006034a01fc00311e500e60018486806f000c31f40358006124a019c003092100c600186f2805f000c462402980062432012c00310f5008e00188668043000c443401f8006210200ec00311ed006e00188ce8033000c41040178006228a00ac00311b10046001889a801f000c3e4400980062012002c7e10007001416a800318c209fc2c9800900ca030424a82190362069c12b4003800a0b5400184750146317c00381630072090458c8d1500b9002e051803d08ea0b5427f84fd0086067a003c0a3007a0b540484003800a0b540038013001600440228c5f000617d40078d4705be0a74460800f02261a44313868f0cce177c2a0800305922c0400288cd00a61dfc04f88d708462fdc1bd85388023012c002400b800a001c0098003001e24e444c8543009224ac2aa801d0f25001e001800f11e2001416a8c5f0096000c2a088ed10c601146b586870c1e002c23b8049000e235c0ea84231a9e1774399877e8017000c4768d6b0d0e183c007800508d2218c16a8c5f199234dc16b82df09c212040058295050e0dc40a6803f0756314424a400b800a0754003c2d500aa11a41b8814d075601da002c00311da001c0058005000635ac34382e510c5001e0038003113d002e001881e800f000c003847500f202a434886270d1a17e4343860f000a218c40f88c11b36367c137820f050e007a003c00f00060b2400380a90d1214d4466881f0ba20102003c47300f2) (ReplayFast.packedGroup 3 0x640ee8017052a19cc60640018b22000200bc6270059002e01780150046002c062801b0652000a005c3231a6a001c00580390006078c1948045035e02c4167810514720094023817d004e006a005c019000a00d40e080b108ba19dc2fb803918161bf400b8287001e09bc54682d7057e07ac1074007800e014400d4007800a0074018800b005600fc017800f002e02cc00340318006137400c400b8006137400c803100760f540058dbb075232fc240843880630f5425a8dbb079e133c27340298092078c0148049156a001463e82cd00660bac01c8a56805311cc001802909ba0f9c63e802303ba102c312802f005b))) (q (ReplayFast.packedGroup 2 0x4c04d800b002200242ac800301a200fa005c00b000200ac01c400b800200344c88013013600040158007003600540058018802706d4000400b8006010c01040018046000404d800b000e001401a800f0006004c00f40018046000c00580170c2619bc0128001196e006200bc02f0006002c00380250002) (q (ReplayFast.packedGroup 1 0x4161805b000a00d404d8d350056001c2d28aad00720a52004c023000a000401580350026026c69a80070081000e000802b03c600040158005001e) (ReplayFast.packedGroup 0 0x5200540118009020a02c401180130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19408 : (runProg 6 (evenMask 217) (s19408,get4 s19408 0) p19408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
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
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5202 u90 90) u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z6796 u28 28),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z2161,Z3522⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5375 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u120 Z1224 120),(R u107 Z2428 107),Z3835⟩,⟨⟨Z436,(R Z5633 u115 115),Z436,Z436⟩,(R u80 Z1638 80),(R u120 (R u116 Z2921 116) 120),Z4330⟩,⟨⟨(R u78 Z703 78),Z6214,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1936,Z3257,(R (R (R Z4824 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5233 u29 29) u93 93) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6893,Z1076,Z1076⟩,Z2242,Z3614⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5426 u29 29) u93 93) u115 115),(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1363 u28 28),(R (R Z2477 u16 16) u64 64),Z3879⟩,⟨⟨(R Z518 u43 43),(R Z5762 u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,(R u65 Z1703 65),(R u121 Z2951 121),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u71 Z749 71),Z6406,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1984 7),Z3323,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5275 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u118 118),(R Z7133 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2316,Z3665⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5515 u29 29) u93 93) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1393,Z2585,(R Z4030 u115 115)⟩,⟨⟨(R u80 Z577 80),Z5974,(R u80 Z577 80),(R u80 Z577 80)⟩,(R Z1788 u36 36),(R u57 Z3019 57),Z4558⟩,⟨⟨(R u65 Z840 65),Z6510,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2052 u36 36),Z3382,(R (R (R Z5104 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z7588 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2365 62),Z3756⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5561 u29 29) u93 93) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1588,Z2825,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u78 Z626 78),Z6086,(R u78 Z626 78),(R u78 Z626 78)⟩,Z1876,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4762 u84 84) u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6602 u99 99),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u120 (R u100 Z2075 100) 120),Z3441,(R (R Z5155 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5208 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z6829 u28 28),Z973,Z973⟩,Z2185,Z3545⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5381 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u57 Z1239 57),Z2435,Z3860⟩,⟨⟨(R Z466 u14 14),Z5710,(R Z466 u14 14),(R Z466 u14 14)⟩,(R u80 Z1646 80),(R u120 (R Z2928 u118 118) 120),(R Z4362 u124 124)⟩,⟨⟨(R u7 Z720 7),Z6350,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1949,(R Z3261 u125 125),(R Z4853 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5241 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),Z6897,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2261,Z3620⟩,⟨⟨(R u7 Z304 7),Z5457,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1372,(R u80 Z2487 80),Z3883⟩,⟨⟨(R u107 Z529 107),(R (R Z5777 u114 114) u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1729,(R u121 Z2956 121),(R (R (R Z4400 u29 29) u93 93) u114 114)⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z6418,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,(R u7 Z1992 7),Z3337,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5296 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z7253 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2332,Z3690⟩,⟨⟨(R u71 Z332 71),(R (R Z5534 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1443 u90 90) u124 124),(R u117 Z2757 117),(R Z4131 u84 84)⟩,⟨⟨Z582,Z5994,Z582,Z582⟩,(R u116 (R u100 Z1856 100) 116),(R u57 Z3031 57),Z4586⟩,⟨⟨(R u65 Z849 65),(R Z6534 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z2057 100),Z3388,(R (R (R (R Z5113 u29 29) u84 84) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z7592 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u78 Z2384 78) 126),Z3763⟩,⟨⟨Z387,(R (R (R Z5567 u29 29) u93 93) u115 115),Z387,Z387⟩,(R Z1600 u93 93),(R u120 (R u117 Z2853 117) 120),(R Z4282 u90 90)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z6118,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R u117 Z1900 117),(R u126 Z3205 126),Z4774⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6626,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u121 Z2115 121),Z3447,(R (R Z5172 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5217 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z6884,Z1023,Z1023⟩,(R u107 Z2228 107),Z3566⟩,⟨⟨Z247,(R (R Z5398 u90 90) u115 115),Z247,Z247⟩,(R u121 Z1277 121),(R u107 Z2440 107),Z3864⟩,⟨⟨(R u78 Z479 78),Z5725,(R u78 Z479 78),(R u78 Z479 78)⟩,Z1654,(R u57 Z2941 57),(R (R Z4378 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6363 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1959,(R u126 (R u120 Z3304 120) 126),(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5261,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R Z6995 u28 28),Z1107,Z1107⟩,(R u107 (R u100 Z2270 100) 107),Z3642⟩,⟨⟨(R u71 Z318 71),Z5472,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1379,(R u57 Z2509 57),Z3990⟩,⟨⟨Z548,(R (R Z5838 u114 114) u115 115),Z548,Z548⟩,(R u100 Z1739 100),(R u121 Z2963 121),(R (R (R Z4415 u29 29) u93 93) u124 124)⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z6434,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,(R u7 Z1997 7),Z3352,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5306 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z7512 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2345 u125 125),Z3708⟩,⟨⟨(R u7 Z337 7),(R (R Z5541 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u126 Z1541 126),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u80 Z589 80),Z6010,(R u80 Z589 80),(R u80 Z589 80)⟩,(R u116 (R u100 Z1860 100) 116),(R (R Z3092 u52 52) u64 64),(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R u65 Z856 65),(R Z6550 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u120 Z2064 120),Z3415,(R Z5120 u84 84)⟩⟩,⟨⟨⟨Z155,(R Z5363 u90 90),Z155,Z155⟩,⟨Z1203,(R Z7693 u28 28),Z1203,Z1203⟩,(R u126 Z2391 126),Z3782⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5576 u29 29) u93 93) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1604,(R u120 Z2860 120),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u78 Z683 78),(R Z6142 u99 99),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u117 Z1911 117),Z3211,(R (R (R Z4785 u29 29) u90 90) u93 93)⟩,⟨⟨Z926,Z6654,Z926,Z926⟩,(R u121 (R u107 Z2125 107) 121),Z3503,(R (R Z5182 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5225 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),Z6889,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u107 Z2238 107),Z3579⟩,⟨⟨(R u78 Z287 78),(R (R Z5407 u90 90) u114 114),(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1312 u28 28),Z2451,Z3874⟩,⟨⟨Z496,(R (R Z5741 u114 114) u124 124),Z496,Z496⟩,(R u1 Z1672 1),(R u57 Z2946 57),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u71 Z742 71),Z6378,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1975 u118 118),Z3318,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5269,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),(R Z7085 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u100 Z2279 100),Z3649⟩,⟨⟨(R u71 Z322 71),(R Z5498 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1389,Z2579,Z4010⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5856 u114 114) u115 115),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,(R u100 Z1753 100),(R u62 (R u57 Z2971 57) 62),Z4430⟩,⟨⟨Z811,(R Z6494 u28 28),Z811,Z811⟩,(R u71 Z2018 71),Z3359,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R Z7527 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2354 62),Z3729⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5549 u29 29) u93 93) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1560,(R (R u117 Z2771 117) u125 125),(R Z4232 u114 114)⟩,⟨⟨Z596,Z6046,Z596,Z596⟩,(R u116 (R u100 Z1864 100) 116),(R u62 (R u57 Z3125 57) 62),(R Z4751 u84 84)⟩,⟨⟨Z877,Z6570,Z877,Z877⟩,(R u120 Z2070 120),Z3425,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5368 u90 90) u115 115),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u120 Z1212 120),(R Z7765 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2403,Z3823⟩,⟨⟨(R u65 Z427 65),(R Z5611 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u120 (R u116 Z2910 116) 120),(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z6190,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z1925,(R Z3234 u64 64),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨Z943,Z6706,Z943,Z943⟩,Z2140,Z3512,(R Z5197 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5203 u90 90) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u115 115),Z6802,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2171,Z3524⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5376 u90 90) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u120 Z1228 120),Z2430,Z3854⟩,⟨⟨Z440,Z5637,Z440,Z440⟩,(R u80 Z1640 80),(R u120 (R u116 Z2922 116) 120),Z4338⟩,⟨⟨Z705,Z6218,Z705,Z705⟩,Z1937,(R Z3258 u125 125),(R (R Z4825 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5234 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z6894 u99 99),Z1077,Z1077⟩,Z2254,Z3615⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5429 u29 29) u93 93) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1364 u28 28),(R (R Z2480 u16 16) u64 64),Z3880⟩,⟨⟨(R Z519 u43 43),Z5767,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1712,(R u121 Z2952 121),(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z6409 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1986 7),Z3326,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5276,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z7158,Z1129,Z1129⟩,Z2319,Z3670⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5516 u29 29) u93 93) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1426,(R Z2586 u52 52),(R Z4042 u124 124)⟩,⟨⟨(R u80 Z578 80),Z5978,(R u80 Z578 80),(R u80 Z578 80)⟩,(R (R Z1789 u36 36) u43 43),(R u57 Z3020 57),(R Z4566 u114 114)⟩,⟨⟨(R u65 Z843 65),Z6514,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2053 u36 36) u56 56),Z3384,(R (R (R Z5105 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5334 u29 29) u90 90) u93 93) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z7589 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2377 126),Z3759⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5564 u29 29) u93 93) u124 124),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1589,(R (R Z2848 u53 53) u56 56),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩,⟨⟨(R u78 Z629 78),Z6102,(R u78 Z629 78),(R u78 Z629 78)⟩,(R Z1894 u53 53),(R u126 Z3200 126),(R Z4768 u90 90)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6610,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2083,Z3443,(R Z5156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5209,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,Z6835,Z976,Z976⟩,Z2187,Z3547⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5390 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u57 Z1244 57),Z2437,Z3861⟩,⟨⟨(R u78 Z467 78),(R Z5711 u114 114),(R u78 Z467 78),(R u78 Z467 78)⟩,(R u80 Z1649 80),(R u57 Z2938 57),Z4366⟩,⟨⟨(R u7 Z722 7),Z6354,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1951,(R u126 (R u120 Z3292 120) 126),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5242 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z6898,Z1103,Z1103⟩,(R (R Z2264 u36 36) u43 43),Z3632⟩,⟨⟨(R u7 Z308 7),Z5463,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1373,(R u80 Z2489 80),Z3886⟩,⟨⟨(R u107 Z535 107),(R Z5778 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1732,(R u121 Z2957 121),(R (R (R Z4402 u29 29) u93 93) u115 115)⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z6422 u99 99),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,(R u7 Z1993 7),Z3339,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5297,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z7322 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2336,Z3691⟩,⟨⟨(R u71 Z333 71),(R (R Z5535 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R Z1444 u84 84) u90 90) u124 124),(R u117 Z2758 117),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 Z583 80),Z5998,(R u80 Z583 80),(R u80 Z583 80)⟩,(R u100 Z1857 100),(R u121 (R u107 Z3056 107) 121),(R Z4626 u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z6538 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u120 Z2059 120),Z3390,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5342 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R Z7593 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2386 126),Z3776⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5570 u29 29) u93 93) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1601 u93 93),(R u120 (R u117 Z2854 117) 120),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z6126,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,Z1902,(R u126 Z3206 126),Z4777⟩,⟨⟨Z917,(R Z6634 u99 99),Z917,Z917⟩,(R u121 Z2117 121),Z3489,(R (R Z5176 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5221,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),Z6885,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u107 Z2234 107),Z3568⟩,⟨⟨(R Z268 u14 14),(R (R Z5401 u90 90) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1296,Z2441,Z3866⟩,⟨⟨(R u78 Z484 78),(R Z5726 u114 114),(R u78 Z484 78),(R u78 Z484 78)⟩,Z1659,(R u57 Z2942 57),(R (R Z4379 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6366,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R Z1971 u118 118),(R u126 (R u120 Z3305 120) 126),(R Z4893 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5262 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z7017 u99 99),Z1108,Z1108⟩,(R u107 Z2272 107),Z3644⟩,⟨⟨(R u71 Z319 71),(R Z5488 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1384,(R u121 (R u117 Z2550 117) 121),(R (R Z3994 u29 29) u93 93)⟩,⟨⟨Z550,(R Z5842 u114 114),Z550,Z550⟩,(R u100 Z1740 100),(R (R u121 Z2964 121) u125 125),(R (R (R Z4416 u29 29) u93 93) u124 124)⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z6438,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,(R u71 Z2007 71),Z3353,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5312 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z7517,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2346 u125 125),Z3710⟩,⟨⟨(R u7 Z338 7),(R (R Z5543 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u126 (R u78 Z1542 78) 126),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u80 Z590 80),Z6014,(R u80 Z590 80),(R u80 Z590 80)⟩,(R u116 (R u100 Z1861 100) 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z859,(R Z6554 u28 28),Z859,Z859⟩,(R u100 Z2067 100),Z3420,(R (R Z5121 u84 84) u114 114)⟩⟩,⟨⟨⟨Z158,(R Z5365 u90 90),Z158,Z158⟩,⟨(R Z1205 u56 56),(R Z7733 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u126 (R u78 Z2393 78) 126),Z3783⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1605 u93 93),(R u117 Z2865 117),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z6154,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,(R u117 Z1914 117),Z3231,(R Z4789 u90 90)⟩,⟨⟨Z935,Z6670,Z935,Z935⟩,(R u121 Z2126 121),Z3505,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5227 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z6890,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u107 (R Z2239 u99 99) 107),Z3610⟩,⟨⟨(R u78 Z288 78),(R (R Z5417 u90 90) u124 124),(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1314 u28 28) u30 30),Z2454,Z3875⟩,⟨⟨Z499,(R Z5742 u114 114),Z499,Z499⟩,(R u65 Z1692 65),(R u57 Z2947 57),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u71 Z745 71),Z6382,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1976 u118 118),Z3319,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),(R Z7097 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u100 Z2283 100),Z3651⟩,⟨⟨(R u71 Z324 71),(R Z5502 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1390,(R Z2581 u52 52),Z4018⟩,⟨⟨(R u80 Z573 80),Z5954,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1756,(R u62 (R u57 Z2972 57) 62),(R Z4532 u114 114)⟩,⟨⟨(R u1 Z814 1),Z6498,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),Z3373,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5329 u29 29) u90 90) u93 93),Z87,Z87⟩,⟨(R u71 Z1161 71),(R Z7568 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2356 62),Z3735⟩,⟨⟨(R u71 Z361 71),(R (R Z5550 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1574 u29 29),(R u62 Z2789 62),Z4252⟩,⟨⟨Z599,(R Z6062 u28 28),Z599,Z599⟩,(R u100 (R Z1866 u99 99) 100),(R u62 (R u57 Z3130 57) 62),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z879,(R Z6574 u99 99),Z879,Z879⟩,(R u120 Z2072 120),Z3427,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5371 u90 90) u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,(R u120 Z1217 120),Z2404,Z3824⟩,⟨⟨(R u65 Z428 65),(R Z5612 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u120 (R u116 Z2911 116) 120),(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z6194 u28 28),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z1927,Z3247,(R (R Z4815 u29 29) u93 93)⟩,⟨⟨Z954,Z6713,Z954,Z954⟩,Z2151,Z3517,(R Z5198 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5206 u90 90) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u115 115),(R Z6808 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2177,Z3525⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5377 u90 90) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1229 u84 84),(R u107 Z2432 107),Z3858⟩,⟨⟨Z456,(R Z5642 u114 114),Z456,Z456⟩,(R u80 Z1642 80),(R u120 (R u116 Z2923 116) 120),(R Z4346 u114 114)⟩,⟨⟨(R u7 Z716 7),Z6230,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1939,(R Z3259 u125 125),Z4849⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5237,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z6895,Z1079,Z1079⟩,Z2255,Z3616⟩,⟨⟨Z296,(R Z5437 u114 114),Z296,Z296⟩,Z1369,Z2481,Z3881⟩,⟨⟨Z522,(R Z5768 u114 114),Z522,Z522⟩,Z1718,(R u121 Z2953 121),(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z6410 u28 28),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,(R u7 Z1987 7),Z3327,(R (R Z5067 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5285,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z7217 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2320,Z3672⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5519 u29 29) u93 93) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1441 u84 84) u90 90),Z2632,Z4046⟩,⟨⟨(R u80 Z579 80),Z5986,(R u80 Z579 80),(R u80 Z579 80)⟩,(R (R Z1790 u36 36) u43 43),(R u57 Z3022 57),(R Z4572 u115 115)⟩,⟨⟨(R u65 Z845 65),Z6518,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2055 u36 36) u56 56),Z3385,(R (R (R Z5108 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5335 u29 29) u90 90) u93 93) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z7590 u28 28) u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2380 126),Z3760⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5565 u29 29) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1597,(R (R Z2849 u53 53) u56 56),(R Z4270 u90 90)⟩,⟨⟨(R u78 Z632 78),Z6106,(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1897 u53 53),(R u126 Z3202 126),(R (R Z4770 u29 29) u93 93)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6614,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u57 Z2089 57),Z3445,(R Z5165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5211,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,(R Z6839 u28 28),Z982,Z982⟩,Z2188,Z3550⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5391 u90 90) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u57 Z1245 57),(R u107 Z2438 107),Z3862⟩,⟨⟨(R u78 Z473 78),(R Z5715 u124 124),(R u78 Z473 78),(R u78 Z473 78)⟩,Z1650,(R u57 Z2939 57),(R (R Z4370 u29 29) u93 93)⟩,⟨⟨(R u7 Z723 7),Z6358,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1955,(R u126 Z3293 126),(R Z4862 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5245 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z6900,Z1104,Z1104⟩,(R (R Z2266 u36 36) u43 43),Z3633⟩,⟨⟨(R u7 Z314 7),(R Z5467 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1375,(R u80 Z2499 80),(R Z3903 u84 84)⟩,⟨⟨Z540,(R Z5782 u115 115),Z540,Z540⟩,(R Z1734 u36 36),(R u121 Z2961 121),(R (R (R Z4403 u29 29) u93 93) u115 115)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z6426,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,(R u7 Z1995 7),Z3341,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5301 u114 114) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R Z7491 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2342 u125 125),Z3694⟩,⟨⟨Z334,(R (R (R Z5536 u29 29) u93 93) u114 114),Z334,Z334⟩,(R (R Z1445 u84 84) u124 124),(R u117 Z2761 117),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 Z584 80),(R Z6002 u99 99),(R u80 Z584 80),(R u80 Z584 80)⟩,(R u116 (R u100 Z1858 100) 116),(R u121 Z3057 121),(R Z4642 u124 124)⟩,⟨⟨(R u65 Z853 65),(R (R Z6542 u28 28) u99 99),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u100 Z2061 100),Z3412,(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5346 u90 90) u114 114),Z141,Z141⟩,⟨Z1182,(R Z7594 u28 28),Z1182,Z1182⟩,(R u126 Z2388 126),Z3778⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1602 u93 93),(R u120 (R u117 Z2855 117) 120),(R (R Z4292 u90 90) u114 114)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z6130 u28 28),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R u117 Z1903 117),(R u126 Z3209 126),(R Z4778 u114 114)⟩,⟨⟨Z919,(R Z6638 u99 99),Z919,Z919⟩,(R u121 Z2119 121),Z3498,(R Z5177 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5222 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1047 u29 29) u53 53),Z6887,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,(R u107 (R Z2236 u99 99) 107),Z3570⟩,⟨⟨(R Z269 u14 14),(R Z5402 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,(R (R Z1310 u28 28) u30 30),(R u107 Z2444 107),Z3868⟩,⟨⟨(R Z490 u90 90),(R Z5732 u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u1 Z1663 1),(R u57 Z2944 57),(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6370,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R Z1973 u118 118),(R u126 Z3306 126),(R Z4897 u115 115)⟩⟩,⟨⟨⟨Z35,(R Z5266 u124 124),Z35,Z35⟩,⟨Z1113,(R Z7043 u28 28),Z1113,Z1113⟩,(R u107 (R u100 Z2273 100) 107),Z3645⟩,⟨⟨(R u71 Z320 71),(R Z5489 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1386,(R u121 (R u117 Z2551 117) 121),Z3998⟩,⟨⟨Z555,(R Z5846 u115 115),Z555,Z555⟩,(R u100 Z1749 100),(R u62 (R u57 Z2966 57) 62),(R (R Z4418 u29 29) u93 93)⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z6454 u28 28),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,(R u71 Z2012 71),Z3355,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5321 u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),Z7518,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2348,Z3713⟩,⟨⟨(R u7 Z340 7),(R (R Z5544 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 (R u78 Z1546 78) 126),(R (R (R u117 Z2769 117) u118 118) u125 125),Z4212⟩,⟨⟨(R u80 Z591 80),Z6018,(R u80 Z591 80),(R u80 Z591 80)⟩,(R u100 Z1862 100),(R (R Z3094 u28 28) u64 64),(R Z4706 u115 115)⟩,⟨⟨Z864,(R Z6558 u28 28),Z864,Z864⟩,(R u120 (R u100 Z2068 100) 120),Z3422,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5366 u90 90),Z162,Z162⟩,⟨(R Z1207 u56 56),(R Z7737 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u126 (R u78 Z2394 78) 126),Z3789⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5580 u29 29) u93 93) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1606,(R u117 Z2866 117),(R Z4310 u90 90)⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z6178,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,Z1919,(R Z3232 u64 64),(R Z4792 u90 90)⟩,⟨⟨Z938,Z6674,Z938,Z938⟩,(R u121 Z2128 121),Z3506,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5228 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R Z6891 u28 28),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u107 (R Z2240 u99 99) 107),Z3611⟩,⟨⟨Z289,(R (R Z5420 u29 29) u93 93),Z289,Z289⟩,Z1341,Z2459,Z3876⟩,⟨⟨Z514,(R Z5746 u115 115),Z514,Z514⟩,(R u65 Z1694 65),(R u57 Z2948 57),(R (R Z4390 u29 29) u93 93)⟩,⟨⟨(R u71 Z746 71),Z6386,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1977,Z3321,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5271 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u118 118),(R (R Z7130 u28 28) u99 99),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2295,Z3661⟩,⟨⟨(R u71 Z326 71),(R (R Z5510 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1391,(R Z2582 u52 52),Z4022⟩,⟨⟨Z574,Z5958,Z574,Z574⟩,(R Z1763 u114 114),(R u126 (R u121 Z2997 121) 126),(R Z4534 u115 115)⟩,⟨⟨(R u1 Z817 1),Z6502,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2023 71),Z3375,(R (R Z5096 u84 84) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5330 u29 29) u90 90) u93 93),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z7578 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2360 62),Z3737⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5559 u29 29) u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R Z1579 u29 29),(R u62 Z2790 62),(R Z4254 u90 90)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z6078,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,Z1871,(R u62 Z3181 62),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨Z882,Z6582,Z882,Z882⟩,(R u120 (R u100 Z2073 100) 120),Z3428,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5372 u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1222,Z2411,Z3825⟩,⟨⟨(R u65 Z430 65),Z5616,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u80 Z1635 80),(R u120 Z2912 120),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u78 Z695 78),Z6202,(R u78 Z695 78),(R u78 Z695 78)⟩,Z1928,Z3254,(R (R Z4816 u29 29) u93 93)⟩,⟨⟨(R Z964 u84 84),(R Z6738 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2157,Z3519,(R Z5200 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5207 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,Z6814,Z971,Z971⟩,Z2183,Z3528⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5380 u90 90) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1235,(R u107 Z2433 107),Z3859⟩,⟨⟨(R Z462 u14 14),Z5709,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1643,(R u120 Z2924 120),(R Z4350 u115 115)⟩,⟨⟨(R u7 Z719 7),(R Z6254 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1940,(R Z3260 u125 125),Z4852⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z6896,Z1088,Z1088⟩,Z2258,Z3619⟩,⟨⟨(R u7 Z302 7),Z5442,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1370,Z2485,Z3882⟩,⟨⟨(R u107 Z523 107),(R (R Z5774 u114 114) u115 115),(R u107 Z523 107),(R u107 Z523 107)⟩,Z1720,(R u121 Z2955 121),(R (R (R Z4399 u29 29) u93 93) u114 114)⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z6414,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,(R u7 Z1990 7),Z3328,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5292 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z7248 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2323,Z3689⟩,⟨⟨(R u71 Z331 71),(R (R Z5532 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z2635 u52 52),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z580,(R Z5990 u28 28),Z580,Z580⟩,(R Z1791 u43 43),(R u57 Z3029 57),(R Z4582 u124 124)⟩,⟨⟨(R u65 Z847 65),Z6522,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2056 u36 36) u56 56),Z3386,(R (R (R (R Z5109 u29 29) u84 84) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5338 u29 29) u90 90) u93 93) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R Z7591 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2382 126),Z3762⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5566 u29 29) u93 93) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1598,(R Z2850 u56 56),(R Z4274 u90 90)⟩,⟨⟨(R Z651 u93 93),Z6114,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1899,(R u126 Z3203 126),Z4773⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6618,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u121 (R u107 Z2112 107) 121),Z3446,(R (R Z5166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5216 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z6844 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u107 Z2222 107),Z3564⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5397 u90 90) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z1276 121),(R u107 Z2439 107),Z3863⟩,⟨⟨(R u78 Z477 78),Z5716,(R u78 Z477 78),(R u78 Z477 78)⟩,(R u80 Z1652 80),(R u57 Z2940 57),(R (R Z4377 u29 29) u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z6362 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1957,(R u126 Z3294 126),(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5258,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z6961 u28 28),Z1105,Z1105⟩,(R u107 Z2269 107),Z3641⟩,⟨⟨(R u7 Z317 7),(R Z5468 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1376,Z2501,(R Z3986 u90 90)⟩,⟨⟨Z546,(R Z5817 u114 114),Z546,Z546⟩,(R Z1736 u36 36),(R u121 Z2962 121),(R (R (R Z4414 u29 29) u93 93) u124 124)⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z6430,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,(R u7 Z1996 7),Z3351,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5302 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z7497,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2344 u125 125),Z3696⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5540 u29 29) u93 93) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1446 u84 84) u90 90) u124 124),(R u117 Z2764 117),(R Z4151 u84 84)⟩,⟨⟨Z586,Z6006,Z586,Z586⟩,(R u100 Z1859 100),(R u121 (R u107 Z3060 107) 121),Z4670⟩,⟨⟨(R u65 Z854 65),(R Z6546 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u120 (R u100 Z2062 100) 120),Z3413,(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z153,(R (R Z5347 u90 90) u115 115),Z153,Z153⟩,⟨Z1193,(R Z7596 u28 28),Z1193,Z1193⟩,(R u126 (R u78 Z2390 78) 126),Z3780⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1603 u93 93),(R u120 Z2859 120),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z6134,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,(R u117 Z1905 117),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4782 u124 124)⟩,⟨⟨Z922,(R Z6642 u99 99),Z922,Z922⟩,(R u121 (R u107 Z2121 107) 121),Z3501,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5224 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1049 u29 29) u53 53),Z6888,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u107 (R Z2237 u99 99) 107),Z3572⟩,⟨⟨Z270,(R (R (R Z5406 u90 90) u114 114) u124 124),Z270,Z270⟩,(R (R Z1311 u28 28) u30 30),(R u107 Z2446 107),Z3873⟩,⟨⟨Z493,Z5737,Z493,Z493⟩,(R u1 Z1666 1),(R u57 Z2945 57),(R (R Z4382 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z6374 u99 99),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R Z1974 u118 118),Z3317,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z7058 u28 28),Z1114,Z1114⟩,(R u107 (R u100 Z2277 100) 107),Z3647⟩,⟨⟨(R u71 Z321 71),Z5493,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1388,Z2566,Z4006⟩,⟨⟨Z561,(R (R (R Z5855 u114 114) u115 115) u124 124),Z561,Z561⟩,(R u100 Z1751 100),(R u62 (R u57 Z2970 57) 62),(R (R Z4420 u29 29) u93 93)⟩,⟨⟨(R u80 Z809 80),Z6478,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u71 Z2013 71),Z3357,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5326 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z7522 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2351 62),Z3715⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5545 u29 29) u93 93) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4214⟩,⟨⟨Z592,Z6030,Z592,Z592⟩,(R u116 (R u100 Z1863 100) 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4730 u124 124)⟩,⟨⟨Z875,(R Z6566 u28 28),Z875,Z875⟩,(R u100 Z2069 100),Z3424,(R (R Z5142 u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5367 u90 90) u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1210,(R Z7759 u28 28),Z1210,Z1210⟩,Z2401,Z3818⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5586 u29 29) u93 93) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 (R u116 Z2909 116) 120),(R Z4312 u90 90)⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z6182,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,Z1924,(R Z3233 u64 64),(R (R Z4793 u90 90) u114 114)⟩,⟨⟨Z940,Z6678,Z940,Z940⟩,Z2136,Z3509,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5229 u29 29) u93 93) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z6892,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u107 (R Z2241 u99 99) 107),Z3613⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5425 u29 29) u93 93) u114 114),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1358,(R Z2475 u64 64),Z3877⟩,⟨⟨(R Z515 u43 43),Z5761,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u65 Z1695 65),(R u121 Z2949 121),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R u71 Z748 71),Z6390,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1981 7),Z3322,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5272 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u118 118),(R Z7131 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2310,Z3663⟩,⟨⟨(R u71 Z327 71),(R (R Z5511 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1392,(R Z2584 u52 52),(R Z4026 u114 114)⟩,⟨⟨Z575,Z5962,Z575,Z575⟩,(R (R Z1787 u36 36) u43 43),Z3018,(R Z4546 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z6506 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2030,Z3380,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z7584,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2362 62),Z3754⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5560 u29 29) u93 93) u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1586,(R u62 Z2792 62),(R (R (R Z4258 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z625 u29 29),Z6082,(R Z625 u29 29),(R Z625 u29 29)⟩,Z1873,(R u62 Z3191 62),(R Z4757 u84 84)⟩,⟨⟨Z887,Z6586,Z887,Z887⟩,(R u100 Z2074 100),Z3437,(R (R Z5151 u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5374 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u120 Z1223 120),(R Z2427 u43 43),Z3830⟩,⟨⟨(R u65 Z431 65),(R Z5632 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,(R u120 Z2913 120),Z4326⟩,⟨⟨(R u78 Z696 78),(R Z6206 u99 99),(R u78 Z696 78),(R u78 Z696 78)⟩,Z1931,Z3255,(R (R (R Z4820 u29 29) u93 93) u114 114)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z6754 u28 28),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2159,Z3521,(R Z5201 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19408 ok19408)
