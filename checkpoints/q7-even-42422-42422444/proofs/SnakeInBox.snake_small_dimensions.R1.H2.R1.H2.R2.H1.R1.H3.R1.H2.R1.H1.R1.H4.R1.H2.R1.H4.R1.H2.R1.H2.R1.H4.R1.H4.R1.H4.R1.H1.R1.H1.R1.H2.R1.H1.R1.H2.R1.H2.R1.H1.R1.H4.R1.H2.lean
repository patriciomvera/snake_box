import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s19678 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 704576) (lf 155653) (lf 155653)) (node (lf 14564253893) (lf 972878685722574886) (lf 14564253893) (lf 14564253893)) (lf 974951) (lf 837769590141796376)) (node (node (lf 119859250946194) (lf 1117019159478976598) (lf 119859250946194) (lf 119859250946194)) (node (lf 14832836821) (lf 7969885257028256448574) (lf 14832836821) (lf 14832836821)) (lf 3490077) (lf 8412535038512355262492)) (node (node (lf 1417261) (lf 999903577189629964) (lf 1417261) (lf 1417261)) (lf 8265136760400524181660) (lf 3318163) (lf 9150422824656682041388)) (node (node (lf 11584834534455804051482) (lf 101166210138144) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 127008828350631) (lf 1008900880973791243) (lf 112162400469046))) (node (node (node (lf 106507) (lf 8486457149184428113996) (lf 106507) (lf 106507)) (node (lf 119860459299010) (lf 972870983906361386) (lf 119860459299010) (lf 119860459299010)) (lf 141303956299961) (lf 123151745286168)) (node (node (lf 2080595991) (lf 118755108257824) (lf 2080595991) (lf 2080595991)) (lf 66526426882073) (lf 3424567) (lf 1008892084880932892)) (node (node (lf 3288719403) (lf 7010501420816051503126) (lf 3288719403) (lf 3288719403)) (lf 53332287299617) (lf 3309935) (lf 9150503889449974857772)) (node (node (lf 4362592315) (lf 108863999754272) (lf 4362592315) (lf 4362592315)) (lf 15638257893) (lf 12482723851) (lf 918836583665762362))) (node (node (node (lf 14161207443) (lf 8486529206778466173004) (lf 14161207443) (lf 14161207443)) (node (lf 6376005711) (lf 1044939574134423600) (lf 6376005711) (lf 6376005711)) (lf 2105565) (lf 123151745466392)) (node (node (lf 12013854883) (lf 1071941381091704844) (lf 12013854883) (lf 12013854883)) (lf 12765570287405265141786) (lf 3195205) (lf 116558702215196)) (node (node (lf 1466531) (lf 972878684648833046) (lf 1466531) (lf 1466531)) (lf 15369789603) (lf 3416479) (lf 119858310889516)) (node (node (lf 5570617411) (lf 7010510435711887654948) (lf 5570617411) (lf 5570617411)) (lf 1941677) (lf 119852807929867) (lf 954865381355978810))) (node (node (node (lf 1491095) (lf 8486511196778003169364) (lf 1491095) (lf 1491095)) (node (lf 14295916739) (lf 1044942878038360132) (lf 14295916739) (lf 14295916739)) (lf 3195149) (lf 6862963500321660567580)) (node (node (lf 15436529831) (lf 999890383049900044) (lf 15436529831) (lf 15436529831)) (lf 6510321749) (lf 3375445) (lf 125354795368476)) (node (node (lf 11437512784544503480342) (lf 8191327228716233981974) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1062977070778040484) (lf 119852807421963) (lf 8486340043499488362550)) (node (node (lf 14295802051) (lf 7969849213937586257956) (lf 14295802051) (lf 14295802051)) (lf 13651122103079349665842) (lf 918820090991050776) (lf 954875276826345536)))) (node (node (node (node (lf 286731) (lf 14630469696) (lf 286731) (lf 286731)) (node (lf 1908935) (lf 7231979452087373643814) (lf 1908935) (lf 1908935)) (lf 7986798647) (lf 100061329932312)) (node (node (lf 51129505521691) (lf 9150593986731289870426) (lf 51129505521691) (lf 51129505521691)) (node (lf 52232775720983) (lf 999903577189777470) (lf 52232775720983) (lf 52232775720983)) (lf 3260711) (lf 7527109337371195686940)) (node (node (lf 26941055082509) (lf 1071965570347876364) (lf 26941055082509) (lf 26941055082509)) (lf 6510338135) (lf 3490145) (lf 981879282807078956)) (node (node (lf 104466155454634) (lf 93461709930528) (lf 104466155454634) (lf 104466155454634)) (lf 9076870068535266394310) (lf 100059853537291) (lf 9150539923744552026166))) (node (node (node (lf 42334217805837) (lf 1008918473160179788) (lf 42334217805837) (lf 42334217805837)) (node (lf 44535388921869) (lf 855777393057972266) (lf 44535388921869) (lf 44535388921869)) (lf 141303956054201) (lf 136347495432216)) (node (node (lf 6375858207) (lf 765694402843820044) (lf 6375858207) (lf 6375858207)) (lf 66526963769369) (lf 3391803) (lf 1116978477548437532)) (node (node (lf 3154468903) (lf 7305658333195195957270) (lf 3154468903) (lf 3154468903)) (lf 141302345490649) (lf 3252619) (lf 8412670155297269645356)) (node (node (lf 12819316918) (lf 130854232637472) (lf 12819316918) (lf 12819316918)) (lf 15906463915) (lf 119852807749643) (lf 1008908577555349562))) (node (node (node (lf 14295474323) (lf 136353133035596) (lf 14295474323) (lf 14295474323)) (node (lf 7449731143) (lf 127550328799280) (lf 7449731143) (lf 7449731143)) (lf 210014640652382) (lf 1008926169741606936)) (node (node (lf 6778363941) (lf 104457765650444) (lf 6778363941) (lf 6778363941)) (lf 122610245001371) (lf 3227975) (lf 1035913683047989276)) (node (node (lf 12282388627) (lf 855766397941694486) (lf 12282388627) (lf 12282388627)) (lf 1859779) (lf 3539325) (lf 8486529189186280128556)) (node (node (lf 15235326147) (lf 765702101975515172) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 1026940568519524363) (lf 8486457139288823463994))) (node (node (node (lf 153937533730841) (lf 9150611997831264501844) (lf 153937533730841) (lf 153937533730841)) (node (lf 981901281160872082) (lf 1071965575314260038) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211535) (lf 774704903586414620)) (node (node (lf 7046832167) (lf 972870983906312204) (lf 7046832167) (lf 7046832167)) (lf 6241820701) (lf 3490133) (lf 6863008545114027376684)) (node (node (lf 135802505339063) (lf 855768595756744730) (lf 135802505339063) (lf 135802505339063)) (lf 61029942616135) (lf 819740897712504843) (lf 954863182198341686)) (node (node (lf 125908377182403) (lf 8191327236412815376420) (lf 125908377182403) (lf 125908377182403)) (lf 1859795) (lf 1035913683047514136) (lf 1026932871938015296)))) (node (node (node (node (lf 1597603) (lf 1117015860944044096) (lf 1597603) (lf 1597603)) (node (lf 127557845958852) (lf 8191210143922015158310) (lf 127557845958852) (lf 127557845958852)) (lf 16577781943) (lf 1116992771199516696)) (node (node (lf 85837127663781805736280076) (lf 126458467762266) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103367511432038939215151174) (lf 8191327254005001420868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522857) (lf 8264979100320919928860)) (node (node (lf 90673421238057828838834188) (lf 1071978764487606284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15034212570) (lf 3424613) (lf 11543248940)) (node (node (lf 4362575931) (lf 108856349163552) (lf 4362575931) (lf 4362575931)) (lf 9076870068535266164902) (lf 12214255623) (lf 1116992771199778870))) (node (node (node (lf 9961593105864873558022) (lf 8265123241897275113548) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 51132458639373) (lf 122058139484208) (lf 51132458639373) (lf 51132458639373)) (lf 1153058410315055288) (lf 1026932871938015256)) (node (node (lf 53330676293657) (lf 882787994900283404) (lf 53330676293657) (lf 53330676293657)) (lf 16711950553) (lf 3375425) (lf 8265060165114212745244)) (node (node (lf 4362477615) (lf 8560036930209727168534) (lf 4362477615) (lf 4362477615)) (lf 140752589668572) (lf 3449251) (lf 981879282807259180)) (node (node (lf 35738356162593) (lf 1044939574134423584) (lf 35738356162593) (lf 35738356162593)) (lf 130857723052202) (lf 954875276826345483) (lf 1116994970222854202))) (node (node (node (lf 1237015) (lf 1035944469373567060) (lf 1237015) (lf 1237015)) (node (lf 1513262256791076940) (lf 882809992917844030) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 17249018081) (lf 1035951066443415576)) (node (node (lf 15369347237) (lf 130849265942540) (lf 15369347237) (lf 15369347237)) (lf 999920078253801626) (lf 3391821) (lf 8412697168098940895260)) (node (node (lf 1466533) (lf 7453367393773962166294) (lf 1466533) (lf 1466533)) (lf 59930162274341) (lf 3441023) (lf 136350985551916)) (node (node (lf 14161633475) (lf 90165322580004) (lf 14161633475) (lf 14161633475)) (lf 1958118) (lf 15301640199) (lf 1116994970223034426))) (node (node (node (lf 102814874558611) (lf 14630469718) (lf 102814874558611) (lf 102814874558611)) (node (lf 102762974726248130400632900) (lf 999917876880851032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227927) (lf 8486276978811053899804)) (node (node (lf 162734700625958) (lf 118753161773068) (lf 162734700625958) (lf 162734700625958)) (lf 14832853197) (lf 3424599) (lf 8043600165833586163756)) (node (node (lf 9076653869361651925158) (lf 747687700647411744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 108203214755541699262988326) (lf 981870486713761803) (lf 1026920777310011446)) (node (node (lf 125908377247941) (lf 855775192826642470) (lf 125908377247941) (lf 125908377247941)) (lf 991349) (lf 954857684640038936) (lf 116554004594752)))) (node (node (node (node (lf 4630814725) (lf 16643981376) (lf 4630814725) (lf 4630814725)) (node (lf 120410282221763) (lf 1044926379995037734) (lf 120410282221763) (lf 120410282221763)) (lf 1693419988264583272) (lf 1116994970222805016)) (node (node (lf 2214846491) (lf 136354475212896) (lf 2214846491) (lf 2214846491)) (lf 66526426882133) (lf 3457325) (lf 918820090991345692)) (node (node (lf 129753983303844) (lf 891795194289324054) (lf 129753983303844) (lf 129753983303844)) (lf 53332690051105) (lf 3424615) (lf 8265060173910305767468)) (node (node (lf 4362575901) (lf 122052099309600) (lf 4362575901) (lf 4362575901)) (lf 7047274597) (lf 954865381221548043) (lf 125356540198966))) (node (node (node (lf 1269907) (lf 9150566957436944203852) (lf 1269907) (lf 1269907)) (node (lf 1062970472097464516) (lf 909831583300042800) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 892989) (lf 1035944469373550616)) (node (node (lf 11476967587) (lf 101165404733452) (lf 11476967587) (lf 11476967587)) (lf 12765570287955625001034) (lf 3506497) (lf 9150503880653881835548)) (node (node (lf 3691405347) (lf 891795194289455126) (lf 3691405347) (lf 3691405347)) (lf 6913040483) (lf 3187075) (lf 1116987273641639980)) (node (node (lf 1597507) (lf 127550328799264) (lf 1597507) (lf 1597507)) (lf 7315693613) (lf 116554004594699) (lf 8265060181606887161914))) (node (node (node (lf 84023517546408279781031942) (lf 8412697198885266473044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5839167571) (lf 972881985465417790) (lf 5839167571) (lf 5839167571)) (lf 3514795) (lf 1117018059967332376)) (node (node (lf 127005875298467) (lf 1044925280483049484) (lf 127005875298467) (lf 127005875298467)) (lf 6510321755) (lf 3211601) (lf 8486511165991677591580)) (node (node (lf 34638307581975) (lf 8781541974282720559126) (lf 34638307581975) (lf 34638307581975)) (lf 107598678076771388835266596) (lf 100059182202891) (lf 837769592020877366)) (node (node (lf 55531042086981) (lf 855785095276511268) (lf 55531042086981) (lf 55531042086981)) (lf 974899) (lf 774704900767711256) (lf 123157785346106))) (node (node (node (lf 102265051635858) (lf 1117015860944044118) (lf 102265051635858) (lf 102265051635858)) (node (lf 12544308438262711230532) (lf 1071978769453793374) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3326235) (lf 819740898383806492)) (node (node (lf 11611234467) (lf 882809985133166604) (lf 11611234467) (lf 11611234467)) (lf 15101304989) (lf 3440987) (lf 7527109346167288709164)) (node (node (lf 16711622839) (lf 90165322481696) (lf 16711622839) (lf 16711622839)) (lf 135805726957799) (lf 918828887084204043) (lf 918834385313693750)) (node (node (lf 12027664488512300269574) (lf 882806693175001126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 991351) (lf 1026915279751708696) (lf 14227767360))))) (node (node (node (node (node (lf 548869) (lf 136347495612480) (lf 548869) (lf 548869)) (node (lf 1630405) (lf 999900283486847014) (lf 1630405) (lf 1630405)) (lf 974935) (lf 100059853537304)) (node (node (lf 1286173) (lf 16643981398) (lf 1286173) (lf 1286173)) (node (lf 14832804037) (lf 8191246185913173721150) (lf 14832804037) (lf 14832804037)) (lf 3522845) (lf 100066027552796)) (node (node (lf 26941055131685) (lf 1044939574134423564) (lf 26941055131685) (lf 26941055131685)) (lf 1826911) (lf 3342687) (lf 918828887084367916)) (node (node (lf 11584834534455803985946) (lf 855775192826560544) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 135805726941383) (lf 1026915279751708683) (lf 954863182332723254))) (node (node (node (lf 221195) (lf 116561923440716) (lf 221195) (lf 221195)) (node (lf 1679437) (lf 1044928579018031146) (lf 1679437) (lf 1679437)) (lf 136905775456441) (lf 125351036977176)) (node (node (lf 6375596059) (lf 104465953628222) (lf 6375596059) (lf 6375596059)) (lf 66526963769429) (lf 3473719) (lf 1026906483658850332)) (node (node (lf 3288719399) (lf 738672807629848598) (lf 3288719399) (lf 3288719399)) (lf 12986944728738600517712) (lf 3342703) (lf 954857684774584364)) (node (node (lf 4362592311) (lf 12348686368) (lf 4362592311) (lf 4362592311)) (lf 16712016103) (lf 112155286831115) (lf 954865381221597242))) (node (node (node (lf 12013756563) (lf 125358016593996) (lf 12013756563) (lf 12013756563)) (node (lf 7449747535) (lf 999907975236206640) (lf 7449747535) (lf 7449747535)) (lf 1941725) (lf 125351037157400)) (node (node (lf 15235080355) (lf 93461307195404) (lf 15235080355) (lf 15235080355)) (lf 122610379350171) (lf 3227973) (lf 9150539909450900865052)) (node (node (lf 1466515) (lf 1044936278686892054) (lf 1466515) (lf 1466515)) (lf 1892579) (lf 3441021) (lf 8412724198492798189612)) (node (node (lf 13356277955) (lf 747687703466000420) (lf 13356277955) (lf 13356277955)) (lf 15906676941) (lf 123151745466379) (lf 8043735281518988918842))) (node (node (node (lf 12215050386) (lf 123159530176596) (lf 12215050386) (lf 12215050386)) (node (lf 14295916691) (lf 972886383511928902) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 774704902110019612)) (node (node (lf 126456052375714) (lf 101166478606348) (lf 126456052375714) (lf 126456052375714)) (lf 6510321741) (lf 3391829) (lf 9150611967044938924060)) (node (node (lf 105015777091763) (lf 8560289131788860375062) (lf 105015777091763) (lf 105015777091763)) (lf 1044961022799544484) (lf 123151744958475) (lf 102266795671606)) (node (node (lf 15369543875) (lf 8560145024297365651492) (lf 15369543875) (lf 15369543875)) (lf 2023651) (lf 85767678558232) (lf 112155958018112)))) (node (node (node (node (lf 286739) (lf 1026943867054456896) (lf 286739) (lf 286739)) (node (lf 1777861) (lf 7305766428382346068006) (lf 1777861) (lf 1777861)) (lf 7986667575) (lf 1008906378532012056)) (node (node (lf 51129505521677) (lf 8486529214475047567450) (lf 51129505521677) (lf 51129505521677)) (node (lf 48934106488855) (lf 1044939574134571070) (lf 48934106488855) (lf 48934106488855)) (lf 3408169) (lf 7822257242551085383708)) (node (node (lf 90671650296583557193433100) (lf 999910174259494924) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 6376087639) (lf 3514795) (lf 1008900880973955116)) (node (node (lf 104466155454618) (lf 855777391849848864) (lf 104466155454618) (lf 104466155454618)) (lf 9076870068535266394278) (lf 954863182198259723) (lf 1008906378532274230))) (node (node (node (lf 9887797112474035109892) (lf 1035940071327055948) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59928551710789) (lf 7969849217236121141290) (lf 59928551710789) (lf 59928551710789)) (lf 136904835801273) (lf 954875276826345496)) (node (node (lf 35736342732825) (lf 82466593488908) (lf 35736342732825) (lf 35736342732825)) (lf 15101272277) (lf 3506491) (lf 7822338307344378200092)) (node (node (lf 4228243499) (lf 747680006884605974) (lf 4228243499) (lf 4228243499)) (lf 1153045214564942040) (lf 3375481) (lf 8486457131592242069548)) (node (node (lf 1564858) (lf 104458973855776) (lf 1564858) (lf 1564858)) (lf 16040681643) (lf 123151745286155) (lf 1026922976333267002))) (node (node (node (lf 1745043) (lf 981901273039814740) (lf 1745043) (lf 1745043)) (node (lf 7449862223) (lf 999917870841004080) (lf 7449862223) (lf 7449862223)) (lf 210014640652350) (lf 14630469656)) (node (node (lf 11611185315) (lf 111055640723468) (lf 11611185315) (lf 11611185315)) (lf 120410684874907) (lf 3342663) (lf 10469687324)) (node (node (lf 12550824099) (lf 7969849206241004863510) (lf 12550824099) (lf 12550824099)) (lf 1859747) (lf 3359103) (lf 125355869110316)) (node (node (lf 13624729795) (lf 7969759141945038684196) (lf 13624729795) (lf 13624729795)) (lf 7449927759) (lf 14630469643) (lf 116560715481146))) (node (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (node (lf 1744981) (lf 118759604551760) (lf 1744981) (lf 1744981)) (lf 3244303) (lf 8043555121041219354652)) (node (node (lf 7046832165) (lf 1044928579017981964) (lf 7046832165) (lf 7046832165)) (lf 6241755165) (lf 3539285) (lf 819749694476828716)) (node (node (lf 101717107859607) (lf 828753601236353050) (lf 101717107859607) (lf 101717107859607)) (lf 61029942616103) (lf 837755296490422283) (lf 100061330014262)) (node (node (lf 14295867589) (lf 828755801064947750) (lf 14295867589) (lf 14295867589)) (lf 1859763) (lf 10469212184) (lf 1035940071326974016)))) (node (node (node (node (lf 13020446866) (lf 15301640256) (lf 13020446866) (lf 13020446866)) (node (lf 1663051) (lf 8560145025396877279270) (lf 1663051) (lf 1663051)) (lf 136356019617974) (lf 102258876825624)) (node (node (lf 10478164998020239958028) (lf 136354072559706) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 103367511432038939215151126) (lf 8781560015069509140550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195179) (lf 8412553052910864777244)) (node (node (lf 90673421238059478307602444) (lf 6125012669280108625942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1835231) (lf 3457381) (lf 7822338316140471222316)) (node (node (lf 4094124077) (lf 111055640854560) (lf 4094124077) (lf 4094124077)) (lf 9076870067985174806694) (lf 12214255627) (lf 119858981978166))) (node (node (node (lf 1204243) (lf 8412697194487219961932) (lf 1204243) (lf 1204243)) (node (lf 100344827939107644646129676) (lf 127555697705008) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1121531562716496056) (lf 13690830872)) (node (node (lf 10625756967207516225564) (lf 909809593067159564) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136354476007636) (lf 3408193) (lf 8412634117704157593628)) (node (node (lf 4362477613) (lf 765694403246637078) (lf 4362477613) (lf 4362477613)) (lf 140752589668568) (lf 3473785) (lf 1008900880974135340)) (node (node (lf 1441187619047702576) (lf 1044942872669356064) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 129757540335786) (lf 981896874993221643) (lf 7822338323837052616762))) (node (node (node (lf 47830836387863) (lf 14227783764) (lf 47830836387863) (lf 47830836387863)) (node (lf 184724396580942) (lf 891817192172601406) (lf 184724396580942) (lf 184724396580942)) (lf 17249009888) (lf 15033171992)) (node (node (lf 125355869642914) (lf 855774093314916364) (lf 125355869642914) (lf 125355869642914)) (lf 990912328639266970) (lf 3457357) (lf 119857237147676)) (node (node (lf 1515685) (lf 882787995705966614) (lf 1515685) (lf 1515685)) (lf 107598678076773038304280644) (lf 3506559) (lf 837769590544482358)) (node (node (lf 15235375299) (lf 972867685371478052) (lf 15235375299) (lf 15235375299)) (lf 958547) (lf 15301640203) (lf 8265123232001670463546))) (node (node (node (lf 120407060603027) (lf 1117012562409111638) (lf 120407060603027) (lf 120407060603027)) (node (lf 12544308438262711230546) (lf 1044953873154637912) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3277079) (lf 94568469331996)) (node (node (lf 1400875) (lf 127550328537100) (lf 1400875) (lf 1400875)) (lf 14832853149) (lf 3490135) (lf 100067101294636)) (node (node (lf 9076653869361651925142) (lf 90163174998048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108203214782563847118569510) (lf 10469212171) (lf 1035927976698970166)) (node (node (lf 1026937276964839618) (lf 891803990382477350) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 958565) (lf 94563771711512) (lf 981901273039798336)))) (node (node (node (node (lf 188423) (lf 8043735291414593568844) (lf 188423) (lf 188423)) (node (lf 13758980291) (lf 8191327237512327004198) (lf 13758980291) (lf 13758980291)) (lf 1693419988264583256) (lf 116553870213144)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (lf 48934106603545) (lf 3522861) (lf 954848888547180572)) (node (node (lf 15839109290) (lf 972859988789952534) (lf 15839109290) (lf 15839109290)) (lf 53332690018385) (lf 3457383) (lf 8412634126500250615852)) (node (node (lf 4094009373) (lf 127550328537120) (lf 4094009373) (lf 4094009373)) (lf 8121032807) (lf 102260353220619) (lf 9150611981338590085174))) (node (node (node (lf 1466515) (lf 8412724216084984234060) (lf 1466515) (lf 1466515)) (node (lf 129757137707204) (lf 104458973855792) (lf 129757137707204) (lf 129757137707204)) (lf 761917) (lf 14227767320)) (node (node (lf 12013838499) (lf 855768595756695564) (lf 12013838499) (lf 12013838499)) (lf 12765570287955625000986) (lf 3522881) (lf 8265096193911231774748)) (node (node (lf 3691405331) (lf 82468741185558) (lf 3691405331) (lf 3691405331)) (lf 15504023779) (lf 3219847) (lf 8265123224305089069100)) (node (node (lf 4765294659) (lf 999917870841004064) (lf 4765294659) (lf 4765294659)) (lf 7315497005) (lf 981901273039798283) (lf 8412634134196832010298))) (node (node (node (lf 12215050386) (lf 8486484175180238897236) (lf 12215050386) (lf 12215050386)) (node (lf 6107603027) (lf 999903583229689918) (lf 6107603027) (lf 6107603027)) (lf 3547567) (lf 15435874328)) (node (node (lf 12215181474) (lf 101166210138124) (lf 12215181474) (lf 12215181474)) (lf 6241869909) (lf 3244369) (lf 123155772080156)) (node (node (lf 11437260579116744491030) (lf 909809593470238742) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 107598678076773038304034852) (lf 4295163915) (lf 8043618185729653817398)) (node (node (lf 11953868503918561476612) (lf 7231979450987862016036) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 811091) (lf 819740897712504856) (lf 125356808634426))) (node (node (node (lf 119857237680274) (lf 15301640278) (lf 119857237680274) (lf 119857237680274)) (node (lf 14564368595) (lf 1071984267011932264) (lf 14564368595) (lf 14564368595)) (lf 3375389) (lf 7527091322972686172188)) (node (node (lf 12550774955) (lf 891817184522125324) (lf 12550774955) (lf 12550774955)) (lf 14832804045) (lf 3473755) (lf 7822257251347178405932)) (node (node (lf 16644513974) (lf 999889283538255904) (lf 16644513974) (lf 16644513974)) (lf 131407277777095) (lf 954857684640038923) (lf 8043699250522946633782)) (node (node (lf 12027736546106338197510) (lf 891813892429758502) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121147495) (lf 1035922479140667416) (lf 1117009263874179136))))) (node (node (node (node (node (lf 548871) (lf 1008926169741606976) (lf 548871) (lf 548871)) (node (lf 15638143175) (lf 1044936279760633894) (lf 15638143175) (lf 15638143175)) (lf 974903) (lf 918834384642424856)) (node (node (lf 18143888236557) (lf 8412724223781565628506) (lf 18143888236557) (lf 18143888236557)) (node (lf 990910679573217476) (lf 8560181067388035842110) (lf 990910679573217476) (lf 990910679573217476)) (lf 3277089) (lf 9150404801462079504412)) (node (node (lf 26941055131661) (lf 909835981346619404) (lf 26941055131661) (lf 26941055131661)) (lf 53332690034775) (lf 3408225) (lf 954857684640202796)) (node (node (lf 11584834533905444192282) (lf 91264834125856) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 135805726941351) (lf 11543085063) (lf 8486457137089800208438))) (node (node (node (lf 352267) (lf 9150539935839179931724) (lf 352267) (lf 352267)) (node (lf 44535388921925) (lf 7231979454286396899370) (lf 44535388921925) (lf 44535388921925)) (lf 141303956185305) (lf 126450682822680)) (node (node (lf 4228112407) (lf 738672804676943884) (lf 4228112407) (lf 4228112407)) (lf 53332287332377) (lf 3522871) (lf 1035913683047809052)) (node (node (lf 4228259887) (lf 828753600967917590) (lf 4228259887) (lf 4228259887)) (lf 12986944728738600517664) (lf 3482023) (lf 8043735273822407524396)) (node (node (lf 4362592303) (lf 122058139484192) (lf 4362592303) (lf 4362592303)) (lf 16712016101) (lf 116553870213131) (lf 102260353269818))) (node (node (node (lf 14161240211) (lf 9150611993433217990732) (lf 14161240211) (lf 14161240211)) (node (lf 5302214727) (lf 118753162035248) (lf 5302214727) (lf 5302214727)) (lf 17181802716) (lf 126450683002904)) (node (node (lf 8338730055520019054755) (lf 3221487628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510733373595) (lf 3162439) (lf 1008892084881113116)) (node (node (lf 12550856883) (lf 7231979443291280621590) (lf 12550856883) (lf 12550856883)) (lf 15504007363) (lf 3473789) (lf 123156845821996)) (node (node (lf 13624713411) (lf 765702099828031524) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 704523) (lf 8265096210403906191418))) (node (node (node (lf 48930482233367) (lf 9150593983432754987092) (lf 48930482233367) (lf 48930482233367)) (node (lf 14698569923) (lf 999907981276201030) (lf 14698569923) (lf 14698569923)) (lf 3326221) (lf 7527046286976412385308)) (node (node (lf 3288653861) (lf 855777391849848844) (lf 3288653861) (lf 3288653861)) (lf 6510321693) (lf 3424597) (lf 126454307012636)) (node (node (lf 105015777091751) (lf 738675003700281370) (lf 105015777091751) (lf 105015777091751)) (lf 1062975421309026468) (lf 125351036649483) (lf 9150422830154240180278)) (node (node (lf 117111747289283) (lf 972867685371740196) (lf 117111747289283) (lf 117111747289283)) (lf 2023635) (lf 1008892084880637976) (lf 981896874993221696)))) (node (node (node (node (lf 1335443) (lf 1035951066443415616) (lf 1335443) (lf 1335443)) (node (lf 1908933) (lf 855775194034716710) (lf 1908933) (lf 1908933)) (lf 16712130791) (lf 1026920777309929496)) (node (node (lf 10478020867438799962124) (lf 125358956118106) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 52232641470535) (lf 8191327250706466537534) (lf 52232641470535) (lf 52232641470535)) (lf 3424553) (lf 837755298369716252)) (node (node (lf 90673421238059478307651620) (lf 1044946171204288524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 105784551419033653416149022) (lf 3539297) (lf 1026915279751872556)) (node (node (lf 104466155389082) (lf 104457765781536) (lf 104466155389082) (lf 104466155389082)) (lf 8781695141208057757862) (lf 981884780365135883) (lf 1026920777310191670))) (node (node (node (lf 9887797121270128132100) (lf 13690912844) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 42336231399437) (lf 104465953177648) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315186392) (lf 981896874993221656)) (node (node (lf 53328528777241) (lf 101165136265228) (lf 53328528777241) (lf 53328528777241)) (lf 136904298930389) (lf 3522875) (lf 918820091662532636)) (node (node (lf 7449468971) (lf 7969741119849947774998) (lf 7449468971) (lf 7449468971)) (lf 123709958095064) (lf 3408249) (lf 116559775957036)) (node (node (lf 1564854) (lf 972881979022753824) (lf 1564854) (lf 1564854)) (lf 130857723248842) (lf 125351036977163) (lf 1035930175722225722))) (node (node (node (lf 1745053) (lf 1008922871206690900) (lf 1745053) (lf 1745053)) (node (lf 1513262256791076940) (lf 1044953867785797680) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 210014640521278) (lf 1117012562409111576)) (node (node (lf 125905692565667) (lf 122052099178508) (lf 125905692565667) (lf 125905692565667)) (lf 999920078253867210) (lf 3162443) (lf 1116978477548617756)) (node (node (lf 12550824083) (lf 8191210135125922136086) (lf 12550824083) (lf 12550824083)) (lf 1876069) (lf 3383707) (lf 9150611975841031946284)) (node (node (lf 14161600707) (lf 8560054952304818077732) (lf 14161600707) (lf 14161600707)) (lf 7449927727) (lf 15033171979) (lf 9150539925943575281722))) (node (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (node (lf 51132995625029) (lf 122058139484240) (lf 51132995625029) (lf 51132995625029)) (lf 3293455) (lf 8264916049926136627228)) (node (node (lf 1333122667527847972) (lf 104457765781516) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 15101305051) (lf 3359063) (lf 7527091331768779194412)) (node (node (lf 135802102669479) (lf 855768595756875802) (lf 135802102669479) (lf 135802102669479)) (lf 57731273252903) (lf 85766202163211) (lf 981884780365217846)) (node (node (lf 15369609413) (lf 7231889380094826070054) (lf 15369609413) (lf 15369609413)) (lf 1728691) (lf 94562295316504) (lf 13690830912)))) (node (node (node (node (lf 2483134469) (lf 1117018059967332416) (lf 2483134469) (lf 2483134469)) (node (lf 99739700883462732043010058) (lf 972868784883367974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 918836583665713176)) (node (node (lf 14832345243) (lf 125359358771296) (lf 14832345243) (lf 14832345243)) (node (lf 1777753) (lf 8191327255104513048646) (lf 1777753) (lf 1777753)) (lf 3326251) (lf 102265050841116)) (node (node (lf 130303739125925) (lf 747680004065984534) (lf 130303739125925) (lf 130303739125925)) (lf 1827034) (lf 3506533) (lf 918828887755554860)) (node (node (lf 4094124061) (lf 5369102368) (lf 4094124061) (lf 4094124061)) (lf 1908841) (lf 102258876825611) (lf 9150566945342316298294))) (node (node (node (lf 1812127763) (lf 8486484170782192386124) (lf 1812127763) (lf 1812127763)) (node (lf 1062970472097464516) (lf 882809985133166640) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153058409375531192) (lf 1117004865827602456)) (node (node (lf 2886000675) (lf 82468740972556) (lf 2886000675) (lf 2886000675)) (lf 1794139) (lf 3440961) (lf 8486421093999130017820)) (node (node (lf 1466419) (lf 101165136478230) (lf 1466419) (lf 1466419)) (lf 140752589652184) (lf 3506553) (lf 1035922479141011500)) (node (node (lf 1441187619047702560) (lf 1044946171204288544) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1941613) (lf 13690830855) (lf 918836584336949306))) (node (node (node (lf 47832447000599) (lf 1117009263874195540) (lf 47832447000599) (lf 47832447000599)) (node (lf 184724396580940) (lf 909831590682116158) (lf 184724396580940) (lf 184724396580940)) (lf 3350935) (lf 1035953265466703896)) (node (node (lf 6912663591) (lf 90165322481676) (lf 6912663591) (lf 6912663591)) (lf 999919527894007962) (lf 3490125) (lf 9150566931048665137180)) (node (node (lf 12349489316) (lf 7969885235038023893014) (lf 12349489316) (lf 12349489316)) (lf 107598678076773038304280612) (lf 3539327) (lf 7527109351664846848054)) (node (node (lf 8338874188302428700867) (lf 999889283538354212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974947) (lf 15435874315) (lf 8412697184591615311930))) (node (node (node (lf 120409073885339) (lf 1026943867054456918) (lf 120409073885339) (lf 120409073885339)) (node (lf 12544308436063486623812) (lf 1071975470918910040) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522841) (lf 9150359765465805717532)) (node (node (lf 10994466657705893576714) (lf 104465953177612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 15101305045) (lf 3359067) (lf 9150404810258172526636)) (node (node (lf 9076626847213796245654) (lf 855774093314916384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407277777123) (lf 819749693805658123) (lf 12214337590)) (node (node (lf 1630279) (lf 91264834207782) (lf 1630279) (lf 1630279)) (lf 958549) (lf 981879282806915096) (lf 1008922871206674496)))) (node (node (node (node (lf 319495) (lf 8265096220299510841420) (lf 319495) (lf 319495)) (node (lf 14698520779) (lf 8560289140584953397286) (lf 14698520779) (lf 14698520779)) (lf 1693419988130267224) (lf 5771886616)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (lf 66526963769431) (lf 3359031) (lf 85767678853148)) (node (node (lf 129753983303844) (lf 6272631657866327261206) (lf 129753983303844) (lf 129753983303844)) (lf 53332690018337) (lf 3539303) (lf 8486421102795223040044)) (node (node (lf 1564735) (lf 104465953177632) (lf 1564735) (lf 1564735)) (lf 8121032805) (lf 981886979388424203) (lf 126456051843126))) (node (node (node (lf 1728659) (lf 8486511192379956658252) (lf 1728659) (lf 1728659)) (node (lf 5436465227) (lf 972881979022753840) (lf 5436465227) (lf 5436465227)) (lf 1711431637323710524) (lf 1117009263874179096)) (node (node (lf 15235063971) (lf 909811792090447884) (lf 15235063971) (lf 15235063971)) (lf 12765570287955624935450) (lf 3547567) (lf 8412670146501176623132)) (node (node (lf 1499315) (lf 999881586956959766) (lf 1499315) (lf 1499315)) (lf 1876195) (lf 3375485) (lf 8412697176895033917484)) (node (node (lf 5033730115) (lf 1044953867785797664) (lf 5033730115) (lf 5033730115)) (lf 1941733) (lf 1026937269984591883) (lf 112162668904506))) (node (node (node (lf 1237138) (lf 119860995244116) (lf 1237138) (lf 1237138)) (node (lf 6107619411) (lf 1044939579503476798) (lf 6107619411) (lf 6107619411)) (lf 3383707) (lf 16643981336)) (node (node (lf 15436406946) (lf 855775192826560524) (lf 15436406946) (lf 15436406946)) (lf 6241869901) (lf 3260753) (lf 9150593952646429409308)) (node (node (lf 11437512784544503578662) (lf 972859988790345750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 128108474425541) (lf 112155286503435) (lf 8264979114614571089974)) (node (node (lf 11953940561512599404548) (lf 7305766427282834440228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 811059) (lf 837755296490422296) (lf 9150611983537613340730))) (node (node (node (lf 119859250954395) (lf 1117018059967332438) (lf 119859250954395) (lf 119859250954395)) (node (lf 14832804051) (lf 7969876249829001691198) (lf 14832804051) (lf 14832804051)) (lf 3391773) (lf 8043600157037493141532)) (node (node (lf 12550758563) (lf 909831583300042764) (lf 12550758563) (lf 12550758563)) (lf 14832803997) (lf 3490139) (lf 8412553061706957799468)) (node (node (lf 1531963) (lf 1044925280483049504) (lf 1531963) (lf 1531963)) (lf 131407277777063) (lf 94563771711499) (lf 8265060179407863906358)) (node (node (lf 15503777987) (lf 909828290939273254) (lf 15503777987) (lf 15503777987)) (lf 8121147479) (lf 11543085080) (lf 119852807929920))))) (node (node (node (node (node (lf 155659) (lf 1026940568519524416) (lf 155659) (lf 155659)) (node (lf 1777863) (lf 1071957877524906022) (lf 1777863) (lf 1777863)) (lf 7986798679) (lf 954863182198259736)) (node (node (lf 33537319477275) (lf 123159932829786) (lf 33537319477275) (lf 33537319477275)) (node (lf 52232775721031) (lf 972881979022901310) (lf 52232775721031) (lf 52232775721031)) (lf 3227943) (lf 837755296893321244)) (node (node (lf 24741897609229) (lf 999907975236206604) (lf 24741897609229) (lf 24741897609229)) (lf 6510338139) (lf 3440993) (lf 94563771875372)) (node (node (lf 105015911211163) (lf 1044926379994693664) (lf 105015911211163) (lf 105015911211163)) (lf 131407143297191) (lf 11543085067) (lf 116560447045686))) (node (node (node (lf 614411) (lf 981896874993303628) (lf 614411) (lf 614411)) (node (lf 59928820162635) (lf 7305766430581369323562) (lf 59928820162635) (lf 59928820162635)) (lf 141303956185273) (lf 524312)) (node (node (lf 6375596055) (lf 747680004065902604) (lf 6375596055) (lf 6375596055)) (lf 66526426865689) (lf 3359035) (lf 10469507100)) (node (node (lf 7449485359) (lf 7010510428015306260502) (lf 7449485359) (lf 7449485359)) (lf 12986944727638820388896) (lf 3391859) (lf 8265096202707324796972)) (node (node (lf 4228341815) (lf 127555697704992) (lf 4228341815) (lf 4228341815)) (lf 136355080093924) (lf 5771886603) (lf 981886979388473402))) (node (node (node (lf 1286291) (lf 126457528238156) (lf 1286291) (lf 1286291)) (node (lf 6375989323) (lf 122052099571760) (lf 6375989323) (lf 6375989323)) (lf 7449862207) (lf 704536)) (node (node (lf 1351717) (lf 12348293132) (lf 1351717) (lf 1351717)) (lf 122610245066907) (lf 3211591) (lf 1026906483659030556)) (node (node (lf 12282388643) (lf 7305766419586253045782) (lf 12282388643) (lf 12282388643)) (lf 15504007331) (lf 3506557) (lf 9150593961442522431532)) (node (node (lf 14161584323) (lf 7010528450110397169700) (lf 14161584323) (lf 14161584323)) (lf 15906480301) (lf 1008926169741606923) (lf 8412670162993851039802))) (node (node (node (lf 153937533673494) (lf 125358553464916) (lf 153937533673494) (lf 153937533673494)) (node (lf 14698569875) (lf 1044943977549987910) (lf 14698569875) (lf 14698569875)) (lf 3162383) (lf 7822194192156302082076)) (node (node (lf 7046750245) (lf 909820588183601164) (lf 7046750245) (lf 7046750245)) (lf 6241820749) (lf 3473749) (lf 136349911810076)) (node (node (lf 105015777091735) (lf 747682203089240090) (lf 105015777091735) (lf 105015777091735)) (lf 1892455) (lf 196619) (lf 918834384642506806)) (node (node (lf 125907840311491) (lf 1044925280483409956) (lf 125907840311491) (lf 125907840311491)) (lf 2023603) (lf 1026906483658555416) (lf 1008918473160097856)))) (node (node (node (node (lf 1597587) (lf 15033172032) (lf 1597587) (lf 1597587)) (node (lf 1908953) (lf 7969849215037097885734) (lf 1908953) (lf 1908953)) (lf 16712130743) (lf 12214255640)) (node (node (lf 10478164998020239958042) (lf 9150612001129799385178) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 52232641372183) (lf 8560262132181328658494) (lf 52232641372183) (lf 52232641372183)) (lf 3457321) (lf 8043618171436002656284)) (node (node (lf 90673421238059478307651596) (lf 1071967769371164684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15034212570) (lf 3391845) (lf 1035922479140831276)) (node (node (lf 102816283967642) (lf 107756703318048) (lf 102816283967642) (lf 102816283967642)) (lf 9076843046387410583718) (lf 1008906378532012043) (lf 12214517814))) (node (node (node (lf 9887797121271134789642) (lf 1117004865827684428) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 44535388872717) (lf 118759604551728) (lf 44535388872717) (lf 44535388872717)) (lf 1153058410315186360) (lf 1008918473160097816)) (node (node (lf 53330676293661) (lf 855766396733407244) (lf 53330676293661) (lf 53330676293661)) (lf 16711885013) (lf 3350935) (lf 8043699236229295472668)) (node (node (lf 4228243495) (lf 8191102048734865047574) (lf 4228243495) (lf 4228243495)) (lf 1153045214564942040) (lf 3424633) (lf 9150539918246993887276)) (node (node (lf 35738356260897) (lf 999903577189629984) (lf 35738356260897) (lf 35738356260897)) (lf 130857723248810) (lf 524299) (lf 12482773050))) (node (node (node (lf 14228357266) (lf 1026937269984608340) (lf 14228357266) (lf 14228357266)) (node (lf 184723389923404) (lf 1044957166320730160) (lf 184723389923404) (lf 184723389923404)) (lf 210014103650366) (lf 1026943867054456856)) (node (node (lf 15369281699) (lf 127550328406028) (lf 15369281699) (lf 15369281699)) (lf 999920078253867162) (lf 3195211) (lf 8265123215508996046876)) (node (node (lf 1515699) (lf 8560145016600784257046) (lf 1515699) (lf 1515699)) (lf 57731139018789) (lf 3408255) (lf 126455380754476)) (node (node (lf 15235342531) (lf 855774093315014692) (lf 15235342531) (lf 15235342531)) (lf 1648378493358686254) (lf 1117015860944044039) (lf 12482953274))) (node (node (node (lf 85232590831888008332066826) (lf 1026940568519524438) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 51133264076869) (lf 127555697705040) (lf 51133264076869) (lf 51133264076869)) (lf 3326223) (lf 8412490002516081475612)) (node (node (lf 162734700544036) (lf 111055640854540) (lf 162734700544036) (lf 162734700544036)) (lf 14832853205) (lf 3408215) (lf 7822239236948668891180)) (node (node (lf 105015642841255) (lf 855785094605422618) (lf 105015642841255) (lf 105015642841255)) (lf 61029808136231) (lf 954848888546885643) (lf 1008906378532094006)) (node (node (lf 15369674949) (lf 101166210220070) (lf 15369674949) (lf 15369674949)) (lf 135255098540210) (lf 918828887084204056) (lf 1117004865827602496)))) (node (node (node (node (lf 4630618117) (lf 15435874368) (lf 4630618117) (lf 4630618117)) (node (lf 12175202411205714526218) (lf 999890383050244134) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13872496543863466164312) (lf 12482723864)) (node (node (lf 14765236378) (lf 126458870415456) (lf 14765236378) (lf 14765236378)) (node (lf 53332287348821) (lf 8560289168072744091736) (lf 53332287348821) (lf 53332287348821)) (lf 3391789) (lf 9150422815860589019164)) (node (node (lf 11611226276) (lf 101165136347158) (lf 11611226276) (lf 11611226276)) (lf 1843297) (lf 3539301) (lf 8043699245025388494892)) (node (node (lf 4362575917) (lf 118753161773088) (lf 4362575917) (lf 4362575917)) (lf 66527500755045) (lf 918836583665713163) (lf 123157516910646))) (node (node (node (lf 1237139) (lf 119860458373196) (lf 1237139) (lf 1237139)) (node (lf 129757137707210) (lf 891817184522125360) (lf 129757137707210) (lf 129757137707210)) (lf 893021) (lf 1026937269984591896)) (node (node (lf 11208532131) (lf 1071939182068416524) (lf 11208532131) (lf 11208532131)) (lf 52232909840411) (lf 3473729) (lf 112160655638556)) (node (node (lf 3959873587) (lf 855766396733620246) (lf 3959873587) (lf 3959873587)) (lf 1859683) (lf 3539321) (lf 11543429164)) (node (node (lf 1441187618913386528) (lf 122052099571744) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7315693645) (lf 13690830859) (lf 8043699252721969889338))) (node (node (node (lf 84023517438318590189256710) (lf 8265123246295321624660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1728595) (lf 104465953325118) (lf 1728595) (lf 1728595)) (lf 3449251) (lf 15301640216)) (node (node (lf 88859811120685952352403462) (lf 972867685371379724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1810525) (lf 3178833) (lf 8412724189696705167388)) (node (node (lf 1499191) (lf 8560181045397803286550) (lf 1499191) (lf 1499191)) (lf 107598678058756990325784612) (lf 94560952975371) (lf 7822257256844736544822)) (node (node (lf 1613893) (lf 1044925280483147812) (lf 1613893) (lf 1613893)) (lf 974931) (lf 16643981323) (lf 119859250413626))) (node (node (node (lf 120409073868947) (lf 15033172054) (lf 120409073868947) (lf 120409073868947)) (node (lf 12544308438262509879364) (lf 1044957171689521246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3195163) (lf 6863008536317934354460)) (node (node (lf 102815948431523) (lf 127555697704972) (lf 102815948431523) (lf 102815948431523)) (lf 15101305037) (lf 3391835) (lf 837764092986343468)) (node (node (lf 9076653868811560468630) (lf 909817289648668704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 128108608643239) (lf 837764092583575563) (lf 1116992771199598646)) (node (node (lf 56630687948871) (lf 855785095410728998) (lf 56630687948871) (lf 56630687948871)) (lf 2023543) (lf 1008900880973791256) (lf 1026937269984591936)))) (node (node (node (node (lf 581639) (lf 8412670172889455689804) (lf 581639) (lf 581639)) (node (lf 14698504387) (lf 855777391849898026) (lf 14698504387) (lf 14698504387)) (lf 141303956299993) (lf 119852807749656)) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (lf 53332287348761) (lf 3408183) (lf 981870486714056732)) (node (node (lf 15839109284) (lf 738672805482364950) (lf 15839109284) (lf 15839109284)) (lf 53332689952801) (lf 3285391) (lf 112161729380396)) (node (node (lf 35738356244535) (lf 107764488110112) (lf 35738356244535) (lf 35738356244535)) (lf 136904835916005) (lf 1026922976333217803) (lf 136351656640566))) (node (node (node (lf 10403111059) (lf 123158993305676) (lf 10403111059) (lf 10403111059)) (node (lf 5436465223) (lf 999903577189630000) (lf 5436465223) (lf 5436465223)) (lf 2105581) (lf 119852807929880)) (node (node (lf 11476983971) (lf 999883785980035084) (lf 11476983971) (lf 11476983971)) (lf 12765561280206010400794) (lf 3178821) (lf 8486457122796149047324)) (node (node (lf 1532083) (lf 855785094336987158) (lf 1532083) (lf 1532083)) (lf 15369789635) (lf 3391869) (lf 8486484153190006341676)) (node (node (lf 5033746499) (lf 1044957166320730144) (lf 5033746499) (lf 5033746499)) (lf 1941709) (lf 14227767307) (lf 9150503897146556252218))) (node (node (node (lf 12215050386) (lf 8412724220483030745172) (lf 12215050386) (lf 12215050386)) (node (lf 14698586323) (lf 1071961177267748926) (lf 14698586323) (lf 14698586323)) (lf 3178765) (lf 6715389547731715719196)) (node (node (lf 126456052375714) (lf 909818389160312844) (lf 126456052375714) (lf 126456052375714)) (lf 6241869853) (lf 3342673) (lf 8486529180390187106332)) (node (node (lf 11437512784544503578646) (lf 999881586957221910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1062977070778040516) (lf 116553869885451) (lf 8412553067204515938358)) (node (node (lf 13758931139) (lf 855774094523088932) (lf 13758931139) (lf 13758931139)) (lf 679987) (lf 85766202163224) (lf 136351925076026))) (node (node (node (lf 981886983818403986) (lf 15435874390) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295916741) (lf 8560172060188781084734) (lf 14295916741) (lf 14295916741)) (lf 3440925) (lf 8264961085922410414108)) (node (node (lf 102266125508770) (lf 972881979022753804) (lf 102266125508770) (lf 102266125508770)) (lf 14832738461) (lf 3539291) (lf 102266124582956)) (node (node (lf 11584834534455804051498) (lf 91262686642208) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 131407143526567) (lf 981879282806915083) (lf 8412634131997808754742)) (node (node (lf 15436669122) (lf 101166210482214) (lf 15436669122) (lf 15436669122)) (lf 8121147447) (lf 1116987273641295896) (lf 123151745466432))))))
set_option maxRecDepth 524288 in
private def p19678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7a252c25f09492ebe12f8284973f06445cf4bad89d2151a5d5c45108892ea61838ba785b20c9229cc0750a712e96271850f06a60f6c1384ba385ce2e860ec823285830c2c1604b9f8342060a5cdc2f107f20cf410e82cd17360eb25cec309053a0c925cdc3c9060611225ccc13f172f03ec0c74b9586060b3a5c9c33d07592e460ce818a971f0bc410e82cc971b0bcc03a82ce95df07bc5774b8b8682004a15ec30705792e262748535160d2e1e27c8b8589ca09ca5c1c3f9160d2e0626084d896ff02c41934b7d86820cfc0094b6d85ca2db25bdc25f05992d9e16d8b6696f32cd40da4b7781f60eba5bac0fb03112dce07d8b71827e06225b7c0c902212db60118021033202bc0484b6b967a13e45b4c52f160d2d9e12d82be96cb0bc41694b6388c2131a199c34307590cb6199844106592d8600b822f005915261de854896970d2c5a54b5f856a0c520e7c03700b907360e781cd07dd2d7612d82b896b704f40aa4b59848213325abc3bf07652d5658581b296a70cf41af4b5185b2150a5a7c2fb08892d36063811c95cb0f441a183b2954b0c841264aa3837607e22a4c33d076515061a1838e8a7f08bc015453b95ca034a0e1c1c303fd14e609f818e8a6306ec0fd4527897610f2292c4d70499148e1df8444839310f425d81b4838f07240e383ee8147028c26645218a8e1424191445f8042117a1abc3f306ad0d661f98358805b008401640f5804a03d2037c02300dd07ee00f81fa842f009c10b41f9803e07e206bc01d01ad016600d805880af006c02b4215804e0852015c021005500be010802e84eb0fd413a427987ea09e213bc3f504ed09ce1fa827288330fc420c441d87e21072138c3f504e1147e5528aa286b70fcc1ad435387e60d4a1aac3f306a91466298851889e314c427844a18a621282246c5310919142e2a0853e89a3150426844978a82125a23ec54108f9133629c8526897b14e426644bb897a12ea256c4bd0959126e25e849a892312f42484483897a120a23ac4bd08e91426285850889fb142c27e44e98a1613a226ac50b09a9120628584808a37149428d44d38a4a134a289c5250a2512be25785228a0712bc28144df895e137a280c5010a41121628f8484898314ec260443d8a9210f22a3c547087914fe29f843c8a7b14f421e45458a8a10f22a1c54308792c762068b1c96970d2400944998a4a12625a4c3c704691db61e0811a8eb71d6c0d0876c968f0c243984b458072004a5a1c0b701a52b460d0876288bf117c01644678cee068c34340318062119c29c8ad096830fc455d44cf8a76133a568c4d7049d11be23780308eb30c7c568452788ce00c21f0c5410a4e0f82294c1a30eb1130e29484c2899712bc265445f88be00c2568c03104a62b442334b3f966a06da59ec2d904ba0c1415d40ed965e03b42478532965f0fc45974b3b832e04cc0db4b39832206840d94b378a9e12a62a084a8966b14bc25a445588aa137a599c419087a14b42a0853e891f1494247441b87e2096c15382db0835116622c84e89663141c1924b2f87f21062596c54f09ef150427b4b1180720202297c5310a5d11b6236803089e713cc285855289c7150427144a783662c442534b2b88060c242264b29872e2b0a249c137034e0602234c0f5006211a424944878a52121a0b3c16700b5131600d8031098a01622a6c54d094d118629d8460958b11342a5c43d158a152a22fc4670a72117a22ac03108aa11ba235c46b00612c9e01881fb08d6132629484c888e314a423844c588e214a423544778a7611da244c539098911a629d846880b700dc02d447388e6147c2444b25807e0202591c0b701b92c861fc844b156e105a55dc3f9157512960f582fb0509116e22d84a48187030406183ee963f015406a892c963b0abc58dc3a30859106e13984e90836116622c853496330b94056832488bb14ac22e854b162f0fe422644578a5e115c25a81b2962b103c0bc8430962702c42fc4b1188ba12c2587c4b108ba152c586c40508992c2e258849d8a9a1272584c32309c615042824b0787e2106a582c2f108892c0e02a815e88ff11fc272c53109c913d627a854d08f512ae27e850b09552c062a684f495ff115c250815e95fb0be404b4afb89c213b62a684ec95f30bfc04b4af788160a7c02a829295eb0bec1e181f104692bce1df82f1043a08d2578c4170646141e29785310a0d2bbe1af844305092bb620281a302b902ee05d80b9031d2bae0e5822095d304fc0aa4ae787e60d6c288c43d0a2214c42a14ae5817602f41f74ae3885a10340ff4ae1807a09a256fc2f7046d2b76206843295b700dc0274ad985ee08ea56bc2b108692b561e3844495a709342628ad18a72135a567c43d036614fc2a084b2959b033c00948ff915e019447f4acb85fe1112564c2b9158f10f427a8ac58a9a14f2561c3f108320d54296850f8a82143a560c43d093214942a24abf878e2af617b84449577106455cc44b156f14ac55ac54d0a952ace1f883fd0542106a558c04500f52abe5578863053221da557c29d0546214a556c3f107fe106a554caa9155706440cc869495531a9c0ca87ae954f1fe40cb872c954b06640cd871095471a9c0cb867284c709841318012954304dc0cf8a9f832205fa071c0bf01c52a7616c83051537097415c4a9981aa03b220bc3f1082d) (ReplayFast.packedGroup 6 0x2c5c035819d18a933be12d8bee99db2c0415d4ceb8ffa065c3984ce984ba0c1457b4ce782ca0622672c1ad0315338e173883e99c304cc612436386760d8a5f4c3fd17d1329605881b69037329467082e305b2206a670c81d05ba215a5e8c25b17a1337e09981b299bb0b8416d880499ab33540c44be587e22f9266dc43f06bd336666a818a951317fc14f873886370c6c5448321135d0c6e18e831b1355335e18f8a44935b26b4543831f151933560a5814d0025334e58383ff07fa1daa668c3090ff9308e611844a98bb0c2c62e4ccf861630d2640c3c319012f0e184829d178533361848b1889e313c427c4c1385ca304a437c30710dd332e17182d9106533260d18b2a998f10441a383ee998b0c2c1838878998720ec16e888499831a7c16c86a0997f0c2c43a4cbd87d6062265dc2e30db12f7e1f88bde997303dc08e4b0f961e06d265accb505c60b943594cb7996e1f9c17586a0996f0b8c1728698996b20ec17586d699670c1c27c8551057a2e4658b806b172132c60d18ace995f04cc567485b90b60b744104cad84ba1c8a5fdc3b90a1514565fd851499570be403d818e9917322c20b4ca985b60b9c4194bad84b62eb2653c1d91749329616d82e705c220c264acc950a29328e184844899430b9c2a24b2986720fec5944b8b97160d8264fc41102e9154e1848552993b0b2c1f74bad87ea2eb264dc0ab167531961798c6483a707440e9482584ae09ca35dcac102211356014854709aa08ca355c82519361aac17186ba99370b94175881c904b0b9c17082e90d611b0e36182eb10491f863f082eb0d35326605781c8992f068c0da4c9589d209e2649c26700ee0b3a648c3b7072d2f361848bcc991f11f42594c8d8a220d52645c52d09ee2a72644c0af0156193a024c0490025321e201830b1589188e31186a2990b0a140e28b4490df0c244374b3f967e2c1a641c4050346112a563cac716cd31ce6398550990307b45fe484b860e0c244254c7f84b6301a63ec3071871141e283841c98f711745834c7986120c922a9cb2b0aa630aa63bc2b1065531d60f6836498e714bc5974c718a1631be2968b2e98db14b420b4623815a188a609c0af011d03b606a80ec981b02bc40c4c0b85f230325f1c2a918252e6e1df8b9a872f0e5c6054be197c62f82635c3c110c900b600a802c97b70b6c5ed42c184ba0b0215ec2d905792fae17a8bea98cf0bcc6334c49847a3122618c2ff186100fe01f805c98d3068c5864bbf85c22efa56bc45115ad2e4e1de8b9298cf01d41684c6580ea0b3c1f6818e98c711645594c6185560caa62fc0b701b50ab6156843098bb100c2244c5b8556097c5db448b873203241dc8bc081df0e6406483b901de2f04287848a98b302dc06f4c57867a0ef41b04c55827e062a345c68b0322065434d4c538322065434e4c5188220cec1c442c7808a0b1a627c0b901a5313612f82ce98970d1c0094bc387f22f0a624c1bd044a085200cc019069e07725c0c3bf0692086c1d6486581f60462260c22f002e08fc0dd88651546131c26484c109b6076c152824c90cb08bc00b829b053e076c5c0824c88bf0a6c14f82a110c9014e0dd823f045e005c5b0845f08c6014c623c4c903f131161db835298170fec19c8c0b0831310e1db8ac298830b6c12d8270956f112455b8b0688af115c20e4c3f856a0c3a61ec2c900f51156271827080af029c1478056805b0424016425188aa094261dc3fd160d30e622e8b2e983701d460d4b0385b62c0a5e1c417178614aa1c8c33b06c10e361c883e30719259e04d8966986f0f2461ac3f9089130ce10e83ac98630f1c11d4c2f83422c5a616c1bf042930ae1708324916b0ee445a4c2984b209c2613c19d02ed11ce50d828b125d016606b847300b130960d18b0d184706cc610c4bb0aa9307e19d838e95f72bec57b4c1d87d20fb40624c1b828a062a60cc2fd0509305e0e28220858f0b1c0404c158186036a24ac01b014e11b20e9c1d307dd03d607a8495095e0f3a609c0b118232de420e4c0f89ca12d2606cb11012d302e296850f06a513d627a809098130be41984bbb85c22eea5fec33b17f9301e16c8307057130161e3811a9807078c0094c018772065c0648133022524d649a89ef02b228b25ffc2e917b12ff61d0835e92a70d841f58154916b03241ad48b192a622d411288b092a708a41168952979b2f341924bfb89d209c25fcc2e717c92fde17f823697eb0f242254bf38a162fc6296841c97df138c1394bed887a12b42494beb85560a125f4c29917c92f9e50f810911c92aee1f881a715752f965b4854297c7041c08188ec97c3234c08289ce97bf150c5eec52f17052f6e1528b0384b609ca205c40b16052f6612c829b04e50dd61ba83ee97af151428983528a97152c2254bd587fe2f5257fcaff0aa12f560af8b0717a7116c29b4bd1860e0aea5c2cb850a852eb65d6827092b302fc06e4957817203fa494c00f1792098c02743d9965a0aea0b0c95712b20dac494415b82b60f640b04bcf856e08525e6c5090a8d2f2e1df83ae97930d145e3c41107dd018e01f8062978b03cc0c44bc3956a1122345c68b03321e8a5e0c33906a92efe12c829704e52eee12c8bba977b0c942a9c5090aa52eee14b8b2b04e62ee62728550976f0bd41424bb587f2106a5d0c3b717412ece1428bb187d2)) (q (ReplayFast.packedGroup 6 0x48409589ce9bb308fc19082529b1b08946c646018c02180a6ebc3bb0a152e1e12d8b8705711d760d081a30eb904461dd81109bab022c600482185d20bac4104bf987fa2fe26e9c259053209ca5d8c1ef17622faa6e8c43d1b9f12ec6a34dcd87821112572c43f15c9372e17684449b930f1c56544ab89560afa6e3c2ed05a52e2e1e18b8a9b8b0f0c1af4b65801e099403c8b649983330417282df10093366009807719b1370e17182eb0d21053600780fb029a15240c7807704412c6e0d08b1b1a8d37066dc8ae88a3b066c172850a897f0dc40ad845b0a39122624484be90c3218415486389b7f0a8c15386508c870a9c3214dbd878236ee1a183ae9b7303ec07e80d29b6f28144a1815914b936d655080f3023136ce0c88ace9b63084c19940c181b603040aa4daf8076004a5d2c175008201721c9cba518d905be1f78393018605bc06d4dad832e06ca6d5c14102a936a61e280d10721319e10e8c669b4f069c1ff8bd3873635ac5e98b2e9ad703546b540b3863e02ca6d2c30718692bc61fe830515e1368e17e8d88993b0e9c6cd8a4e82ff069c09b817e831b32740c74043878203ec0c6818907d6010c61e83b2980b00e460247ad94a60db44fb47738f5a069c3b94da1820e08b438f44a79542067c2534d9f87ea0ba42854d9b9b3636761cd839d1135366e44e8399113d366615a807a9b2f04dc0c046d9878200f22f4c6d90bd202c43524d9588a20cd24d6c31b1359364e33f80d50db102fe05f80da9b23072c0ff461d8612178e30e80b1015e178a30ec61d015a1a726bcc3bd1af1363e10e8b64974f0c145d3445988b230ea6c6c23d049d2f7614e8bdc992f066464b472f9a561cba6c5c2fb0475362613182849b0f087c1664d85832a142a5f9c3f105d606645f94d8388a20ac421642bb89560aea6c0c36f06d6299a57fc40515fe2c326bfc0c301bd35f611f828b154535ee12281bf03f135e619e83ae989b0bbc6264d7786862dda6bac40315fe2caa6b9cc211a8d35c6171850a9adf297c1b78a529adb084c1d64d6b826e05726b4c2590521359e1e48ab68a2314446224d65826e067c0ae4d63828a2dd26b0c0551261357e2718c28997b2ddc07d8cbc96ef0f045bb4d5d83de2ff2609c199182531de17b8c769aab0bcc6aa4baf85de2eba494c0111251014e00d805297f70fcc5fd4d5b87e6142a6acc2dd0a85352e1fe82a1082d2f46063835a96f32de420c445d815e0b94192441d88ba10725d6c30716192a2616d8bac91030fe44404385870a0fba300c1a10c012886208838e911333145e88888943f004c0388cd893a70c1c5c849cb827a2f2240ec2a910391d1e5448746830703cc035818291e303cc6a548e997c2287c4728109138d235e46b8a2111e2041c4e948d791ae040c08488e891af235c08289ca8dd3068c0d086e89aaf0b841934d5580e6301266bca2d11ea04244ec499799ae265a6a9c4610a7f005c29f4d51838a004a6a7c1d10441353602e81749a7f065c69f4cdf832e337a6a5c3c9075d220620188809a930fc45f94d47832206840da4d458322124a6a1ca5914e2111c53a4d39808e2b3242bc4111a720fba3b2c76510ad35060588b3a9a7f04cc0854a2b947a27840818a2a808305d402083ee9a7b0d8419f83411a77011c00941438282050c0094d39828e05240094ab987f22ae255bc3f9156d215e3d881a70eed212e42588568c5306840c8844d166e060a30dc61b0c511fee18187fa9a6f034408f4529834214a254fc1a1153d215e426830b10ad18fe31f86490616190269ac7a3034e1da23b2c1a303421d92699c4a10aa100f617c8baa807700ec01e83ee9a430fe46904d3185fe2d22697c13715db03545764c878782034408e4c7385ba321a602c267059d2fe61f8829917f114e607d853918e603ec6024c73867a0f0407d83b30442071406883648ff731cc61a46298c521fea30dc61b0532186c153861c9a5b0a8431d461b8fe20a8430d480390da197414d88828c53200c14d86289a5734ac14c82a70be534ae39182a10be11cbe3978739053617fa440c401110134a616e8d088527100c1494d1f84b6347a4a0c0551281349e208838a9a4b217416e88228ffb096c12c87fc99db33b429e4d2382f60552690c403080a1e4258dcc2108951126206845105622c6a1ecc403061609741ec84489a3f09644384cad84b632b268ec64f054221d268dc29d0552190a625c3451895309e6638012852713b455a825d06160a4c2268051184d346603a818a9a2f0c2c5c844f38806015463484f3052534561ef82ba972314b429584f7156a2e4415d4d1389c62f6263dc3f918f52f765958bdd0aa133860cb8ce096d70a745b54cf999f206ca688c17b15d1343e1fa82db196134360d181b29a1705e41d18adc9a13100c12e830b07b21132683c30b1051341644382db10c532be0cb8cae9a0703246814bbd977a11320d7cb2b035e0c92681c13302193406183830910e12d1e1838b468c7f0c1c184863e99a30c1c6684cff85c20b6442e4cfd85c20b6442c4cfb88ea143267cc4b3092e043267bc0c90e112ae655c8b0696d70ff45b54cf5826610f4567849b19e30674678810c99e702c42fa4cf181e62dc263fc4b3167513c62788a9c97b731fc27c84e517b52f46184887296d30c1c17083f905462da427c855117a2) (q (ReplayFast.packedGroup 6 0xbe0e78c5f16461044262802f074604f40bc8173085e06ac21f8bfd16222d0a1bfc1d1139500be0a9802e866322c4499845f116500be62f8b2308220d9c26280b706fe0114107820907420ddc1be8b43020204f40b9803902de004c13181b9125209940e880830a0e2a2408d843f115a0c54604802e808b317c09e8c5f164610440b980450072312a022cc5f1646104426280b707de01141318daf03fa09940e8821107122a24040831505662b94198437f98be2c8c20884c5016e24641be838706fe084409e80a504c600ec0278afd056524661c08c5f164610441b384c513922d0c080813d1c6e06e41a289cb12520e2413081d1010630c404b820f05f222b4017c02f116224cc22fc22f12b500be017845f12ba2a4c48c445f88be18aa48cc46308ca132426f81fb049a255419089189c6f317c5918411016e0d0c6d7438198be2c8c20880b7070207f46d74e35878e2b62262cc5f027a317c5918411098a38be1a1803a9bf7068c0cc81c8952708fc121823d1525360612182529a5b0e9471749678fb630bc4094915955e2264441829710d9244e44a830910f50286489809901422452489c96712252d8e1e0834b01f20eba588c0fb0ed90cc6588833096670a646964aa39bf61adc172883e94f70fc459949c98742314246acaa30f072d8c5b040a38046028a082c9c911aa04144e846c394f6360450246098d860ba417386b88c0f181c3c18611053218223c1c29b054e1e42303c6070f060a843c44e33848600c2718c0ab1635325617381d9192a23ca3a6c2870512251a390c721108a0eec3a6472187720edc3904d2f87720edc38f4531843a14c2062c0f906960312585cb0b03692d560cf8b551a5d1dc63b883b70ecd38be0f68b529c5b0a8c5814e2b87f60e6c20c4e29834238920c0c3070301389e05581b49c4b06d459acb35165d388e3de83b70fb5388634382df0f4d387e174806d04b60aee15d8d96830301b416f8180961f068c587446788ce383e0d081a70cf132661728c988f731ee417286889bf70b8c17586da9ad702bc64b4cc7815e351a40ec2a7103932ae7078b82994f194c31380af0bd5303644c8c0d0dcd058e0b181a89947068463d4b9580d62e5203cc07905a50a4612e830b052131de0d38b2a98770edc6534c2d816230ea5c3c40319452d9616d8b86848b08645b24225848a30b2004c22500112a8e11f8aa2960b0f1c5824be988a231da5bdc2ef16f52d4e1de8b5282930fd45f4404182920102588c2ed1955051e0a38cc69513061c58842c3807202541614507841a30c21c9c2e303b20a8c1c944fd8552141c58c422b8a8e2a2427e822b057130ee6a38b351bf5307e250815c974f0d341d34409881235aa598cb3118752cf660f8c5f0721021e59e8087174d38761fe82a305c22c1c29684e31ba538360578e0c985702c41528c2a9c370f740ae4e19826e102a676c2df00da33b270bc0ab1a8d329e1738ca6909b0fd44264c7187e231c270ac4bb1a19250615089409c27303c6a34c6385d2318c6e94e1181562acc707cb351a8d38366348c21192d2b0612f853a813b027c04e841c923b066c01482eb1582044a455c3d1075911a601284689153247445588a895ef0c2457b4e0b81fa0312704c0bf1c0f06b45b84e0582f22d6a701c15507ce10c2585cb0b02b938061df8aca837b0ef40de4dff847e093a2a9c2970aa537f619b83d517ea0eba6e7cbf707d2363a18cc1a117be2e0c63d85370632373a6fdc2a9170537e614b8de09bef06845954d1586fa03820c0cb170a9e12a427b8d15030119866fb8663032219826fbc19703261a1a6fac19b03321c2a4a8c19b032a1c02499c8b112a12476455891d021224ca5e7c00d009d14860238c4a845708941158520848f091c5e74c27827a26ce4e58c26919f00e403d422d919e08b44d94df384ce0994566476b8a521daa619c3bf186536fe00880fe98230d2c5fb4b85801a034a479c1d9188908ee220823a91d702ac0da84bb05d610f246cc0ab182121860cc81910d1d21361748b8488bf117c6f982a7055221323accdbf10c1040e3ac88f311b2040c4754df388be21e422f82a510a918d641b83b7111918be68088868c5718ac31782a30c6937c601f817289ab066c1dd84d48d77066c1dd802905d61aea6f7c3c506c937b61e48d789a2f097468b4deb877e0eb26f4c3bd06bd33be16d8cee9bcf069c5eac13700aa0a845ea4de58346337a6f1c2991bc309640ec82e704e1377e1898b8c9bbb065c5fd4ddb878203ec1d94cb982d206b25fbc21d16ad288e0658cb893af110421f8234939b0f1c5fb417187d60f8c0b846018c02068c0d386128eb31d64511810713ad1d660848105139914c61df8332898b02dc09644a7853a0a8c3f842c3858601ea243c4c9070911ae093846a870b08fc29841bd867a0d9206bc3c1023d02961bf838480b3027c3ac400b8322129a004c23d037a085a003c0a500360564003846b098a121c00580d6800f001c00480588eb309043ac412d838e004a07ac12d01e90dd61bc83748bf317e4318c3bb0c61247e1db85ee8ee7202c15187f68ebf1d7c3b881a70f551d7e0d181a10ebd1d863b981a303421d82374c6e90dd6069c37b476f8ede069c3d448ab923e041c08188aa923f2294082891e938b0bfc11a412b8256271409289c68257) (ReplayFast.packedGroup 6 0x32a440f82dd10b11eee3e382e70f7518e631c8d708d7b392471c86bc9c9b208435f4b0790a22c1c351470f8e1e19c40cb86a48e1f06640cd870e9c97050c0aa477d9c3a1e9233fc67f05ca0bac3be47e18fc20ba417386989c930ba417386b29c8f387434e4e159c2a14da1acc3db06b119fe33d82e30cfd39163f482eb0d45390e0578b3a99770bac65d4e41879236926e2c3c7169d347e68f86b705ba1b4a68fc2eb05be20da671c78105d61a0a5d8c1e9028221323bdc2eb05be1dea368c6d105ba1aca583c19b0e1920ce16f88329037206c0c881970dfd206e38881930f5d1bf637981930ec5194617482e70d6d01e617680788c7306440cb86fc83cf079c6e244558076013a1c8c7ed07761c420e8c1d110c60b8c41141d185c2338a0a3c147072a11540e882f517620aac21f833486bf0ef46ae41d1828e0d7c0e883b507860f141cd886b10fe1d3c4238bf9032e205a0e8c35f028e0e541fc839b10d621fc31c8b070a5a138c0e886e51a7a033c023865086bf051c1de8147072a0e44067833b06be1044640813d0a0e075c6d483f91036208c31d88530e5a21741dd82a106162acc12e82dd17ca064c5c887ca90370fe468f881b171231041388daf85ce20da59fc19d19bd206e14c8759854e191a22ac147072a206c22a81470eb22cfc6d74d37878a34da71fc1ef156d2cfe068839b112e1d3c1fc865b102e04cc0cb8b3e9b5f051c1ca8c5688ab051c1ca8455103707bc5a94455828e2abc71f81e303ae320419d8411072a215c12b8daf07160f2462b8df3103611526d7c411028e0cec71f81e301b236ba71fc147156f0e545a9484f85be0bac41a484b8e12066c34f4651872a300c5be835e894f129c3ff82990fe911565c18ab70a5a115442546438bd202ac057865085230a44321884e90a3065c0cc866e8c73191442882a10c71191615382990c8938f617386b49ae31c340c987aa8093078402449cb876e35c237bc45f05a9198633089cb032a066c37b4e3b8022034a71cc2eb103d32fe65f88848eb30e6c3ac4e3784be0bbc03c803905a51a360cc868c9c3f097c1f74b3f81622cfa6afcd5f0a9d37c601f8c549bdb1a34185868e9ba705146f8818a9397066433047d385b60b843e94147873a051a4b3c03900fd24761858c2e828f10540a38d9a83eb0eec48e414783ea21ec37088130cae38443ed814518c6219c5598147111a0b7c68b414784be272c0a3884d8096004a31bc1331671148612c884c87130bb419a404585be0112148c2a1053218da0fac4151b3621ec1fe8411072a195c1508ab30a562ad42768521111a0c2c1488c7b156e259c0fa819d079205141c4818b07d201c461345219026195c559853709760a842908c1b033a31ec66f830315261d2a290c81308220e543ed81a115720f2409e85211522141a6dcc145031600fc0bb4a2181b228826cfc45f184d05d601b81749b2f06646cf4d8d8072013a4ebc21b13ad361e0ce8dfc9aeb087c6ed4515827e2e5c03885149a4f01d4636c13f19c906060ca818098cb0bdc19a4aff843e0eb2205c055026e069c57f840a9897069c55a854d18962c32630c0551ae92bfe24f8aff0952312e1818d9700d631325f6c06d05be2fb2622c45315952f5e0bd8a5c95e30fcc5eb4a438606290a27ac4f5057d29860ce8be291ef110c08f451794ce23dc53b8a6f12862354530449185b22bc21a0c0c9091604cc28b8491068130260cc80ab036d23ae0cc88ea8a2b2d2c5bb439385ce07641c983d507ae14546224bf1987631b25e8c2a717a12f4e07983ae823b0f1c08e4bd198762fc25d9c0fd03112e3659881871b1d2cc61df821d17ee0ec41a183d0964f01d42628b8c95df117c6c3801295cb2d2c1f74a9581e637b2549cc65171a03dc22f407d830e01f246ac28f11a92a4606c8d2683b706ec0ed495381a20f144a94a8d876e3562544c50f17a12a0e0ca8e1e94eb0f041d74a63856a088248dc055123509e61538278929b22c44a64a43853a2cc24e4c3c7023d1e0e0d1855287270edc1c944598532116417487828a230edc19c8510936b04fc68c495d9b722dc24adc2f518c1239e17a832a917b30cc1f48b8e8f070a6461446759162252a262c3ed08be122607e818e885f064c0ca867487030fac1f383ed182a0e3a1bec1ed1b890dde1d281ef055e10b421f844117650d061cc8a9884930f8c1f282af15dd07461748dd283730d0405b836082df067c5e94151845e005c0dd83850912077208dc783070901460108027117901160368d08805f054c62f8b23082201140178051098a02dc08d820907460e841bb837d168605440b9850702de36bc13181d103720924187c31506590926080837d06ee0d9c1878915075a04544738a6b145e092454a842f152109260538a7514c6049c124411b808a13141c08210808b131462f8b2302a2054c208802f00a205cc4ad8b43008a046c6dc81aa8c5f0c2c317442f870a131c264846109b62d846c6890a808b131462f8b23041e05440a98411005e01440b9895b168610fc08a842f008a063c0d5495b877a2ff2116c22d13692556099875090d30fcc1fa886891cf0094010802711cd24ce0d387ae9253340436d491985160a2452148b191620a3c1448a8091632a0c1458a8c8493007c1248b26915b09743f9450787de117e13382650025)))) (q (q (ReplayFast.packedGroup 6 0x3aae1db87bc9ac303546b04bb1976206f26bcc3bd01be35e40dc45f39d560aa414e85f29d5717dc15087329cc32e1473047b19d4e1d42354ceab0d5206543d84e899d122252758c65700aa21ea439c0fb16b1193643980550c9908e60e982389d5f074c1d941d583aa004a756c0f902313aae0cc81910d2d3a660258e989d530ebc1d8834904413a9e1dd88489d4b02ac72c4ea3912a0edc41f4ea18d1e2a843bd4e49856639220eac45f03a93a7e0d0877a95ff2d2c57f80129d3b0ee43324b4f9c6e2132417c0b1105d184e581861290b7216c16d82e710690f561ea8b4e8d831b0417482db0da5388671082e905be1c92599cb330d05389e3ed83b90dfd388633382db0cd534163ec82e10f951ea63d482e10f4533fe67f8d0493af21341df89d6811f02ac047482f815619b23eec7110772204a39cc7dd0f7e0edc417440b88161ce26e7c4bb1c4d1dc61db843c8edf1dc40bf87ab076e1e823aec75d0edd21161db83b90e312056079806b1b9d19664228659102a1b8c71088ea9d370edc1dc87029d332d2c70f4e9784c62b926c5c1eb1b153a5617387549d2706840d187629d230b9c4214e8f86060f2445e4e8d832e202a161c2c319c920be34b86190f6223ac3df4803905e0b9c42a445988ce1d5c29484590ec91d663ac8802964f0c0c5934e21902a068c3cd475b88ce0b7c3ad81a3034e3882735ce6b0ea13a2e61688128a470bec291467f8cfe32da744c3b90e893a1e1a1895707653a1634480ab0c293a0e62587a08eab1d54539c1a703461e823aac75503421d9a512c3b90ce523e653989a700ca250a083ca2513b6041c47c41df83be0efc4e2c21b138936fe03a82f304ca087c1694c5386d60da45054c1f903206443ef481f903e22725c5c903151608bc53f438f869236fc5ab4345868a0e3a3d2cc5317151dae202844b183e1542294c76b034e14a43d24d3586720d5a394c729076e0ee438941d5843e07520e5c1cb1155207e1db88488e531ca41dd881e80f3003c03c47579a6a06840d187569d0311042184e5385da324a36bc6d71ca539fe690854a9cfb2a3c51e80e9141d18c61dc86309cf717c42fb8bbb0be539e613187c49cef019449f467f834619fa73ac34f02a11de63bc81a30fc539ce22884309cb318cc1db865690630b944184c8d827e050c6df8e72969f0fcc64647079cb21c1a4ebc1e513ae2d3a312c6430c4938de10f8e369ce70fac5ab81429ce31d440cd86e6848b09140094e6f81fe37c203cc21f00f12d5e10d8b569cdb219c581888c9a5f34bc3a583bb1085399e73385fc9cd70ee444e4e6985420aa44144e678772195a732ca49143203944f34e639c9625460658d3a885f10bc4a8869693431b8c44787dd13421e6a07ac0b501e9379e3ed86570f32379c43d4d79817e34546bc4a699cc60dac1b68a689cc727ec1b48a069cc3313c72f4df187a20eba0b3c1671be1397e5a583ae9cbb003c0274825829e2092692cd8d18a9340609f850690fb21f4185888e8c5f34043174cfb868a0d1c426462f8c5e21da676ccfb00d11b0642e82df0d8122166768d24904f209c16f86ac909f213c35a46cf85c60b7417586ce8f6f199c17587128e2f1c5c17582dd0cd51c5e33282df0e2d1a3e3db82eb05ba1a3a3dbc7b705be1a223bdc8850fca0b7c34c475385be0b74358467d8ef619ec16e867c8dd71d9c17586788cef19dc3a9465f8cbe1baa72dc077031d33f628784e306a60f6c13b4bf185322fc2456c2e91159221617582dd0d3d217e42f8cfd05b622125cac45d172a304a456c2db0d3d1ff63fe88ac96b3233c0c741e783ce2b345ac4e598332065c2ec4e55815a1c2a719c0ab0c4534f6099873691b3066446c49cd986235444e64c8985ca3522629c191032e1be25c5c70303261e8246ac3c51a791b5e0cc81970ccd19de0cc81910ced197e0cc81970cbd1abe46a86ae8c471a9c05886da87f71b5c644862310150e4e151839282df0fec0b74491853a12425acc1e717152a461a38a9084930e9412441e7867e079a028c02300a121a61f8886889ab0bac26a4aa5824e38ca097c09f16b1001e09780068fef08fc55240b3813e02ca36bc6a30bce02c436b468d98a61a3472a46fb8df61c140c987a28df7065c0c886fa8c271ca40cb87f68bbb184c0cc81910bb91c1e2ef819b0bd91bae33c819b0dd51a76383819b0d391d4e3a981950cf1184e2ef81950c25395e35081950f51395662987a497df09645f74e538e0a066c34d4e519ca21a640cd87029ca3065c0cc86649c9b39343d081950d31393e3e581910ff139360cc81910d11332e0ef8ad8871f07541f2838e9987332c6614e49922a29ca71ec1a314b91f1671c8bea8f0f1e5c17087868f871f0c16c87c490bf33f442f4e19834e3862456c8ad0fe138e60f0884c9b5f345c0ce89b50fe535c60cb861a9a3b0e743ed46939a3a1a4c0cc87aa904b20941f74d1d832206543514d1b9a363472676c2db1b5d32fe43b82e3105932a63ac865117bd2cce16f8792906709741858cec8da31b4417588328eb32ccc3ac885291ab0b6435848219c9a208471e46518ca223524d1c77f05d61a024d0c19517d9267e4cf86c105ca218a4cfc2e105d21b6a48bc3fd07fe1e3246ac82305d61b02463c9a51346231c4cf89a111aa245a437c86f197d216620a817a8f8f) (ReplayFast.packedGroup 6 0x143c1ad81d90ca20f5434581ad0f210f9e04485dd076e031c1fc8b2f0a5a143c1ad81d705562ebc0a98c4f16b219841f345dd876e02240638b2f0a5a143c1ad81d90dae1baa1f3c1a9076e0f5420c82eb0a5a119c28788f504620d6a03dc13f172e1b6c007807a87a71afc0ca87c8872f345c391416d9b822d62044c1bd0112210c0a4c1bd011205b41cb8149196a1a1c04481bd072e052465a816d122e0f9a1cbc1bd01121a4c6358b06829306f4044814905d61b820a4c3970bba105404481bd0292268c1758d1103461b1c3ed8bd50bcd05260de808902da105443d83f10292219c68883d30ebe39fc1e48b631cf117760de808910250e5e0a3816d18e10b3e0a5878882db02240de8813037a1a3404481bd0dc2388c43d8e111cb1022e10980f307650226044808b0fda066435b4089872e022c044813d059e012c2ee8199032e2d6c21d8c6b0e0e19a45598d170cd60bbc12f8e9902da1e243e28aef105e290c33645dd872e022c044813d059e012c5ad843b028e31ac5a587070d3a352c68b852d1096143c177825f1c3e309c0b6870f0f12122c73c8aef06063b121cbcaa901150b3e0458089028e0b3c635870717a21b5a167c5dd17a21a2a15dc3fd17e109de0ec82768117022c1678089028e2a8c638408b8d4a022c1678089028e0e5c638408b85761adc16786a5011204f415d814718e20b7c04583c1023203e45a7868f104e1dec708862c8117051c5978537097614b424b850f18e2181430a8e29011602ac600879a8c2b185464d86f88c0b1dec38180c909160d5430287ea8a4f0fc429346a5859e02240a3865118e10b3e15d8089037a1adc167868d98d634ba167c147037a1fb47118e59015638a215dc089028e0b3c3468b2f0a5a143c35286cf04be0b8c17585e5027a0aec635804b0cda26cc2458cba85772cbc29b84bb196e0aec71b81a11c5218dc5a0882f07922d8c42642cf8d4a1a3416786a501120e5e68f8ae9027a3a640b687891cf10b3e04482cf0782046407c8b4f1a3d0b3e0a38b2f0a6e12ec296850f05d604f41db82cf0ede0e5c1ad8353066e387c20880c90ce11dbe0eb8c5a8dd719443dc46a58d4a0222346c68d01111a96328868d876e1a1e0a38c708c0b0cdc2088e1e830b0d0c42b415f85d60f52044c08902be39446358e4c82bf022420a815f1a222aaa0afc4151a220224330839d02be0ffc20c852d0952181434587af032a04dc7078abb1b4e1a9461c83c9060636f4079818500d6313434f830b0d1918161ce83ff17e21a320afc65f18d619da044c39d082a1a1c375876f0c0a0ffc20c852d0a6e12a425d8d110346057c0da808909261ef2302c4150cf62cbc68885370eaa373c302476f8dd61a1c1ce8415165e31c429b84bb0f02068c0da8d11073a2cbc29684a9076a06f46978db51d091bae343839d082a1d9c59786eb0a561f843bd8d111d051bae3438767073a06f45978c710a5a3a6c2548c6b0f421dbc55d8da701e60f246de87ea8d0f20cc1758687073a338c1ff84190a5a12a40afc15f078231ac6da869482bf1054688815e8d0f0e7420a86eb07fe20cc17587e10ef61064688852b18961a1a419c3b7073a31c2375c3b7073a1bac63847d181e62a7a3dcc3b718e11ede41d83bb0e851e6e2ec82eb0bdd1e563db82e705d219923c8c0d112b91e261a58e0a8d5f1b3c357475385b21d4a39cc0d111a90dde1a48b56849309241bb45218536148227ac2df09e90c660c883188db708846ed4659969e2cbc2958ab50a5a0fc45518c710db61ce46c286830cb21b4a39cc7d7060e3af237ac3f90fae1f2c20d86168dc71adc6c287bc8dab106c32b43d587aa29ea262c13f00ea131457246cd8bfe1c52318c1d906b5094609382508bf317e4318891e8d73097c42b4697879235b2342c3bb106d05de06c81768cfb0aac19a436186ca08341b04659834e2eb2326c19b0e3108ce17582328c7b3a8433e4619843a22aa308c959023118266f78047180603e4643442f8e5a18dc3e5440b8c6e1c7a1aec95919cd06f60de820d18ad0b3e3bd82cf19be1c5a167ce9f0d1d057e1e9835d0816348c21788690e4218242a384e90c320fac1f6842f10d21c84304854709d210f4256845b1a42057c31e8611034e05fc2498ac50a9603cc035830307920b3c22183ae8c331a5c3e687d117fe18622ffc29f1999102e1ae83d30eca06a4390842f02f6228c4ec86590e7203240af86f5081617fa1f3ca7b17ca0e7468d43d386ba0f4c1ae8d2302822d3c765435d9a460f9c0de8c5717620d7231ec63d10aa38643c443d38cc234bc65442bb9b861ee20afc83902be1b8c36a86850d9a1ae41f981a718e5057e69082bb07e614f424e815f0f2220cc3ca415f826e069c5f6864d02bd0aee4d0879b111e21f41e981a700da0aea765c6611a5e347c1fc8a7b073a379a75fcebf0dfd3b260f781bc9d8f1d14170872c86bb0d7422a4ec58bda198c27e870a98eb2b340de4747878631d22f9c5f30e8d029605280dc9933066464c4ec392aa206267cc19719f12d6609f8b589d83208c1dd872c9d7f0eec3de4ebd8fb21a5427e86169d77211c1db889a9d7303940ae483990721b5416e86b890730bac16f88389d6f38e45d746db8fb2065436d46118f221a145ff86109b57037c62c8daa9d6b0edc411451183b21442759c3b70f01)) (q (ReplayFast.packedGroup 6 0xe1231dc06500b62482275c52d0a5613dc55a868c89cf25646f843318662292a034c06909ce17b2198c919127a0a1c49c40678856109c1d1814f02a6016c0338209041a0cc2273c1330bf90e2639681330ff10cc607081ad19ca381c6c680750f8a02541888e01088a0cc431f864707120ea223ac60b034618821c4c653052e18ea198c3110fc20cc41c4862f075327a452580e514350e2614f829b10c50cc618883890ef231ac1d4879b066211d44cb8a4a88eb019439943898f16068c3ff40698266189a033c38900b610ac21383a507460e540d48209041a1f1418980670c021e9a033c1a90fc21d843af85290eae1d7419c8297177e325427384eb0a2611d4245806900ce1ba405880551b921d9a3f0c9ad10ee22c44a3894b115e252426089448f8b0be419a474d8e9a2532399c995118a263c26089908e4f178c3204389979e016c0a9842b084e0e941d181a907a2035c07f838906261c9c30085290eba1ba414f88d68e4f19844d68e890ca61c9c51588a917c201944c547278cda1ccc290872687133654632838908863aa23d3c9ad0ca51e6e69e88008f2304cc67c42c385860cb23c4c451157d1dbe0e982208eb7012c57247538c7e338237ac3c315791bae2078e728dc71c3458987428db7051c5a046cf82661d2a0eac1cb03a91b3609981f48cbf02bc6ab4129827a103c32f804b0cee2d6a05ac0b5025211a2357c30716122c0a356c31512b519f617a867c855b103c15646a787860cf430c46a581561b12345c3491aea21ca209c411082519ee1f989ca855b1144156462b81b218aa32fc13d0cbe03740658b5a8cbf04f4334865e8cef2c8c6a64669827a2d6c0238b431a99197e5e780dd81ba05d60ba8d4c82e7073c0b9464d91021132315c40f07d20fb45d2451187e60b9c28845dd9abe2e1a2c9c6cf0d5e1d4c4184413993e00dc6a6437999ba164a024c0491b45079622c83bf03ca2712003c3e7082a0de40034383809a0f9a003c34d082a18ac1c18007052a0efc1968e61073a17721bcc17b03be398a003c3e7000e272417f80970072032c4e6400787ce01343158415000e0d34196837907073234691437986060efc6b38e60800f18ac20a817b077e0f9c1a681df1596392c1948b851cc2016c5a58c8d189e2d0c5fb826915ca104c1bc838306ce381c0d4839d14de250c53b8a0514ce2974120828f000d18b61df8ade8c570efc1f384151889164e3f982d90fe916461798d5515dd072e0fe81ca89fb0c4c63344ed882a207431544598d4a287a20ecb211d1e10721f3c39d082a0f9c1a6865f08b21b3420a83430d8e2fda22cc65f068610541f383bf165e14b429584f7156a11642c884530c5a371427e84ed0cee1a2c72b86ad032a1e9c12d868c89db2cbc29684e309da19ec334459195521164597852b156a197c1a183e70b2213b43d78c6906060cb415586f48b232cbc29b84bb082a06a41f382230eea2b4471281b3168230e404f817b14ae16442c98aa48c5b116432f834307ce0d34330862d09da389c638875b187237b416f87d68c5b1164599864c88b3197c1a1841507ce30cc31683c904be2d0422c867f83ae2bca32fc67f07ce197c09f86918cd621ca32fc65f082a06a41a683a70d4e205c6d387ae8cbf10540d4834d074e1dd45688bd68c9b197c326467f882a0d3433f86cd0d2210541a683a703521a9c330867f16661932353c17b1c791a4633f841507f20d343ee86cd0cc229ec35382df101119fe1f38415077e18641f4834906962e3c1818c39033a19fc57981d719b2116233bc6770332064443081a3175a1a42366cb590d8f05ec6e046bf950a0dbc509467f894a0aac33f46ad88ce1a7c5d686788d57320c7478c688d4b03f466a46979a2e1cda347cbff0e6d149625e85248d1b369434b8c068cff08741898b7a8cf71f5c71687ca8cd319a43ec466b81f62cc2334c4ed1b4e0d0c44b46598cb20b6416f866c8cb31cec172866a89fb1e4c3418797060e13f4307464d965e14b45fd86f28c7b097c316cc33171e17761e487fa89db2cbc29684a9157605fc1e480f317950f9e1ce83f3069a17741f38b2f0a5a13b404480c708720fe4561852b156a179c21d86e287cf0d3404480c707ce18f41a685dd07ce2cbc29a85090d6e20fc72c85ff105918560eb8d3489db0e741a68089018e17741f38d2f07f22b0c20c83db0a5614d427685090c9a1854316819b0d9a17ba316c5e10c5a19ea326c089018e0d3469783e70c7b2a8c1ea462d95ee1ab230ac64d0d6117761ce85dc8c0b03ec70345dd87ce177430a8089018e0edc1fc8b2f188614ac55a85e70c0918561f38089018e0edc59785370976185428f83d48c2b0b8c1758cb70cfe337c33645dd87ce0edc04480c70d560f542ee83f9076e310c20c852d0a56143c55a835b03b2179c34546058112032c32c45e7878204fc5ba80fb1b0d0f9e1ce83e70112031c2f383c107f22cbc302862d0a5a14ac29b8b4109522ad425d83c90cd218545948ac3109e37f46bb80f30c7919a61f38eb30d6e1fb47528c968c5b02242f380cb05da0f9c1e08605168230e41e48303180a2bfa30ac089018e0fe46388ac31c9a0cdc03d4605833a1e443aa45e78112031c69783e71ca20f54597852d0a1e194468f80c70ede0d6a1f3c39d07ce02240658e7901120edc0638b2f0a5a) (q (ReplayFast.packedGroup 6 0x260200bc98111b627fc11780170fee136c26c84c9098611846be81db00562494135808315b50006002820713f6236c105800113f101665af8058800327fc117898113fe08fc1898315062e0ad412684d908ee133c2308059044a00044fe82c90432073c4b580a100dd0166015822506f100164ff8a03000a0c7c4c04005940600144fd88db1302008400f89ff00b201f44ff824113de049409089f713d6085c26d84d90992133c1d589fd037e08a46bd8247042a0a3c4b582b5124a061c592407d940e27bc010801f13fe09040938d8109ae133405180a7034d0016501800500fa27f44f7812702420744503407d93fe090412984d9099e11844f789ff024a04844fb89eb11b60e14624853f056a0adc041807d12d5094e4ff824d0452236a002c00511b5085e12989fe800b27fc501824100420014492801b014e133423784d70a060934111822f045227e44fe8aeb056a0c341448201140100164c0802113fe280c12083ed097a04bc00284c713fa08a410b44c79b22081c104832d00b6281456e81470b9d0fb64ff84d7049a08bc1c2c20313f10de64fe8219810602144b58039187907461d589ea8373073c49241a792d600fc492419f8372036a039cc1b15260674181844a8017267c0e8800b09fa33fa005c1d100e6069c1c28073043210ec1bc83ed10be067c202813300162a54611438580e6055c0d4838506f20fb40cf807303a20de4202834d077e0864080843b0266032461189cf079239821c2c07303a2069e263821d077e10ec0d38385079222f41d8830301e62c3459b817e898f01cc0e882190f52379461086aa80e71e1c67f81d1133e0efc03984331889130625d86368927273c0a98a2c8867103c0bc813d08662d6a243c14500ea306c0c7819d01e61e4210cc21903a1118e03a8b988433086476383c7188a267a225c1471871086610c8ec6886719dc0bc813d136618ac6cf407380e6099c6c7421999fe10cc4cf81d10432349c6828047078e27241c280cb07922bfa219c99f03a21e1c10cc047081e381409e8179019604b473182191a610fb63e987c2870b101421d81a70896153c254817f102a124a1b6c45f10ad0d8e3118ca686bb17a431241e780ee079a1a7c765000e1d7a0fdc74d0ce90776164822082ef0f14432416b880a05746998b0c82a335cc6fb412397fe02ac709411b828a0d746dc41098d9e204a033c3ed07ca05da029c1330e8100b606680128033180452e401580a60db400c820f041200540a98642802b042407280530412083c1b6810903f60064033812302a200b408d822f0029046e5068a8702d601944a4402d94fa2824032816b1289005600a802d08ca046c26f87f714f905461b188fe8247282c540816b00ca251a08dc463098613240dd838503ba0d9c5d3405386da042400c805312062a2c5c581230236278c1a7802d040e119454284df1bfd014e08480e901d60db40fd80190866054c46989db02a22704117820702d627740298dff12b2136c1b384868867277c0178a0c86db082c084801902460db407580e902a10db6106820b021200644f180e5069d046e072811a869f20c450941518c762702091c1530031042608481cf02450426105820f040e04240178a3b11da28d45208a3713e208fc1b6868d070a02b46a984c68213273c51d8207041e082c00c81fb148223b451a8a37002a0d3c11781bb02a207741b3836d098627c4231816b12b204245b0423b887e08ea1b1c16b11b907ee00c806702f5048e51e8065126d046e07489e282132f845f380528033046c52b88f504162944117820f040e2974529823f037637fc26d84c9098607ec00c83670f5a2c8c4ec406780ce042408dc1cf024504260338a570212335c47a89d9041629445b0822f08c6130c107820714ba294c0dd80188213019c017811b072a2b5c1898a57145a23d44fb8a5b00420422091ce7714b1046e033811b024608241068a5911ea295c52884c114a5048e219840f1039046e1078a5c80cf054c0334109803a048c02c406782f2019a083c0eb1475019e08d805b00ce04241ca820b081a081c2a0839508920d8c1b380bf022e014c08386e3069e03ac51a410797c2041c5148a271cea239208dc109023620e431dc9e10c7601940b58920907303ac51e8065126e05e4030411b821205e441c863a8213019c1d1806706ce240c4f18a410212039450988310236081c5424831951e2074032816b129d046e481820b1516046c53f406780ce10ac0bc8153106120e607380eb13e120c607088271062273c419c0e713e120c607480eb1381209e50989e301ca2902033c17900cd190e4ef89dd11a6276c26089e080cf016c07080670846209a033c64310620134033842c9063038402d8427104f207473e8065124e03a449b46438c460ac43118451066a0bb4187412b82f2019a029c9df138e2774469892113b604ac5f080528c7718ec4f045e98bd2190c056880c903b2a3c032805b129d188e31180ad1c66203a3fdc98d01d2260a3fac743015e1c323f5c14707a91ede42287b68fc30a7464547d18c5a13f230cc3bf0c310fae5cb83eb1bb51e9e1ee87d11bf918b610e862c8a93255c2a443c3867a32041e188aa8ef3344c2a7423187ea3282089c3f30776143c24b850b116a08c4089454583221512399c39906720dc2346c22f15a6) (ReplayFast.packedGroup 6 0x87430c83e907c60d2c5c680a5023605c211fc52d092e0ad468b8b59086e0b7c07986711a061b7a0fac19b03e214ac55a852d09ee205c09e87d1035e333c18583c9089606740c48c5512b201ac6dc82c107c6084c6f541af8a6e12ec29684970e7e222c099819719be03241dc819d178a04320cdc19b0cd607c42958ab5082a2dcc0ce864d061622420cdc89b03e214ac55a83f9028e105407d85e716e60f040ce8bdd0c9a1b6c181830b0792145404480c71886397c41a8e53107906060cd8383094e0604003815f19a614b42958ab5047e07d438181af0e0907d627b800707ce0e143b381f518ee1e820fac46303ea1f921c2c4f707ce06bc3b48c770f46118c0fa87f2847f0e0c0c0819b000e1f9c0d7886283eb2dac0fa8a9c8303066c00383e70fc601343ff81810fe1066e1f3804d073a066a0d7c3fd1bc60a645c4419b87f21064005819b0a562ad40af87b9000e06bc1f38605047e13b43aa8ca316820c0c1e48b630b2218ba11fc0070eaa1f6459587b4835f1c643768cc90e29066e005800702be06441fc84190a5a14ac29a8ab50a1206bc0cd8863047e18143ab8b2b0f8108fe3778cc90e4506be0c881af0e3218143ec41af832208fc30287b3035e1ed211fc713035e1c520fac06b04260faa0cdc3b7047d06061ce839282bf06040af834d03360f9c0f885370976040420a809303ea1a643588d410bc107d62298522833701340c0419384be377a0c0c15f020206040cb819303ea066c3ec877d0df507d63508e470d35066e09f8181032e129c5c1852d09c6002c0cd88630ffe378468b87e709fa20120cdc181032e129c5c1800b0202066c3f88b69073a33ac1c984fd0fc5066e09f8e1d1b5e2f720c0c181028e002c1dc8c708303002c1dc8101073a032400383d5032e2a9c40783930fd9057e064808302020d340af83e7028e066c1dc83d500160224597852d0a6e143c25d8355066e052431e8cc082bf066c1dc83e7028e0f545948e3b165e0b9400583b90a5a14dc28784bb06aa0cdc0a48cc10d7220320a4c26b1675024e0a480c701260f9c1db8147030207d40cd815e83eb06040a480c701260f9c0a381f50d42065c09981f1022614b20fac149018e0edc59483e7028e04f417183930fd61b5c33081970e1e0fe40f8841118862b041ed89d30d3d06060a480c701260f9c0a38415076e2ca40c0866d0ce20fe40f882e30726104453d85350dae14245608277168e17cc192418187ce0edc0a480c705d61fac6fa819903e214d428485ed0bfe1a72049c223082a2c1c65a80930cde1c343fa810904460fc40db84b31a5e142a049c3bb044632d45838149018e0fc42a3843d0a16120425d852d073e00a40fa8181012604cc3b98bde81272c1c0448ac107ee10640a3838501250e7e3518de503e21a020c0c3f103ea1aec0798b590266201c40587ab030207c43af402d878a00b47568012870b30341f383fa86f308841d940a592b202941d843758cb60e6432b4119817e04621a3c1ff07462b8a19fc8f307b6089a18ac3b70f310c3632b82a110f507ce17a82f703e50b2e40988010eea205c1cc8d60859327444fa80e71cc9000e2f180ad00050a2e3a28133101d09ee14f891a84ef09dc13d428185020a2c4bf80eb130d0a2e07380e513350a064b9897101d225f213dc5d90bda02bc2fb4277905e3954331426b832e0ee424b8dd51ab509561d2873884a738e46c44247876e0b9c11fc1d919f9047e065811e847b034470241af88760c2414b81ae813b0ff420b85350a1231e45e18309013a0f341e58031064504a60bc8128847702c40a84033880a00ca0cfcd15033d08a61fe87e0844f0b9c13b407984ca01e2112c157000d086616d8b5c842f0d1c510408f8332023a0e5c3490395085663083df09e507de0d087a683e3051c59741eb881e05e433441e782f2374a0eec06d09562e7a0edccab0fb1022e0638c42810b021435d808b09a905de0f18bfc814302840bb412183d608ec09041d1843a0efc74382f10a6232346f9837503ce0b4a0dcc19b037101766d5805c839f0e7c6d441c583422062043c4f119d101be03782af0cb901be14a81c50c8e0ff40e786571c7e105c296853508fa142402685eb00de192c2f5829504f60a045ca862680df0ff420b85350a1214b427b806f09222a740438633044e32220a4c2230291073e14a864707fa07140e784170a6a1424155804d0bd60d8c1728c78839f051c1c141c58556194a0dfc33f06c906e617583bb0a85069e53486c2829b0d0c5e941218556129435640cd9cf200440658e4a814f0b2c55840a3880e07dc6b440a1867a376c066814d043e004a042c1d7156d01f60d0841c80df0ff40f88ab70fc2084c57a405d81aa000202cc2f7175500d60d086da8067065c09981a3184500ae42b8c14802f1d5c1528600800b1fec4d8400380aa19e2000c001140200144ff88db13020c8400189f9045e005c041808512d6086446789fd056a08f42928c48802f236c4ff800313f208bc0008a0113020c8429f846509be0952001c003040627ea001c8db13020004500800513fe005c4fc8003044608a44fe81c5182e077415a896b010a0264015806f006600d402e8924805711e426f8dd8800727fc11f89810002280400287f709b6136426484cf08c200ac00181f9051606e2015c8db00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x43e5cf859e81c734dc2e940dd892e16f40de80c7012234dc2bd40918b5e008401281970221022e111852b156a134425484970b5e003c0108025076e024404583e70b162a846418599079203742bd819716dd03761e080fb08c63aa2045c00f028e134404883b7095216bc0118025173e16640a2808b01ba31c4175856f1b7e01d40c780fd1a7503762d78197033215ec231856e8117003c0a383b70a562ad429785af07e216ec6ac8197011615ea052c56715661712050c1f1001d02460138021076e2e8a040cdbf15990146208803b06fe004a007c5af00a2003c0fa8199004600842ab80ab010215d464b84b308fa0232040c1f5001e01442ab80ab0332175c011802102f202042c082ad0dd615ec14a857d05d20964139847f0121020600780510aae07d45b684830a1a17fc2be405183ea06640118021004a04cc0408051021e10dc048848109722cea040c1f50156159a028c499096e2cea007c0510142008c013800f0b8e020423d8b010582170a040c051001e02840fa85c705be16ac0cc8023004202440558562801f16bc04081f5014a037400785d708a2373417a85b8801f175c052833d08a202840078023004e2d9c27f84ad0dea01ec08940a58142172a040c1f5014202042e480a10b5206641e085d708a2373402c82f50b6602942dd40818bae11440fa80510046009c010808101c6169c0cc816d1b9a0bd42de825b09ea02ac2b2416d83320b7c0118021014a0a8424180911b9a02ac17a855e81c70b7c2eb84510046009c01082c109f6134c6e682f501ba16b45d085a481bb008c013825d05be0084012819903ba34241ec84f5033a0f240558cbd0c2d020606e82df004600840cc808109fe120c04880ab0782175c02c855c8103008c0138b670782175c2288dcd00b20bd42d840518142003c011802700a215b42b882bd010213fc2b484ad01c602842eb800f02d90146050800f00a206540cc8595027e21ca028c2e50142008c013802100a216a415e84ff09060244056855a80a302842eb800f0046009c5b680af08f6120458081af09720af4028816d847a05e40b6405180a206d2050c0a10b5d02960138021076e076411884d3046502860528023004a07d40cc82e516da11ec241854d173e08842db82a10b4202842e942a187e61dc2135c13f047f03ec1e08b9716ea0b140ce8bf5076108860118025014a07d45b6847b0a9a2e7c33585a083eb003c2b9418788a2372a052c3c10bae02946e585cc8227008c01285a1173e16ba071c00f004600942b58b9f0ad903762eb85a30f1216aa052c4510b99021e0118025173d003e2eb80dd001d02060d18023004e0af45968bac80a3068c2c6400f80a20084012800f02f2238c20781791ba6061c040400f80a2044c0528087001e01340138021004a0c440fa80e30162230c46688cb030e0eac464844711a1038e2ac81a301c507d62c0858f0b86171c1858ce0822731b402840e39cf61d4c2ac40a580a207d4693408780a202940438d270b51021e05285890b56009c2ad80870b4d02962d58051004e05e405285a9009a156c5ed85a4814b008c010807511710206011802102f222e2028c023004a01442d785a10c52100c2e240518b9a0c242e2400f801e0084013826b00a206ac47e4051804e003c01080510102243a028c021004e003c1358051035623f40528b2511660e14485823f051e24141e88021004e0e1c1bd88df121a03a44774081870a0a82007c76d070a09ac05280210756003c207840d035217546c880e30442044c592808084430e140118021117e0aec460400f87562d8c0078163970234ea040c39f0725003e13580a504421dbc007808102c50e7e11f8021088e242414788b68727008448088fb115e0a3c2e183070b81058e1c2826b0046008445f88c1088e22ec0b188b8870b029418842bb888e22ea150c447121509ae010802518d603ec0a988e2847f169c0d0859a814b17342d78023004a118c05241f5808e10ca0d7c023004a15340d785a9173e16720d7cb010046009c15e419b9696376a052c5a1173e06840524171973e165a089c8e112220dbc48340dd88a20ac43e240a5895a155459585c480e701cc44f812900e6227c702840f02f204f406780dc80e701cc3a7881703e214dc25d8b3f102e065c03980a5037a031c08981f10a5a125c09e8189136a03cc43f88911a2e04cc21b810c8227044c0f8414987761d3a089c6e500e6205c08981330e9d044e29b84bb00e61c3c40b81b70156196a039c3f9028e01cc0898089018e052420c852b156a34dc0cd882b0bce310a0a4cd371135044e039813d0d2101ce026807303e22244435852d0c8a33ba045c3f90bce022c63540a58226029460d819d164e112a052c0a5102e1cd40f885370976052432a8c9b0dbd05260f88537097614b40a486c8822702940898734823702c45d44113902e07c409e81af11360294296819717f60b6c16f886b009a1b22052c1f1102e04f40cd80a5022606bc68b885b05ba01344274113814a066c0f88537097614bc40b811b03ea05c415081130bf507d61db83b90e3905c640b814702261c7415d8bf30e560134338411383e214dc25d852d028e04cc59d8197019209ac24381130d69046e1f887491082337c0dc819d136a1b7a052c19b03e2205c09e81f50e1e08fc0d7813d077e) (ReplayFast.packedGroup 6 0x49404281bd111902160458741112607c429b84bb0a5a125c063808510122ce46d68197033a05b408680f316e21f5a042c12501161d04016889303e214dc25d81df0276067422c8d39010904ee6d68808824b049409d80c90e8104ee449814703e214b409280c7139200b441b804d048e2172092c34d112607c4296850f028e00b409d833916520d5c092863503ae30c209dc13d005a224c0f8852d028e2244208834307de04941e0809d010e2174123883705fe04bc69d4125901214dc25d852d092e022c3a08b39077236b40cb8cf10fad037619e83bd12ae0de2046cb2f0a5a12a455d817f07920532029c1d906b2089a016c0dd00a61b4c0168449011a022c188862f133100b6016888d1122049406e87410f260d0440441218732224206ec809024a048402980dd0da61e4c32580ab161e1e24317412580a600b4094805302f211241b183110c5e2692090c02d111a014c0168121025204942c980dd110e1b4c41b8793054212ec6b58808824b014c158830e8243014c2248593106e014c22480dd054212ec4438809076e0fcc029840d0da635ac64c8cc70f2606740f387d682230fcc1db82a1159e2bc4573845b07ba3ae2016c12101a20f14092804b022200b2092c12100a608f4369885d10e21e4c40481250c95014e02988928243014c4498d2d04920374369816d10ba21c4290864a810b1f5439e8637100d014e042812100a61f5c0f483e70f2622346d3813a83d31f5c3a081f10a6e12ec31b8808810b347c0f48089018e04841f880dd0d0e31c41f3888d0e8220dc36983bd067a02120f4c12102db1a143a04121824207c429b84bb00a61f5c40486d31c2e192a090cd3707ce2232029c13f10e6014c1f381f10a5a125c06e8b5901e605b40f484370242022c08641218cb21c5c0908e2083d3014c1f381f10a5a03745fd874082db014c5ac80fd07ce07c429684e3028e03740638cf70112275c0b68c711bba0d442fa82790e4905b60648e2082773204448413186e60dc42238e1a80a722340de80c7067a34dc1f887410da6202402986cd106e05b459785370976302432540dd8da6066440440579d3a1aca021c0931ca100ee0a3844b125218fc73488d919a21f9a00ec15707ce204c0d1815707ce007406e81e9007631a47068c7b0aa21284084889503de06b402183ff01d2359468e403b8276055c1f38057003a07a40d180dd03320ffc20a8d9b021235dc2e88d1d01d204c409b803a8277055c1f381a301ba04ec6b5830307922ae444a81ef852a0cb20f4c15701ba0664686813b896a14bc556815707ce0c32093c0b9011103761f386e0803b015c0d1815707ce0ffc20c8b41187214ac29b83c9093a12ec00e81b310a21a4c0cc8d770dbd007637081270496068c64b809f079e12bc280804101ba00740ad40578276055c1f381a306ce0ffc20a8d9b021217443708419168230e46d380d507820664299852b07961f6c5bc851b156a127407d809f015603c4576815b1bfa11c402b413b82ae0f9c1b383ff082a366c37084190332385202bc13b00ae0dc201dc76b161605ac12583cf013e140401d41dd817e36ea0e8c1911ba1072e1de81771a75071e6b58c8f182504960558bff181e325a018c1250061003e14e800e80470354011414b829612220dfc2191536214a0d7c7f9115a1ff41384195818e035a0b8c2df0a1505b61ca837c825f071c11c411980ee1bda08acc530d7d044e0bd8a32822307a40df410f837a054c015409d810e098a007c00f0139042e007825081e3003c23540e3801e04ba06ec00f092900c600780308083003c237403b801e11b2015c03b00560e8419d841103fa0e1c0208acd18ad00ae1d0841118a22a440fe833b07420e2c6408b930056117c575403b87420cec10b841116a600ec60140d984ee057c1fd40c198b20462052cc5f0181028610d83c281231c24679873a811b023405680ab1009023630f80af0c91022e0298808810f032c06c80f91839009e08a8c4e804b07bc025802504c231d2012c1ef17d60094444802506060bbc166821f03de012c63a4025809607bc63a804b004a07bc5f5831300220bbc577402583de2df463a835f1d9207bc5f5831102a6227c1de84e703960004532836f07a229e2010c01d01e1003e00780210a5a0292011c17b0001008625481130042008c05040218c0a125c0108023001e10540de808b03e23442011c023004e125c02680868043031c2d78021004a34fc2c340878b5e008401280910a3e161c2e981bd0266031c0854023804631ac0118027019604fc026868b1099008e013847d0b5e008c0108087009a15ac30b819901560232045c4a90116125c2d78021010e30042bb408b8b5e008c012810e810f12a404385ae804f16fc04580dd09ee12a4011802716ce038c08885b702da17242d7800f00460094065839d173e001c2ce8d63028a03ec0ce8b9706ee004c03885610ae20a9c46c416d8782003c20a8b0508a6087456f4111804e008c27b8b67095216bc0078025139202242d9846302e1038e69b80dd89ee008c01380dd037a031c0718b67022215e42bf81d10d4d044606384970b5e00840128d3e81c7125c2d78021004a34fc2bd40dd8ba6125c048c5af004230042c3408b801e16bc1f8808b01ba0b9c0718091037a160c0cb8dd68123125c06380910b0d)) (q (ReplayFast.packedGroup 6 0x46a0fac1270302051c021834d09fa306c4228e9b14c217e20ecc1270302051c0218c7082d318cc3c089411059049e1ce8127008607640f881450a5a073c016816917f61a5a0b4c12702d207640e7802d03e214ac55a852d09ee0b6c16e882310a60efc17c830b162e067462a806b0582084c11b41ef8fba02343fc41e9829634ea0ecc12702d20fe469384190a5e0d340038d2f00860fc40168d5914f60b6c4114169809a049a0aecd2f0d0d049e09081270276097c1f3834d0112031c29d841103e214b4287814700e618545f54127824239e45ac813b024d04be0eb8d5918b600b2090c121025e0ee41f381f10a5a010c1f886510a1504be1f3814703e214b4021834d1a561e540978c3b0bde19946318714825f1ca46a4412182420f9c0f88537097604bc0ae82e90ce505763fc866703b217c2097c3e703e214dc25d814700860d340ae8169025e1fe40ecc389181105a61f38147144a31c20aece6718e104be0f8852d09c61a3a090c3e703e214b40218bfb07ce07c4296850f028e1b0433f88b4816f2d446ac8718811b0b6c34340439036010c05b86d70e0e0a9c21c808d028e07c4296843b00861b5c67e81d7048e39442718af3024102de04680b703b205a4023804303e214b4271813d087610540978b4b098a20940ae802c83b3010c04681f10a5a138c09e843b082a3464016812f160605763fc8197072d04be6b8872e816f023409e8439069a2d6c06380d3016e2ca42098072811b0d3420a817b011a3704703408d811a1bf2021c34d027604bc0268042825f0fe409d843905560e740978419175e013429681d715120222097c13b069a01340448c4f16b21982088c1d7073a0d343d281111a5e04bc0ae8b3503d505763fc8beb18e2013412f877a825f1e940af87190e061be418c8e25063a30e2088c7a5073a0d3469787ed022207ac22b826f0a4d02361ce834d02ae0ffc11283e7025e106429685370a1e12ec046804d1a5e0d6c0ae81e903b21e943f681eb822206ca0f4c6fb071206cc3fc415d82ae1d5c0ec8a72811b0ffc1ce815707ce1064296850f025e089402681e9082a0e741ff822502ae06041f384190a5a143c295849d025e0f0402681eb019607d40ae80d503de02341ad81d7008e34ec0ea8c0a811b10e475583b7011a211a0fac3dd026e3aac1aa41ef869a0cdc1a18ebb06a907ae0ab81a903d605ec4ec41eb82ae07a63ab8a7303cf0edc318412f873a055c1f38225009a04bc3ab8a7317a21802097c41502ae031c691813507fe1064295849d0352057407288591459012609d804900220d2c09741db83b6202a02ec15700ba227a0eec1971cd633d20e7c2f300ea025a0e5c0710335067e12d82e10455003e2da800f107d05b6058865c825304ec0054123862601b609d806d0252048c30b87df03e214b427187cb0d2a2ffc3e74123825204ec0b6865d065a218c36e8879024620420b6c12900da04ec0a3816d065a245431081a11946107431f416d80da04a409d832d03e214dc25d852d122a002c4318bef0d8a385c3ff412980da0d34094406d869a01b401682f102762f3c602824480db04ec03681a902da2fa443187d90eba26bc31185e51506182a036c2b5065a259c0d487d90eba01b20c3c3fb02122662036c02d0c7e24a4036801512d105fe109823482db06a40bd834f14b505364bd8965056e25da094cd0b025104ee1df8d8a825f02e41bc412585e200b2090cb0300590446099871e81eb06f46f98b9a8117145430b402b834600cc4788790803300ac5a9802d010a080c00c4085877a067c0ee401980560e045a981e306be02140458061000206b404880f301d223e400c40f3945e24d4303409197663362045c20b16a502165a983bd010a103456e802b04022cf2042c33d077a22ac62b80cf16a60ef40c38d51010a0cf41de89531cdd02162208313192500b640480f3111a02140458449005a013407a81a3080a002c0e7811101221cea088c62f19c103d607a8792811703d43c988910346044407a80d50242022c6bc81ad13e10486042811104aa00b2088c0f3111903d6042840f01e600b4702813d008e03d2086c3a51bd103d6042888d074a033c0968b5281e70214016810d01e603d42078e05027a011c3eb895101f60f045a58eae81e703cc3c9802d010a0d340f5410d810a0d34016810d03d603cc08681a102fa06a437881330192124a086c02d010a013407a840f027a05e442e810d0222002c15886ea822302140888e05018e06441f985450a86144c2728053106d04461a68634821b0bfc1e3812f1cc503d63c980f38222065c07a808b024203cc1f9802d021a32c2090c0f50e820fcc04280f5005a013407981a319c232bc1818be9001504463a080f5805a02140d180f5106e0444443804d0c962174058855310e1044617f845115a903d611180f5005a0436026888481eb00b402680f5034610140ab885d03b204440c886050fad03d601681a3072a04840268085081a360c443885d10e22cac5dc8df881230c5c2fa8731168e024414f8bbc81e70ee43a0408581e60214449802d10121e4c69b87411bca12d429781bd1c56033c0e5889081e702144498809111a1e4c1ce83ff083214b4295853709522ad424e84bb190631a46f2824b0e8218143eb816f154203d46b24085824a021469b888c810b) (q (ReplayFast.packedGroup 6 0x2ff41d082030719023665a8c7080df033409d806e81031b54433407d902601e6003819118e23a444334073800e1f6a021c2a3170614b42718e2c8077011c040403583da2ada003c043000e00d401d80730112032c1314073809a00d201dc035070600ec1db8035000e0d3420a814703e214b4287813d009a0224063835517820d6c19b81d717d601cc5e3835d074e269a039c035009a001c037c153011101b65e48184807700ec00387ec807701b4003803500862cbc2958537156a12ec03981a116820f245b18e79030201e4037803a80f330bc1818e17185a1ac44148591123a00b201dc04d1d6e00ea039c07900da001c01a8043078203ec03981451ac62e5c0ce8b4107922d8c5bb83b107d201f44168bdd107d01f617a82ab190901ce302804280db001c01a8415028e0604155817b00b605a201ac39d00da00d4021800702020fe43c085b50fda10640d1852d0a5614dc5a08c390952127425d824b0c0a1ef46a28d651a8e2a8404c80b480db00d4021860500da0e741fc8419048e14b2036c06d073a1fe4597852d0a5612a455a804307820fe40fb8195188501b63e5839d17a2185a01ac043028e07c4296850f00da00d403981e717a2031c635861680e700d4036807300f3001c3de407387f2010c1e081f10a562ad429684f7028a358c07d8b97033a01ac36d844b07920c0c5b183b104262d9c016823f00ee2bba01ac06d03e214b4271850f028e0cfc036800700e610dc16d802d0fda010c1e081f10a562ad429684a90a1e051c0038c2f006a07dc18183c906aa2d8c0638591011101ce0f88537097614b400383f10fda064428580730d6e385c3194073800e0d340f880350a562ad4617804307922d8c18183f90b2200b420d8e5880db001c411800703e201b40398145039e00b44428d1710a501ce727806d008607c429683f10a5e2a34016813d000e3ad42878147078201cc1b38c911782075c06380470c222d2c06281d51a7501ce03681f107e214bc546802d10d6010c0238d9f010e309a036c0071d6a07c4296850f0a5e051c02183f10112031c1aa8bc1066e01b40658073151a19ec285802d10c6208403c836c80e7001c044806d1d6a051c0f8852d0a1e031c1aa833717820f4c208845480db051c0038eb503e214b42878089018e0d5419b8bc10086032c03984111a0201ea018c1990a6e12ec29a8509054602bc22e865f036a00c40db405f815e2e72003c13b0086001c0f8852d0a1e051c20a805f00fa01b41e8808d01f602a40eb80b7042608743ac8d3b005a04ec00381f10a562ad429684f709c612a4287814700860f1c0d78c4101b20ce40fb87c881b30d4c21b81bf0616214a05bc043078e001c0f8852d0a1e051c1d6833706ae031c4e440a9869a0e9c0548d31016e0bdc5a440b7827624541598af3137a048c188861d152d02a609d8d91015102361a683a700fa04ec0ff8a75066e0234054ce3505660842046c3c703ae2d341ab407d87a22e02036c0cb1391017e0218007027a0f1c208834307de021c283813b00be332c570405f800e04f4208834307de010c1e38415188a017c6ed80a7172d017e02183c7082a3114003813d08220d0c1f780870a0e0c4409d802d04ae07c415984eb00d9015e07c8c10808701f40f8852d09c6143c02f815f062e015c1dc813b073a02dc054804318e2046c30b87cb116a0234153826d01b200b205ecc4d005902de05e802d016e01f40f8852d09c61054400813b0c361fe412c80d995e6075c13a40bd816e01f4021834d027607ba05bc05f02be0c5c02b407d80be057c18b800700ad017e0548043082a0fc406c807d062e06040f8852d0a6e19ec25d805f017a04ec005850b198e0ed46228a2480bf01f418b839d00860d343ee805f025231c203ec71100ae010c06c81a1073a2cbc29b84bb036604ec396800700d20a9c05b808d00fa00b206cc0a90dfd017e021818102be1c2c0f887030cf614b202bc05700be01340f88537097614b41ce80d90ff2091c3f640d9873a02a406c8247085d036620587bc817b1be40d081ea80bf0e740268c6f016e010c1f8850b015206a402380bd082a05ec5168a5d18722d0418183c900be1e6c49f8289051e350c1028a52817b3a543ab40b7869a34bc054834d000e07c429b84bb1c4e1f741fc8b39027603640348389083600b202bc0b707ce010c1a681211cf204ec1558089189e031c05e8057024e0edc088412783e214b4287814707e20d6c0eb8baf02e200b2088c0a9076a0ee474d83af0df20f2401a4057824204ec1a68111076e015a088c3f100860f9c0a381f10a5e14b428781210276049c04480c701520d6c097811103421a22093c6631d361a6409788b4823707c4260853681b307c42958ab5006a30bc1e48303117a34ba05bc3e7028e02a4021834d02be1c2c3ec80d91c5102a6093815f0152002c08d80b70cda0bac09d8718816f049c0c0815f0152002c21b81f10a5e010c1f88193005a04ec05b411b80160b8c16c82e5005a064c09d86648153049c0c081f10a6e12ec29a8509028e0d340af804303b20edc08d81e5144a1f747338585194a0aa458c8b7f17c600c612080a900610796093815f0e89046e093815f0e8a07641a68e6703b207d40168127030207c429a85090a5a138c0a382a902363a6c63e8b03033a07943fc411b8552) (ReplayFast.packedGroup 6 0x369c3ed4021805600846978023028e0074003863902ba01f43dd4021800e00ac00c8415074e008c0f88537097614cc2478147003a003c0418223077e2b2c31c8109188a008418b8a4905222934194899b193a090412684d709ba038c24280b3034a06ca015c1bd003a00ac1c78d39001d00ae00e8019037a0ef419e802b01ba0044737402b803a06f42a4800f043e34e2011c04d001d0076007801d037a033c01180a11a75008e00e81bd001e033c01180471805008e007801d0a72013419e83bd00320fc455b8b2f0a5a14bc27b88ab0426008c0358075005a2d9c76087f910460b746ac82bf032e32b2011c00f15fa003c00e802b005a008c1de81bd052a0124557402b803a06f401d800e8047003c00e8b830a5a138c581813f009a218c2958ab50a5e32cc1098e41172500760038019082a366c1d38023003a042408940238c0a007658880230032105400783a7028e001c00e810901fa00d469d81df00ad008e00c8415074e051c00383c1077e042401a8056803b0514007818f031201c40ce86db0792397a007c00f005634dc28f8036801f00fc00e802b077a0cf469b80230112033c0078e7903e214dc25d852d09c614bc09e83f1086e0e44760804319be00c40ce8d17053230a462a802d03ae024403b81d4808700740158d3700460224067800f072210e401f8e7903e214dc25d8043036606746924043804600ac69b8089019e003c73c8ec10ce61e6c6318068807f00740158d37004607c429b84bb007e0e4475f86371672351c33980ab00d100fe0158d370cc200de01580230112033c0078e791951003e0078023005634dc00e81471546147c638400f803200ac00e80231a6e07c429a85090a5e051c1f88437072200c401b83bb001e211a01bc67300be1d12018c737105a06e4365402b807e008c00e814703e214dc25d8007196a14ac55a802b078210542298445006e31c475183f9006209ac3ed80071d163962018c007196a051c0168c7d033a358c01840378112032c003869307f209ac03d830107c600da01fc007003a07c429683f1007e01440218b070a15010e588804280a3010c011801d027a00641da8d2f00de03ec6f88b4b1cb60142021c03f000e008c00e81f10a5a0fc434980430a15014601680071cb22ed44334043800e1f6c72c86e110f63844409403f803210541d38023011200740a380070d7a391403786cf006b054c5194031800e07c429a850907f6346c437832503b500ae003807901261edc38d86b31c861fa2011c13b044600740f88007004634dc01588950ba21b844338031102500ae1fc813b004634dc003862d010200b2011c3bf0276008c316802b03da2b62015c02d07f2001c04040238276088c00e81f10a562ad4296800707e2008c07a874b112a174437088670a3a00c43ee4023805a04ec00e80070046084c1e188950086219a011c02d03e214b427b802310c618bc10c4023828e010c1148852803b007469b801900461d3c00e8d370032008c0de80c7007e205c19e83bd003200ac6f28149096a211c2978035165d00fe00c879c8047007400c8d79082a008c01f801d1a6e1bcc0998774807f00740de80c7007e38ac29b84bb0d061dd4604860e807f0e6c0764037800e03ec09f8b73031e3a5c0ce807710de30e200cc019000e00dc6f38019006e10543638e06803b001c00e8798806f04f420880190686001c01f8067006e002c70f8cc2806f014400c803f1a5e019c0038411028e01e41a183ef04ae057401b8639010a00b413384c480f3001c583808c80cf00640038051007e34bc1a1841107de07c429683f100f2015c0338b851c7610fc04c81cf0cfa09a203cc0071a5e07c4296814707e218e42858087009a1eec03c880101521fe2043c007010e387c35e4067800e014400c803f1a5e0d0c20883ef03e214b41f88057170a38ec0338099960e021c70f86bd0a15021e0038b070da20572033c1cf04d20aac024405783e214b42718007011201340e78291005a1f1c309815c807f04ec1df834308220fbc0f8852b156a015c6658067079200fc61a40678a622b8201fc30300ae0bdc00c8007068610441f786db033a21ec185802d043a0b4422f803f00cd015e00c800703e214ac55a834300ae30cc1e489131869015e1df80510032001c20a831110de31140c3405180a204ec04c805107820d0c20883ef1996015c05b826880af015c2834051868610441f78019000e021c028809d0521021e00c808681532fe43f44087868610441f78007013a02d43e340518686104405a80a90132302c1a18411078200640288333079202a40038147010d02de2088e2e810f1a4c6a487db1cb21b8440983f91c6101461a1841107de021c02840a987de376c05b8d4e81330f041a1841107de095c0f880190132002c05a80a8816f376c07d818c816b0d0c20883ef04ce021c6cf40a98a562ad429684f7000e00b443782b9042630dc19940998686104404e83ee810b07c40038307172218e201bc019000e3a343a14019877a05dc69b81bd1902006406e810f077a05dc0678143002600e46724019877a05dc0de80cf0026050c69b83a1021e02146f980990152396c6ae84150032004c20a81a902f6000401b82b31c9203a40794019856a0ef41d08dcb02f60062054c0ff075601dc6e38313023102661de810f010a)))) (q (q (ReplayFast.packedGroup 6 0x440288033007e00ac044808101520fcc066843d097600c200cc011003201440378079019a02a401f83f30045004609d800680132f641848afa800f002400380cd0042014401f83f5002200cc01a802a802300240038021007e014404680b4800f00841fa8051000e0024008802b012600dc021809d003232bc16d83bf022208da01bc0110056024c041805107ea0b9c6d9808d00760fd4173854709d208c42898053006d00ee1fa82e70a8e13a4118851301d60cfc01bcd37015100d602e81d08063385c04c4023887a126c28584b3019218dc6008cf50061002600480850012020419e83b501a20d82004c00900be01ec019802b006e00d404e8093004500de02f800900f605f4015803700a202740398150806b0024088812500be100c03d80f30066014404e802b007e00d41e4805d163500d65b18b450075008e022803e801310dc1da802100be096400482f7008e07b41858023079231742a784f702fe0ae2011c05f008e0c2c19e8437076a0eb410981bf0042017c27c84e5086e2f6404c400980be00841da8037001204445c983c9006a008a023c1110785002648a80370042017c12c8223086e0c1464080910092028c0048c2909c22c0415c8213078500261828009008e1412004c323049e1364267800916c90126277804789c62efa01dc0cb0216046201ac1d701b100ce0238605028a2e5c01c8145172e03ec1e08b4b033637c4053806c804704940888234803b00346cc80ba800f001c17f801d076e02a419e808501a2182200ec2ff0085001e08482ff05f20bf401d8067000e00cc3fc8049003a015a003c06700760be40848443000e0bf417f80350fb2008c00ec3f5003a067a019c1a100ce00ec08482fd00660fd4010403385ae2b1444082d70a7a2ad456283d70065019e17c8067021100ee2218007010500ce16b84431592113c1e48db08023001c1de8010803b0a9404c4007823a00740cb80710076004409f8d23019e34ec0a98177000d007602880710022047403b8087003a04fc69180cf00660f240b1407780e200740238077021a0134687802080e30514038818b033a0134010810d023a01f40cb809905b6200418584030ef2113203ec071023a01f457c808680fb013401083f5021a0b6c0a2807103160674023805100ee2b3a038c10d009a008416d83f500220474038807d03c60d940638051032e33d4050808680e301c45be801080fb01c4008807d159a1d1a03ec07101fa0432008c10f008e01f408d810d0022034c02682b3122a02ca08dc04700fa110c0948077009a30fc03382b3122a292a008c00d00220d2c07e40b380fa0474054810d187e019c06489e880fb051c1df804d023601f4059411b825e0c2c08e80a9019204bc09f8127008e01dc0a4804d00e2050c4ea8c9d1c760d0c208811b07dd05260bd8b5f1461051e086810f028e05240a5806b00e20b745a583ad07920f64059410f82760144023810d021e04720a5c10d008e0474024804d021f008416d810e828f051c0a4c13f024d051e109812f023a02a41dc83f300d601340108147032e01420a3c2db158d03f600980fd14c60eca093c12f024e2d7c1964127808e063c627818b029604bc14a81ad02aa39e40b28cb900420b6c58181270165050e5af812f85f204a603a80cb03d102ce05483f3023a011c0598800824f0a4c270411d808e0062087c0a910d202ce06480b2821b01d4086410b8216004a086c109012d032e086810f0231011e5b9819d023a01d403580cb008e017c6948042823b2bf4065c0cb0212114c6e640cb973200dc18380cb09ee1414026809900a230ac01040cb80d60af410981ca813b0f1c622802b0126020c04e854d023a032c1e38126823b04740c18af8808f0f1c0238a231996004a04ec4b1078e01440158d47013a047c01b8127999634ea018c031005200d2091c29f0612068c10a41218f3a0e643cc411b856a09a203fc2b500fd00b6168802c82330b4c016411385aa00b2088c21d0059043e10f802c80eb01d4016410d84ca00b2085c26700590426179802c81ff0bbc01640f985da00b2029c3b700a503d60c88b5481b30a5c06c40f3877e332a076c33d02190096124802481c7090c08540dd85b61aba06cc2e10bb902d66cb84b30169033606c813b0199036602182eb007d033601082e9007d0316239828f050e24b205bc1a9016e1d742948305066102de51c896d056e28fa05acc09013101760558098800f001c02e40b3800e0772054c00711390276003816c804b001c0124099800e1972049c00703890246003889e811b001c4aa4089800e1aa2043c0071d4d021600387b08107001c60f4081800e207a03ec007100501ee0038e6a80f3001c7384077800e3b0a039c007181901be003872080cf001c662405f800e220a02bc0071021014600388188093001c3f74043800e212201fc0070dcd00ee0038776806f001c44c4035800e1efa018c0070e0100ae00387de8047001c3e64021800e21b200ec0070f3d00660038750801f097c0164007804234dc00c800f000e204a00cc0191b3a2cba007c00f009a007400c8007113500762958ab5000e00740d08c2f060605bc0118798803b007403940238042003c29684e3000e1b6c1e488670cae2d8c15385911cd900860158021000e1e640158019000e226c015801d000e) (ReplayFast.packedGroup 6 0x14c01d81570072332401b87d91afe01740624039805a014c6bf83ef0e6e1f3c0fc83c10692145407d8445037600e40f989ec80e310041f0849f15d901be0d183cb08020f7c06a8aed02d62c2c25184a1013e146c25a87330366007c0e0828d188e03c2032c3071a0d0006037800080bb059c000405380a60002028c051000100ee01d8000806700cc0004047808e150202cc14f000100fe37987830e6d00e640087270bc61a9201bc303061603e402b832e8063203c0d18796805b01740004017802207fc0e182610509004e00b802d000200640a9804d007206b401f80370026119c01880650bb6068c2ef402d805a00040a980191c1206ac05f8037022e1ba43af80c90209001e02c800680df04ac003406d8db2001a01ec03d000d01ae224800680cf2c7400340638562001a02fc42d000d0176213800680af114400340538846001a028c421000d011e206800680870e94003403b8856001a019c429000d00b60038249002f005c0194029861214a200bc01700520c5c005803b005a33b4193402d800e00a400b803b005a00040a98019016202b43fc80dd0056119c0848097007e02fc07080db022e10341d180c30dd20b1c08181050a5203ac1848a46807f00040a98042805700ac62a403b8002054c00c803b0c02013c02140178052006418b803f002e01840278c551b1a01d41838c3f12be285c4db8a4700ca00d201bc0070002054c4ef8019006d005e00c8016806700640198047009206b401dc05113be283401d80e71515014600380190002013c0d48a8713be10ac0838a8a809f0064704404982a60002023c00102a6001c0ce8019008602fc5b8875d08920382021c03b0086270c4f380e913a1010e0218a1901d60b22021c0e701ca292201dc007000210ac4f28a1501ca2912019c019006600ec01f8601004611d201fc0070002054c00c802913be00de51d80eb01ca2a2c01b8a0c807700040a9801900ca00e60038979132a03ac07289b9130a00de1d180e0806b00640ac81b10c0500ce01480190002054c018800700b62524491893b0eba039422480e1125500c6000815300323824030892b1246039449d402d802a26aa014c0190359009e00380ff001e0a140f0834680430abc003401d800e0abc00840138032004c0038775055e016c400802106c6007440740218c4e1dd44008055000e11443ba82af00b6008401380110276205c06a8dcd0fda1c440648029114a31644534027800e09244094021800e0abc224880f10020d8c00ec27b0c4d004e0038249003a008400983f30f31004e01380130156183a013c007049204ec0134013833204ec00982eb0f01004e0038249039207440ce87990f2e1d8c0098e7916e203dc3794021800e00740cc824902760abc05782e50042009c3c78bcd053e183a013c3151d661dfa010c3f31142183414f878c803b00740cc8021161e3094055800102a6035c0344021800e0c0c0d182af0022092409d8027061600b41f980210c8220a41db88ea8043001c1578020805b001c43a84510655009e0038303055e092409d80bd00d6009c0168cb50c9e0fec0478c8f192d00b60d183f3107e0edc4758652804f001c010c45111cd00767068303060e02f403581c68033001c0bc800080272fec63f400180262d6c0004013805e001c000813d081e05d2000c1ad0032000401080130cb6007402d893e803b001c000802110fe004c14f805514b20abc5dd8784803300040108019112d000600380130746029400e800080430d9c1e880190626001c1b3803100423644009802700c606b44b78a5514b60adc089802d07ca3a02013c0270062004c0d68a59127e0a2452d403186ce03840188207041e069a013c36707a2009a018c36707a1009e00c8313003200841038877004e00c4538832114d900c618e831f14d5009e4d4836701c200041b58209134d00861b380e10002004c0d68d6e803b29740748a2c8027001c0ce8013081e04f40b94013802614a4300801d034624ca00ec01300321d743ba823b0ec5004e003819d003231545b88ae9027e00e405f80b90026008403082af009e01d404a8c3f0062034c0138101088a107c21281cd025a074c1a2801d0242145a00ec01d1b6d00c60038c0301d900860038ae9033a2dc405c8c550072008460183a516fa336c21a4021833a37045b8401d800203a449a4019800e006400e819d15ae0e940108c5516e200e405c8e790026009c01e8e5c8043001c01080190892316400e8761000203545688774803b00840d6801c805701d46c64023800e0ac409f802108a20b0c19a401d803a0086003845105622c5200ec00700b624fc00d8a2d062e112456b88f5133a0f44106809b14ae297c528822f01c5006600384510562380a008c0070882007421683e505fa004417a80ff187e103c20682fb05ae016c1248d2f004203841b1899b13320dd400c8912803b001c220802308620f9400880070882008c218840f01fe0bd461f82fd04920bec02d8e03009638ec069801d00fe008461f820914c602da010c02100d1008e003842304fa053c3ad40218f360d8c145829f060a26ea008c283002100661f983990c460b2c3728dfb0f390046003828501fe11045db8c19002210c421a8007081e30fc080805b04120d8c463401182a623dc1424007800e0094003804d0032)) (q (ReplayFast.packedGroup 5 0x2c7c40b4003804200440038049050a0784001804f059e2132003c00d000e0f94010805e800f083401d80110006012402782cf1b11000e00c8007062e0c4c0108007035226b40018029000d000e00381a9002e18040d480070042016c00b8529053e000c4dd4017804226b2001c961016201340014007800e005c3ae400780362004006802500ce04ec43f80170fb221d43c5882903220fcc1db8405000e32fc2a5401b802e0c4c00680670042016c3ec81a903f6009c070804d061601146c98a10802f003433e400f92661dd2006c02d00660034108804b00b2014413f8ae4801b00cc00b81fd02760064016805700a2006c67d801d001a05041f7800f187e298c13f804d0092007c05f804f00fe0d8c0a6803701d6263c4c988c51b42262201bcc3f137e08b4032401f86c60a0200ec4410066094a00dc1fd087e047c4264007800e055c20083670792035400d81a912661ebc09b8409093e143c00e801f1af2037c4098b6309161c4200fc3670792284c08a8399102636445c9401d8a1e189c1b3803b00a600b4021881307e60ce424583e10e22095c1e084451afe007450787f9054a096c07c880e803703543138157009e018400d80431622204c0778710803703541b383c900360e641b48813172620046c8805502c1006e49880551001001e003819703460d9c1e48133184a06cc1a080d5096a1234250851902b6006c1b48eb102ae35e45c98d9113e5006e06a81a302b6100454c8131018e0a3c0de887a800f001c0c8801b01aa007c2fe851f007a00da00fc1571036018402785fd0a3e110c094803900aa0c2c5af892e80370f2400381910332006c00f81230f9e1454365401f811617aa00dcb110d2a01b43ec40078036068c0ab801f008201bc2fe807300e204ec396803f000e1d1201fc0b1007d01c62fe839907e61c7c697807080e717f41cc83f3076a0efc38f807191d61444339804d0e5901be020839900360f0406a81a302ae0d9c06081ad1425010600d801f0346055c1b3874b07820354060804918d606a43ed8a13138203ac07a40378e8a048c39b401f8092315a00dc0430792006c20080d5005a00ec0d1815706ce1d2c32b8b6301be373400e8867162206a43ed8a0f026e0a945858895015601b4370401b86720e540d1840101aa00dc00d801f097d00de1f9833900de01c409b80d5034600dc0ad803900aa055c30b86050bf900e639b8b110f9d00de1f9833900de01c409b8139026a03541a681a307960f3420084a308b6128428d8555096a1ccc63481b5013e010423484cb07960d9c1e4803707d200e439b8b770f9d00e6634830b001e000201bcc690606) (q (ReplayFast.packedGroup 3 0x6a4017811711d217f2003c005003206b400480071a6e01a424988331481001e0048019000a06b402480070012006400281ad00d6011c18982070ca60c6c73e4009800600140098049050200640d686010056008c61f847518ae0c7c19083a90012081c02383748013293c50e8963006a26fa003c375104d0016003800f000a013c00c80490502008c0588030800b003c0278019035a00540024007800600643ba87f91002015414d8009000e018c0d4800d00c2252a004c0030ff209640058009101d003e00c81a9001a00540248975131a03ac4d8400d9d26003a003c0030ff2200400c806b009e017414d877500c6) (ReplayFast.packedGroup 0 0x140018000800b006403080050032001c02780bf0c02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19678 : (runProg 6 (evenMask 217) (s19678,get4 s19678 0) p19678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u36 := (R u100 Z1818 100)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19678 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u100 Z1846 100),(R Z7593 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4799 u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5809 u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u74 Z2175 74),Z7778,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3456,Z4960⟩,⟨⟨Z1076,(R Z7006 u70 70),Z1076,Z1076⟩,Z2396,Z3756,Z5233⟩,⟨⟨(R Z1470 u61 61),(R (R Z7413 u28 28) u80 80),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2655,Z4227,(R (R Z5461 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5712,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7639 u88 88),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3104,(R (R Z4831 u76 76) u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z6333 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2252,Z3575,(R Z4984 u96 96)⟩,⟨⟨(R u7 Z1132 7),Z7206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2472,Z3824,Z5266⟩,⟨⟨(R u63 Z1557 63),(R (R Z7446 u28 28) u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u100 Z2695 100),(R (R Z4411 u56 56) u120 120),(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5738,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1986 7),(R Z7703 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3202 126),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z6931 u70 70),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2321 u61 61),Z3633,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z7253 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u121 Z2542 121),Z3875,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R u1 Z1674 1),Z7492,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4591 u107 107),(R Z5542 u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5769,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u121 Z2117 121),(R Z7746 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373,Z4923⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6968 u70 70),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u62 Z2360 62),Z3707,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R Z1366 u28 28),Z7287,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2608 u122 122),(R Z4019 u76 76),Z5426⟩,⟨⟨(R u100 Z1740 100),Z7535,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R u57 Z2948 57) u61 61),(R Z4740 u76 76),(R Z5598 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5629 u56 56) u96 96) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z7597,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u57 Z3033 57),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z656,Z5821,Z656,Z656⟩,⟨Z2196,(R Z7788 u104 104),Z2196,Z2196⟩,Z3503,Z4968⟩,⟨⟨Z1088,(R Z7021 u70 70),Z1088,Z1088⟩,(R u63 Z2407 63),Z3762,(R Z5239 u96 96)⟩,⟨⟨(R (R Z1495 u94 94) u125 125),(R (R Z7423 u80 80) u88 88),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2660,(R Z4319 u96 96),Z5471⟩⟩,⟨⟨⟨Z267,(R Z5718 u107 107),Z267,Z267⟩,⟨Z1928,(R Z7655 u104 104),Z1928,Z1928⟩,Z3116,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z6905 u70 70),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2261,Z3591,(R Z4989 u96 96)⟩,⟨⟨(R u7 Z1141 7),Z7220,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2486,Z3854,Z5271⟩,⟨⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z7452 u28 28) u80 80),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u117 Z2755 117),(R Z4439 u96 96),(R Z5514 u96 96)⟩⟩,⟨⟨⟨(R u74 Z473 74),(R (R Z5750 u56 56) u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u7 Z1996 7),(R (R Z7725 u88 88) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4876 u76 76)⟩,⟨⟨(R u20 Z877 20),(R (R Z6937 u70 70) u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2336,Z3645,(R Z5024 u107 107)⟩,⟨⟨(R u121 Z1277 121),(R Z7260 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3879,Z5298⟩,⟨⟨(R u65 Z1695 65),(R Z7507 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,Z4627,Z5546⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u10 10) u28 28),Z5777,(R (R (R Z572 u4 4) u10 10) u28 28),(R (R (R Z572 u4 4) u10 10) u28 28)⟩,⟨(R Z2131 u107 107),(R Z7753 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3384,(R Z4928 u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z6978 u70 70),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u62 Z2367 62),Z3713,Z5208⟩,⟨⟨Z1374,(R Z7298 u80 80),Z1374,Z1374⟩,Z2619,Z4063,(R Z5433 u96 96)⟩,⟨⟨Z1746,Z7561,Z1746,Z1746⟩,(R u121 Z2961 121),(R Z4746 u76 76),(R Z5602 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5636 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u100 Z1865 100) u104 104),Z7602,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R u121 Z3059 121),(R Z4811 u76 76)⟩,⟨⟨Z676,(R (R Z5829 u56 56) u120 120),Z676,Z676⟩,⟨Z2210,Z7812,Z2210,Z2210⟩,Z3515,Z4972⟩,⟨⟨Z1101,(R Z7035 u70 70),Z1101,Z1101⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3778,(R (R (R Z5244 u56 56) u96 96) u120 120)⟩,⟨⟨(R u62 Z1504 62),(R (R Z7437 u80 80) u88 88),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2664,(R (R Z4357 u56 56) u120 120),(R Z5479 u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5725,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1942,(R (R Z7694 u28 28) u88 88),Z1942,Z1942⟩,(R Z3120 u122 122),(R Z4853 u76 76)⟩,⟨⟨Z777,(R Z6909 u70 70),Z777,Z777⟩,(R u100 Z2285 100),Z3614,Z5005⟩,⟨⟨(R u20 Z1187 20),Z7225,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R (R Z2504 u80 80) u104 104),Z3861,(R Z5277 u107 107)⟩,⟨⟨Z1614,(R Z7459 u80 80),Z1614,Z1614⟩,(R (R u117 Z2769 117) u125 125),Z4515,(R Z5519 u96 96)⟩⟩,⟨⟨⟨Z493,(R Z5756 u107 107),Z493,Z493⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z7733 u28 28),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R u126 Z3302 126),(R Z4884 u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R Z6945 u70 70) u80 80),(R u90 Z908 90),(R u90 Z908 90)⟩,(R Z2345 u125 125),Z3672,Z5030⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),Z7266,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,Z2579,Z3883,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u65 Z1703 65),(R (R Z7517 u88 88) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R Z4681 u56 56) u120 120),(R Z5557 u107 107)⟩⟩,⟨⟨⟨Z631,(R (R (R Z5793 u56 56) u107 107) u120 120),Z631,Z631⟩,⟨Z2157,(R Z7763 u28 28),Z2157,Z2157⟩,Z3425,Z4932⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z6988 u70 70) u88 88),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,(R u126 Z2382 126),Z3719,Z5214⟩,⟨⟨Z1389,(R Z7398 u80 80),Z1389,Z1389⟩,Z2637,Z4091,(R Z5437 u96 96)⟩,⟨⟨Z1755,(R Z7579 u88 88),Z1755,Z1755⟩,(R u62 (R u57 Z2966 57) 62),(R Z4774 u76 76),(R (R Z5608 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5650 u56 56) u96 96) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1902,(R Z7625 u104 104),Z1902,Z1902⟩,(R (R Z3093 u28 28) u64 64),(R Z4824 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5850 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2245,Z3531,(R Z4980 u96 96)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z7195 u80 80),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,Z2458,Z3787,Z5261⟩,⟨⟨(R u62 Z1516 62),(R (R Z7441 u80 80) u88 88),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u20 Z2670 20),Z4383,(R (R Z5496 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z5730,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1975 u70 70),(R Z7699 u88 88),(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u62 Z3192 62),(R Z4863 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z6922 u28 28) u70 70),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2316 u61 61),Z3618,Z5010⟩,⟨⟨(R u57 Z1250 57),(R Z7241 u88 88),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u57 Z2509 57),Z3866,(R Z5283 u107 107)⟩,⟨⟨Z1659,(R (R Z7481 u80 80) u104 104),Z1659,Z1659⟩,(R u62 Z2790 62),(R Z4555 u107 107),Z5535⟩⟩,⟨⟨⟨Z519,Z5762,Z519,Z519⟩,⟨(R u57 Z2086 57),(R Z7737 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3337,(R Z4892 u76 76)⟩,⟨⟨Z958,(R Z6957 u70 70),Z958,Z958⟩,(R u62 Z2351 62),Z3690,Z5037⟩,⟨⟨Z1358,Z7277,Z1358,Z1358⟩,Z2585,(R Z3991 u76 76),(R Z5422 u107 107)⟩,⟨⟨Z1729,(R Z7522 u28 28),Z1729,Z1729⟩,(R u57 Z2941 57),(R Z4734 u76 76),(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u79 79),(R Z5800 u107 107),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z2162 u10 10),(R Z7767 u28 28),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3449,(R Z4953 u96 96)⟩,⟨⟨(R u117 Z1056 117),(R Z7001 u70 70),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u126 Z2390 126),Z3737,Z5224⟩,⟨⟨(R u90 Z1424 90),(R (R Z7406 u80 80) u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2644,Z4211,(R Z5455 u107 107)⟩,⟨⟨(R Z1787 u36 36),(R Z7589 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4778 u76 76),(R (R (R Z5614 u56 56) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5623 u96 96) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z7594 u28 28),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨Z652,(R (R (R Z5814 u56 56) u107 107) u120 120),Z652,Z652⟩,⟨(R u74 Z2180 74),Z7779,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3458,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨Z1077,(R Z7007 u70 70),Z1077,Z1077⟩,Z2401,Z3757,(R Z5236 u96 96)⟩,⟨⟨(R Z1471 u61 61),(R Z7414 u80 80),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2656,Z4231,(R Z5464 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5714 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1924,(R Z7641 u88 88),Z1924,Z1924⟩,Z3106,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z6533 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2254,Z3577,(R Z4985 u96 96)⟩,⟨⟨(R u7 Z1135 7),(R Z7210 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2475 u64 64),Z3825,(R Z5268 u107 107)⟩,⟨⟨(R u63 Z1560 63),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u100 Z2700 100),(R Z4427 u96 96),(R Z5511 u96 96)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z5740 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1987 7),(R Z7715 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3207 126),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z6934 u70 70) u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2325,Z3635,Z5019⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z7255 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3876,Z5292⟩,⟨⟨(R u65 Z1689 65),(R Z7496 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2815 126),(R Z4595 u107 107),Z5543⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5771 u56 56) u120 120),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u121 Z2119 121),(R Z7750 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375,(R Z4924 u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z6972 u28 28) u70 70),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u62 Z2362 62),Z3708,Z5045⟩,⟨⟨Z1368,Z7290,Z1368,Z1368⟩,(R Z2610 u122 122),(R Z4023 u76 76),(R (R Z5428 u56 56) u120 120)⟩,⟨⟨(R u100 Z1741 100),Z7537,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2955 121),(R (R Z4742 u76 76) u107 107),(R (R Z5599 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5632 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z7598,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u57 Z3034 57),(R Z4806 u76 76)⟩,⟨⟨Z667,Z5823,Z667,Z667⟩,⟨Z2198,(R Z7789 u104 104),Z2198,Z2198⟩,Z3509,Z4969⟩,⟨⟨Z1097,(R Z7024 u70 70),Z1097,Z1097⟩,(R u63 Z2413 63),Z3763,(R Z5240 u96 96)⟩,⟨⟨(R (R Z1496 u94 94) u125 125),(R Z7425 u80 80),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2661,Z4331,(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5720 u107 107),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1930,Z7656,Z1930,Z1930⟩,Z3117,(R Z4849 u76 76)⟩,⟨⟨Z770,(R (R Z6906 u70 70) u88 88),Z770,Z770⟩,(R u100 Z2279 100),Z3595,Z5002⟩,⟨⟨(R u7 Z1143 7),(R Z7222 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2501 u104 104),Z3858,Z5272⟩,⟨⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R Z7456 u80 80) u104 104),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R u117 Z2761 117),(R Z4443 u96 96),(R Z5515 u96 96)⟩⟩,⟨⟨⟨(R u90 (R u74 Z476 74) 90),(R Z5753 u107 107),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u7 Z1997 7),(R Z7727 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4880 u56 56) u76 76) u120 120)⟩,⟨⟨(R u90 Z895 90),(R (R Z6940 u70 70) u80 80),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2339,Z3651,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R u121 Z1279 121),Z7261,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3880,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u65 Z1698 65),Z7508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2842 63),(R (R Z4639 u56 56) u120 120),(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨Z599,(R (R Z5780 u56 56) u120 120),Z599,Z599⟩,⟨Z2136,(R (R Z7759 u28 28) u104 104),Z2136,Z2136⟩,Z3385,Z4929⟩,⟨⟨(R u20 Z983 20),(R Z6980 u70 70),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u62 Z2368 62),Z3715,(R Z5209 u96 96)⟩,⟨⟨Z1375,(R Z7322 u28 28),Z1375,Z1375⟩,Z2620,Z4067,(R (R Z5434 u96 96) u107 107)⟩,⟨⟨(R u100 Z1749 100),(R Z7568 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2962 121),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z5603 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z5640 u56 56) u96 96) u120 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1871,Z7603,Z1871,Z1871⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R Z678 u10 10),(R (R Z5835 u56 56) u120 120),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z2212,Z7822,Z2212,Z2212⟩,Z3519,Z4973⟩,⟨⟨Z1102,Z7175,Z1102,Z1102⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3780,Z5258⟩,⟨⟨(R u62 Z1509 62),(R (R Z7438 u80 80) u88 88),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2665,(R (R Z4359 u56 56) u120 120),(R (R Z5485 u56 56) u120 120)⟩⟩,⟨⟨⟨Z387,Z5726,Z387,Z387⟩,⟨Z1949,(R (R Z7695 u28 28) u88 88),Z1949,Z1949⟩,(R Z3121 u122 122),(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z782 u8 8),(R Z6911 u70 70),(R Z782 u8 8),(R Z782 u8 8)⟩,(R (R Z2291 u76 76) u107 107),Z3615,Z5006⟩,⟨⟨(R u20 Z1193 20),(R Z7227 u88 88),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2505 u80 80) u104 104),Z3862,(R Z5278 u107 107)⟩,⟨⟨(R (R Z1628 u28 28) u64 64),(R Z7466 u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R u117 Z2770 117) u125 125),Z4523,Z5532⟩⟩,⟨⟨⟨Z500,(R (R (R Z5758 u56 56) u107 107) u120 120),Z500,Z500⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z7734 u28 28),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z4886 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z6950 u70 70),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R Z2346 u125 125),Z3675,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),(R Z7267 u104 104),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,Z2581,Z3885,(R Z5418 u96 96)⟩,⟨⟨(R u65 Z1704 65),(R Z7518 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2936 57),(R (R Z4683 u56 56) u120 120),Z5559⟩⟩,⟨⟨⟨Z632,(R Z5794 u107 107),Z632,Z632⟩,⟨(R Z2159 u10 10),(R Z7764 u28 28),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3427,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z1023,(R (R Z6990 u70 70) u88 88),Z1023,Z1023⟩,(R u126 Z2384 126),Z3722,(R (R Z5219 u56 56) u120 120)⟩,⟨⟨Z1390,(R (R Z7400 u80 80) u88 88),Z1390,Z1390⟩,Z2638,(R (R Z4111 u56 56) u120 120),(R Z5438 u96 96)⟩,⟨⟨(R Z1763 u66 66),(R Z7581 u88 88),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4775 u76 76) u107 107),(R Z5609 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5709,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1903 117),Z7627,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u7 Z710 7),(R (R Z5854 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2246,Z3534,(R Z4981 u96 96)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z7198 u80 80),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,Z2459,Z3789,Z5262⟩,⟨⟨(R u62 Z1520 62),(R (R Z7442 u80 80) u88 88),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u20 Z2675 20),(R Z4387 u107 107),Z5497⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z5732,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z7700 u88 88) u104 104),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R u62 Z3193 62),(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z6923 u70 70),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2318 u61 61),Z3619,Z5014⟩,⟨⟨(R u57 Z1251 57),(R (R Z7243 u88 88) u104 104),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2535 121),Z3868,Z5285⟩,⟨⟨(R u1 Z1663 1),(R Z7483 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2792 62),Z4559,Z5536⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5763,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u57 Z2089 57),(R Z7738 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z6961 u28 28) u70 70),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u62 Z2354 62),Z3691,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R Z1362 u28 28),(R Z7278 u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2586,(R (R Z3999 u76 76) u96 96),Z5423⟩,⟨⟨(R Z1734 u36 36),Z7531,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2945 57),(R Z4736 u76 76),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u74 Z2166 74),(R Z7768 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3451,Z4955⟩,⟨⟨(R u117 Z1058 117),(R Z7002 u70 70),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u126 Z2391 126),Z3738,Z5225⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7408 u80 80),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2645,Z4215,Z5456⟩,⟨⟨(R Z1788 u36 36),(R Z7590 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z3020 57),(R Z4779 u76 76),(R Z5615 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5625 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u100 Z1852 100),(R Z7595 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4802 u76 76)⟩,⟨⟨Z654,Z5817,Z654,Z654⟩,⟨(R Z2183 u122 122),Z7780,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3472,Z4964⟩,⟨⟨Z1079,(R Z7016 u70 70),Z1079,Z1079⟩,Z2402,Z3759,(R Z5237 u96 96)⟩,⟨⟨(R Z1473 u61 61),(R (R Z7418 u80 80) u104 104),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2657,(R (R Z4241 u56 56) u120 120),Z5468⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1925,Z7652,Z1925,Z1925⟩,Z3114,(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z6903 u70 70),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2255,Z3579,(R Z4986 u96 96)⟩,⟨⟨(R u7 Z1137 7),(R Z7217 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2477 u64 64),Z3830,Z5269⟩,⟨⟨(R u63 Z1562 63),(R (R Z7450 u28 28) u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u100 Z2706 100),(R Z4431 u96 96),(R (R Z5512 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5741,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1990 7),(R (R Z7723 u88 88) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z859,(R (R (R Z6935 u70 70) u80 80) u88 88),Z859,Z859⟩,Z2330,Z3642,(R Z5022 u107 107)⟩,⟨⟨(R u121 Z1274 121),Z7257,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2547 121),Z3877,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u65 Z1692 65),(R Z7501 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2816 126),(R (R (R Z4611 u56 56) u107 107) u120 120),Z5544⟩⟩,⟨⟨⟨Z553,Z5772,Z553,Z553⟩,⟨(R u121 Z2126 121),(R Z7751 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380,Z4926⟩,⟨⟨(R u20 Z971 20),(R Z6973 u70 70),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u62 Z2364 62),Z3710,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z1372,(R Z7293 u80 80),Z1372,Z1372⟩,(R Z2611 u122 122),(R Z4027 u76 76),Z5429⟩,⟨⟨Z1743,(R Z7557 u104 104),Z1743,Z1743⟩,(R u121 Z2956 121),(R Z4744 u76 76),(R Z5600 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5633 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z7600 u104 104),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u121 Z3046 121),(R Z4807 u76 76)⟩,⟨⟨(R Z673 u10 10),(R (R Z5825 u56 56) u120 120),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z2200,Z7791,Z2200,Z2200⟩,Z3510,(R Z4970 u107 107)⟩,⟨⟨Z1098,(R Z7025 u70 70),Z1098,Z1098⟩,Z2423,Z3764,(R Z5241 u96 96)⟩,⟨⟨(R (R Z1497 u94 94) u125 125),(R (R Z7435 u80 80) u88 88),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2662,Z4339,(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1931,(R (R Z7688 u28 28) u88 88),Z1931,Z1931⟩,(R Z3118 u122 122),(R Z4851 u76 76)⟩,⟨⟨Z771,(R (R Z6907 u28 28) u70 70),Z771,Z771⟩,Z2280,Z3596,(R Z5003 u107 107)⟩,⟨⟨(R u7 Z1145 7),Z7223,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2502 u80 80) u104 104),Z3859,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z7457 u80 80),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R (R u117 Z2766 117) u125 125),(R Z4447 u96 96),(R Z5516 u96 96)⟩⟩,⟨⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5754 u107 107),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z7728 u88 88),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4881 u76 76)⟩,⟨⟨Z897,(R (R Z6943 u70 70) u80 80),Z897,Z897⟩,(R Z2342 u125 125),Z3661,(R Z5027 u107 107)⟩,⟨⟨(R u121 Z1280 121),Z7262,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2560,Z3881,Z5301⟩,⟨⟨(R u65 Z1700 65),Z7510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 Z2843 63),(R (R Z4663 u56 56) u120 120),Z5549⟩⟩,⟨⟨⟨Z609,(R (R Z5786 u56 56) u120 120),Z609,Z609⟩,⟨Z2141,(R (R Z7760 u28 28) u104 104),Z2141,Z2141⟩,Z3388,Z4930⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z6983 u70 70) u88 88),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u126 Z2377 126),Z3716,Z5211⟩,⟨⟨Z1376,(R Z7344 u88 88),Z1376,Z1376⟩,Z2623,(R Z4071 u96 96),(R Z5435 u96 96)⟩,⟨⟨(R u100 Z1750 100),Z7570,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2963 121),(R (R Z4771 u76 76) u96 96),(R (R (R Z5605 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5641 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1893,(R Z7623 u104 104),Z1893,Z1893⟩,Z3071,(R Z4815 u76 76)⟩,⟨⟨(R u74 Z685 74),(R (R Z5840 u56 56) u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z2242,Z7827,Z2242,Z2242⟩,Z3525,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z1109,(R Z7189 u80 80),Z1109,Z1109⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3782,(R Z5259 u107 107)⟩,⟨⟨(R u62 Z1510 62),(R (R (R Z7439 u80 80) u88 88) u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2666,(R Z4371 u96 96),Z5486⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5727,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1971 u104 104),(R Z7697 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3123 u122 122),(R Z4857 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z6912 u70 70) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2295,Z3616,Z5007⟩,⟨⟨Z1235,(R (R Z7238 u28 28) u88 88),Z1235,Z1235⟩,(R (R Z2506 u80 80) u104 104),Z3863,(R Z5280 u107 107)⟩,⟨⟨(R (R Z1629 u28 28) u64 64),(R Z7477 u80 80),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2772,(R (R Z4541 u56 56) u120 120),(R Z5533 u107 107)⟩⟩,⟨⟨⟨Z503,(R Z5759 u107 107),Z503,Z503⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z7735 u28 28),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,Z3328,(R Z4889 u76 76)⟩,⟨⟨(R u20 Z926 20),(R (R Z6954 u70 70) u104 104),(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z2347 u125 125),Z3677,Z5034⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7274,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2582,Z3886,Z5420⟩,⟨⟨Z1706,(R Z7519 u88 88),Z1706,Z1706⟩,(R u57 Z2939 57),(R (R Z4699 u56 56) u120 120),Z5560⟩⟩,⟨⟨⟨Z635,(R Z5796 u107 107),Z635,Z635⟩,⟨(R Z2160 u10 10),(R Z7765 u28 28),(R Z2160 u10 10),(R Z2160 u10 10)⟩,Z3439,Z4935⟩,⟨⟨(R Z1046 u53 53),(R (R Z6992 u28 28) u70 70),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u126 Z2386 126),Z3733,Z5220⟩,⟨⟨Z1391,(R Z7402 u80 80),Z1391,Z1391⟩,Z2640,Z4195,(R (R (R Z5440 u56 56) u96 96) u120 120)⟩,⟨⟨Z1765,(R (R Z7583 u88 88) u104 104),Z1765,Z1765⟩,(R u62 (R u57 Z2971 57) 62),(R Z4776 u76 76),(R Z5610 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1905 117),Z7630,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z5860 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2248,Z3572,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R (R Z1127 u70 70) u94 94),Z7203,(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,Z2461,Z3792,Z5263⟩,⟨⟨Z1553,(R (R Z7444 u28 28) u80 80),Z1553,Z1553⟩,(R u20 Z2681 20),Z4391,(R (R Z5500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z5733,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z1981 7),(R Z7701 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4866 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6926 u70 70),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2319 u61 61),Z3620,Z5015⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z7245 u88 88),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3873,Z5286⟩,⟨⟨(R u1 Z1666 1),(R Z7484 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u117 Z2803 117) 126),Z4567,(R (R Z5539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5765 u56 56) u120 120),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u57 Z2095 57),(R Z7739 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6962 u70 70),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u62 Z2356 62),Z3692,Z5040⟩,⟨⟨(R Z1363 u28 28),(R Z7283 u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2589,(R Z4007 u76 76),Z5424⟩,⟨⟨(R Z1735 u36 36),Z7532,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2946 57),(R Z4737 u76 76),Z5575⟩⟩,⟨⟨⟨(R (R Z649 u69 69) u79 79),(R Z5805 u107 107),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u74 Z2169 74),Z7772,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3452,Z4958⟩,⟨⟨(R u117 Z1067 117),(R Z7003 u70 70),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u126 Z2393 126),Z3739,Z5229⟩,⟨⟨Z1447,(R Z7409 u80 80),Z1447,Z1447⟩,Z2646,(R Z4219 u107 107),Z5457⟩,⟨⟨(R u100 Z1794 100),(R Z7591 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z3021 57),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z5617 u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5626 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z7596 u28 28),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u57 Z3032 57),(R Z4803 u76 76)⟩,⟨⟨Z655,(R (R Z5820 u56 56) u120 120),Z655,Z655⟩,⟨Z2194,(R Z7787 u104 104),Z2194,Z2194⟩,Z3501,(R Z4966 u96 96)⟩,⟨⟨Z1082,(R Z7019 u70 70),Z1082,Z1082⟩,(R u63 Z2404 63),Z3760,(R (R Z5238 u96 96) u107 107)⟩,⟨⟨Z1487,(R Z7421 u80 80),Z1487,Z1487⟩,Z2658,(R (R Z4243 u56 56) u120 120),(R (R Z5470 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5717 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1927,Z7653,Z1927,Z1927⟩,Z3115,(R (R (R (R Z4835 u56 56) u76 76) u96 96) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z6904 u70 70),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2258,Z3589,(R (R (R Z4988 u56 56) u96 96) u120 120)⟩,⟨⟨(R u7 Z1139 7),Z7218,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2480 u64 64),Z3835,Z5270⟩,⟨⟨(R u63 Z1566 63),(R (R Z7451 u28 28) u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4435 u96 96) u107 107),(R Z5513 u96 96)⟩⟩,⟨⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5744 u56 56) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u7 Z1992 7),(R (R Z7724 u88 88) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z3231 63),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120)⟩,⟨⟨Z864,(R (R (R Z6936 u28 28) u70 70) u80 80),Z864,Z864⟩,Z2334,Z3644,(R Z5023 u107 107)⟩,⟨⟨(R u121 Z1276 121),Z7258,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2548 121),Z3878,Z5296⟩,⟨⟨(R u65 Z1694 65),Z7503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2818 126),Z4623,Z5545⟩⟩,⟨⟨⟨(R (R (R Z570 u4 4) u10 10) u28 28),(R (R Z5776 u56 56) u120 120),(R (R (R Z570 u4 4) u10 10) u28 28),(R (R (R Z570 u4 4) u10 10) u28 28)⟩,⟨(R u121 Z2128 121),(R Z7752 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382,Z4927⟩,⟨⟨(R u20 Z974 20),(R Z6976 u70 70),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u62 Z2365 62),Z3712,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z1373,(R Z7294 u80 80),Z1373,Z1373⟩,Z2613,(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z5432 u96 96)⟩,⟨⟨Z1744,(R Z7559 u104 104),Z1744,Z1744⟩,(R u121 Z2957 121),(R Z4745 u76 76),(R Z5601 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5635 u56 56) u96 96) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z7601,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u121 Z3048 121),(R (R (R Z4810 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z675 u10 10),Z5826,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z2207,Z7792,Z2207,Z2207⟩,Z3512,Z4971⟩,⟨⟨Z1100,(R Z7026 u70 70),Z1100,Z1100⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z3776,(R Z5242 u96 96)⟩,⟨⟨(R (R Z1498 u94 94) u125 125),(R (R Z7436 u80 80) u88 88),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2663,Z4343,(R (R (R Z5478 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z5723 u107 107),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1937,(R (R Z7693 u28 28) u88 88),Z1937,Z1937⟩,(R Z3119 u122 122),(R Z4852 u76 76)⟩,⟨⟨Z774,(R Z6908 u70 70),Z774,Z774⟩,(R u100 Z2282 100),Z3613,Z5004⟩,⟨⟨(R u7 Z1146 7),Z7224,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2503 u80 80),Z3860,Z5275⟩,⟨⟨Z1609,(R Z7458 u80 80),Z1609,Z1609⟩,(R (R u117 Z2767 117) u125 125),(R (R (R Z4459 u56 56) u96 96) u120 120),(R (R (R Z5518 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),(R Z5755 u107 107),(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R Z7730 u88 88),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4883 u76 76)⟩,⟨⟨(R u90 Z899 90),(R (R Z6944 u70 70) u80 80),(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2344 u125 125),Z3663,Z5029⟩,⟨⟨(R u90 (R u74 Z1317 74) 90),Z7263,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,Z2576,Z3882,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u65 Z1701 65),(R Z7513 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2848 u53 53) u56 56),Z4665,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z621,(R Z5790 u107 107),Z621,Z621⟩,⟨Z2147,(R (R Z7761 u28 28) u104 104),Z2147,Z2147⟩,Z3390,Z4931⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z6986 u70 70) u88 88),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,(R u126 Z2380 126),Z3718,Z5212⟩,⟨⟨Z1378,(R Z7353 u28 28),Z1378,Z1378⟩,Z2632,Z4083,(R Z5436 u96 96)⟩,⟨⟨(R u100 Z1752 100),(R (R Z7578 u28 28) u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4773 u76 76),(R Z5606 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1894 u53 53),(R Z7624 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z3092 u64 64),(R (R (R Z4823 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R (R Z5844 u56 56) u120 120),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,⟨Z2243,Z7849,Z2243,Z2243⟩,Z3528,Z4977⟩,⟨⟨(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R Z7192 u28 28) u80 80),(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R (R Z1123 u70 70) u88 88) u94 94)⟩,Z2454,Z3783,Z5260⟩,⟨⟨(R u62 Z1515 62),(R (R Z7440 u80 80) u88 88),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2668,Z4379,(R (R Z5491 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5729 u56 56) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z7698 u88 88),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u62 Z3191 62),(R Z4862 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z6916 u70 70),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2310,Z3617,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u57 Z1248 57),(R Z7239 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2507,Z3864,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z1632 u28 28) u64 64),(R (R Z7480 u80 80) u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2789 62),(R (R Z4543 u56 56) u120 120),Z5534⟩⟩,⟨⟨⟨Z515,Z5761,Z515,Z515⟩,⟨Z2083,(R (R Z7736 u28 28) u104 104),Z2083,Z2083⟩,Z3333,(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨Z943,(R Z6955 u70 70),Z943,Z943⟩,Z2348,Z3689,Z5036⟩,⟨⟨Z1341,Z7276,Z1341,Z1341⟩,Z2584,(R Z3983 u76 76),Z5421⟩,⟨⟨Z1712,(R Z7520 u88 88),Z1712,Z1712⟩,(R u57 Z2940 57),(R (R Z4723 u56 56) u120 120),(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨Z644,(R (R (R Z5799 u56 56) u107 107) u120 120),Z644,Z644⟩,⟨(R Z2161 u10 10),(R Z7766 u28 28),(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3443,Z4952⟩,⟨⟨Z1054,(R (R Z6999 u28 28) u70 70),Z1054,Z1054⟩,(R u126 Z2388 126),Z3735,(R Z5222 u96 96)⟩,⟨⟨Z1393,(R Z7405 u80 80),Z1393,Z1393⟩,Z2643,Z4199,(R Z5441 u96 96)⟩,⟨⟨Z1782,(R Z7588 u28 28),Z1782,Z1782⟩,Z3018,(R Z4777 u76 76),(R Z5611 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5711,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1914 117),(R Z7634 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3103,(R (R Z4830 u76 76) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5866 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2249,Z3574,(R Z4983 u96 96)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u94 94),(R Z7204 u88 88),(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,Z2463,Z3823,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z1554,(R (R Z7445 u28 28) u80 80),Z1554,Z1554⟩,Z2694,Z4399,(R (R Z5506 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5735 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1984 7),(R Z7702 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3201 126),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z6929 u70 70),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2320 u61 61),Z3632,Z5016⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7248 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u121 Z2541 121),Z3874,Z5287⟩,⟨⟨(R u1 Z1672 1),(R Z7486 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4579 u56 56) u120 120),Z5540⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5768,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u121 Z2115 121),(R Z7740 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372,Z4922⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6965 u70 70),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u62 Z2358 62),Z3696,Z5042⟩,⟨⟨(R Z1364 u28 28),(R Z7284 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2607 u122 122),(R Z4011 u76 76),Z5425⟩,⟨⟨(R u100 Z1739 100),(R Z7534 u104 104),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2947 57),(R (R Z4738 u76 76) u96 96),(R (R Z5584 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z650 u69 69),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u74 Z2171 74),Z7774,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3454,Z4959⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z7005 u70 70),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u126 Z2394 126),Z3741,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R Z1469 u61 61),(R (R Z7412 u80 80) u88 88),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2652,Z4223,Z5458⟩,⟨⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z7592 u28 28) u104 104),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z3022 57),(R Z4782 u76 76),(R (R Z5618 u96 96) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19678 ok19678)
