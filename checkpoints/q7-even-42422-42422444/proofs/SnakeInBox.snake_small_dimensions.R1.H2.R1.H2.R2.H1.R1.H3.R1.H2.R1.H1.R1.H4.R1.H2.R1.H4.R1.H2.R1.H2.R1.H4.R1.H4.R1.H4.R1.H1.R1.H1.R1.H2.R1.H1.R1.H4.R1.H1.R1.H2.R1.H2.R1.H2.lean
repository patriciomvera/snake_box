import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s40927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 101165807747104) (lf 57349)) (node (lf 1318945) (lf 1117009264881107028) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 138001058578458) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 3490135) (lf 882802288686039088) (lf 614411)) (node (lf 58827026571307) (lf 7379562406379015110684) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583948873) (lf 7896107289032050409536) (lf 7583948873) (lf 7583948873)) (node (lf 131407411962059) (lf 1130522266879852612) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1053947873035026472) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917878962176150) (lf 9150620998433449492552) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153054011731837104) (lf 792708305905909768) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269787) (lf 1008906381418037302) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 8412679162496524402732) (lf 4094009373) (lf 4094009373)) (node (lf 761947) (lf 16845283398) (lf 761947) (lf 761947)) (node (lf 2105595) (lf 127555697999884) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597573) (lf 3195179) (lf 96761721258020) (lf 1597573)) (node (lf 123708011454621) (lf 1053965467436007520) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502109321) (lf 954868679756480570) (lf 119310502109321) (lf 119310502109321)) (node (lf 129757741859012) (lf 1130514567882424352) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 647185) (lf 3490145) (lf 972888582535184458) (lf 647185)) (node (lf 33538393350187) (lf 7896161312436369653788) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 8265105220901695832128) (lf 6107619411) (lf 6107619411)) (node (lf 893029) (lf 138004683096174) (lf 893029) (lf 893029))) (node (node (lf 10537312389) (lf 864776899690758172) (lf 10537312389) (lf 10537312389)) (node (lf 1466531) (lf 1117010363385823272) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438565960) (lf 8634103163766457532500) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056371) (lf 999873890375745544) (lf 2056371) (lf 2056371))) (node (node (lf 981870491076804746) (lf 116557561364538) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362575905) (lf 864791188308705334) (lf 4362575905) (lf 4362575905)) (node (lf 53332690034775) (lf 1130522262853320712) (lf 53332690034775) (lf 53332690034775)) (node (lf 17248821441) (lf 6125039689778361270292) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 8781415882289246978086) (lf 2483134469)) (node (lf 12013854883) (lf 1116978477548240924) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1117002666804314170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365787996386) (lf 1130500274633703462) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1695903) (lf 3211631) (lf 1071967769371164742) (lf 1695903)) (node (lf 129753983303820) (lf 8634085118581622439964) (lf 129753983303820) (lf 129753983303820)) (node (lf 102762974726248130400632852) (lf 9150593972437638709312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211023) (lf 8191020976244990836744) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 116557292929064) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 9150639020528540401750) (lf 14564368585) (lf 14564368585)) (node (lf 7986798679) (lf 666609715362562060) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 900825483422728199) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 1130514566540247052) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260681) (lf 8781442895090918227990) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3195211) (lf 972868784883286054) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 8043600157037493141532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1117012562409111610) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465828) (lf 1130525563669954602) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1026920777309929512) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 8855392028460266979400) (lf 52232775720983) (lf 52232775720983)) (node (lf 1080995317913600174) (lf 720650711867850760) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10805747849) (lf 1053936880133685292) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 7896071249239915102252) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 9150612004428334268512) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 136905775456473) (lf 720652908609404940) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846487) (lf 1116998270033264704) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 8412670160794827784246) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564942040) (lf 1130491477466808342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227925) (lf 828753601236353050) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548869) (lf 3326241) (lf 972865486348402720) (lf 548869)) (node (lf 87046201075363972919820304) (lf 1008923970718318603) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899528773) (lf 8855446061760190873654) (lf 4899528773) (lf 4899528773)) (node (lf 15504007331) (lf 1130522264061280282) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3342681) (lf 1071953475719970864) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 8265006121918684200988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 598033) (lf 8633977051981774651456) (lf 598033) (lf 598033)) (node (lf 9224444023324234498218) (lf 138003205521478) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161240211) (lf 85770966892555) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 981894675969933352) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 8265105231896812109908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974947) (lf 101164197134344) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1053942375476805643) (lf 50031738740763) (lf 50031738740763)) (node (lf 532539) (lf 9150566939844758159404) (lf 532539) (lf 532539)) (node (lf 6510321693) (lf 1130484879457419272) (lf 6510321693) (lf 6510321693)) (node (lf 2105565) (lf 1044946173620207628) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1204363) (lf 3391789) (lf 122058139484196) (lf 1204363)) (node (lf 123708011454609) (lf 1053968765970890854) (lf 123708011454609) (lf 123708011454609)) (node (lf 118760746287240) (lf 1026926274868150330) (lf 118760746287240) (lf 118760746287240)) (node (lf 65428391780423) (lf 1130534359092019232) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187979) (lf 3424613) (lf 127558248497246) (lf 1187979)) (node (lf 59926403964965) (lf 8486457122796149047324) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916739) (lf 8855401031261475225664) (lf 14295916739) (lf 14295916739)) (node (lf 15906726117) (lf 828739306377019400) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295408773) (lf 963856091224653852) (lf 14295408773) (lf 14295408773)) (node (lf 1507506) (lf 1117012562409111592) (lf 1507506) (lf 1507506)) (node (lf 136903762043093) (lf 9150666041026793046100) (lf 136903762043093) (lf 136903762043093)) (node (lf 1126035161941164210) (lf 1044953869933281288) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888236557) (lf 123151745236999) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 981884780365168694) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087639) (lf 1130534357481406472) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 81368558370836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 7969786164642314584102) (lf 10000343173)) (node (lf 1017911383730471075) (lf 7379472334386467536924) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1053955576127045770) (lf 1053958868151468090) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1108016365787996326) (lf 137999849930790) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1140957193) (lf 3408241) (lf 127558247759942) (lf 1140957193)) (node (lf 3288719399) (lf 8855464061865049227292) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 8634112159970596012096) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449960527) (lf 6493929528659879837704) (lf 7449960527) (lf 7449960527))) (node (node (lf 118209782145171) (lf 126452897726504) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 864785690750566444) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 8634085152666482901082) (lf 16711950553) (lf 16711950553)) (node (lf 16712130775) (lf 1044916486805815308) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230797) (lf 963875882702389312) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 9150449851752004452406) (lf 15235375299) (lf 15235375299)) (node (lf 6510338137) (lf 1130485979774369812) (lf 6510338137) (lf 6510338137)) (node (lf 3195149) (lf 882787995034877974) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 8191327237512327004198) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 909391) (lf 1080987063388209210) (lf 909391) (lf 909391)) (node (lf 1925227) (lf 138000521019440) (lf 1925227) (lf 1925227))) (node (node (lf 792721505079361672) (lf 3539321) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941189365801) (lf 117653516009512) (lf 26941189365801) (lf 26941189365801)) (node (lf 65427317907527) (lf 8412679177889687191624) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129856946225) (lf 74771488604168) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14563844233) (lf 100064886734902) (lf 14563844233) (lf 14563844233)) (node (lf 16711688377) (lf 8486367059599694495788) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 9150639028225121796196) (lf 122610245066955) (lf 122610245066955)) (node (lf 136904835801273) (lf 7969714092754625363980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253979) (lf 1008916276754251848) (lf 253979) (lf 253979)) (node (lf 125907571875973) (lf 9150539923744552026166) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564909216) (lf 1130500273559961622) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227927) (lf 999900282681540634) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 1044953871543894048) (lf 286739)) (node (lf 123705863954589) (lf 1080981567373705302) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528713) (lf 9150611981338590085174) (lf 4899528713) (lf 4899528713)) (node (lf 13134604257418382426180) (lf 1130534358689366042) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 95118293082253) (lf 3473755) (lf 1071984266475061296) (lf 95118293082253)) (node (lf 129204227498147) (lf 8855301932278463594524) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510157841) (lf 8043735284817523802176) (lf 6510157841) (lf 6510157841)) (node (lf 1941613) (lf 1130522267282505802) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 9328607239) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080961229026328720) (lf 1117002666804314152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 9150548947436481200212) (lf 66526426882133) (lf 66526426882133)) (node (lf 679987) (lf 127555697967112) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 1116992772206690358) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 483383) (lf 9150593961442522431532) (lf 483383) (lf 483383)) (node (lf 15101305051) (lf 137997836386312) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 675621312663830548) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3260721) (lf 118753161953316) (lf 1597587)) (node (lf 2885984291) (lf 1117024658043895920) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296242312) (lf 1116998268757737530) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13208400242012121219142) (lf 16845832228) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695889) (lf 3408231) (lf 972885277557702724) (lf 1695889)) (node (lf 59926672416805) (lf 8265105201110486532124) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 8486484164185122619456) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 5534689829625983565832) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 1116978478555529244) (lf 14295474325) (lf 14295474325)) (node (lf 1507476) (lf 1117019159478976552) (lf 1507476) (lf 1507476)) (node (lf 15101272279) (lf 8855419057754612645974) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 125353654517818) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441873568) (lf 1053942375476838454) (lf 140750441873568) (lf 140750441873568)) (node (lf 123710025195727) (lf 1130488178260787212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 101165002440724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 101166210400294) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 8633850931400998748188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614469) (lf 1008923970718318650) (lf 614469) (lf 614469)) (node (lf 128108608659657) (lf 138004279902246) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731785) (lf 3359091) (lf 8781650096957661364312) (lf 2214731785)) (node (lf 385067) (lf 981879282806915112) (lf 385067) (lf 385067)) (node (lf 121510330671253) (lf 9150639008433912496192) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090831) (lf 7969669054559328321544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416376981) (lf 136348502523944) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 1008900880973905964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189259) (lf 8634103167064992415834) (lf 52233044189259) (lf 52233044189259)) (node (lf 16577650871) (lf 675616914617319436) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 1008911876090232843) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778560579) (lf 8265042165009354391606) (lf 6778560579) (lf 6778560579)) (node (lf 6510288929) (lf 1130494775867523092) (lf 6510288929) (lf 6510288929)) (node (lf 3162383) (lf 1044953870872805398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9731907717) (lf 3260753) (lf 972878685991010346) (lf 9731907717)) (node (lf 1035927981531652230) (lf 963856087936090140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 1117018059967332410) (lf 6375989319) (lf 6375989319)) (node (lf 61030076801099) (lf 138004279984176) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 128649974464552) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 8265123239698251857992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363561) (lf 747672309632122888) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139169) (lf 900819990092513334) (lf 14564139169) (lf 14564139169)) (node (lf 3959840795) (lf 8265042159511796252716) (lf 3959840795) (lf 3959840795)) (node (lf 9224371956933029675210) (lf 9150666053121420951658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531562716496056) (lf 7453250294686092181516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 778271) (lf 1080973870792310856) (lf 778271) (lf 778271)) (node (lf 1026930679425286276) (lf 8486466144289054965814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181475939) (lf 1130525562327777302) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 7969903251635556663322) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 972868784883023908) (lf 1106053)) (node (lf 10805813393) (lf 1117012563684425818) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 8855491097756464660534) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307766132933) (lf 1130500274231050272) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 774698310208405636) (lf 3277151) (lf 111063023042630) (lf 774698310208405636)) (node (lf 1053936882281627786) (lf 8043681221830785957916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839167571) (lf 8634031095177303195712) (lf 5839167571) (lf 5839167571)) (node (lf 7315742765) (lf 1130525566756962392) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295408787) (lf 123154362793995) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 1117009263874179112) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 8486511196778003169364) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023635) (lf 1044942874816839688) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 105562444922938) (lf 120407060603027) (lf 120407060603027)) (node (lf 450591) (lf 8634112148975479734316) (lf 450591) (lf 450591)) (node (lf 15101304989) (lf 138001058430984) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 693635711173345300) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 999917870841004068) (lf 1409359877)) (node (lf 6644097059) (lf 954848888546983964) (lf 6644097059) (lf 6644097059)) (node (lf 7181262915) (lf 1008916274136809530) (lf 7181262915) (lf 7181262915)) (node (lf 128108608643239) (lf 138003608223780) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 3391851) (lf 1044953873959813188) (lf 1302663)) (node (lf 130304007577741) (lf 8634058096983858167836) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 62129856929871) (lf 828743704423596040) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256632915856606773254) (lf 3892641799) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691307031) (lf 7084369473998944649260) (lf 3691307031) (lf 3691307031)) (node (lf 123709622493385) (lf 8855446079352376918102) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 128652189450298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294659) (lf 7822284278442500816950) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 1130496974353940492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3514795) (lf 828747003898052630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3293511) (lf 127555698212902) (lf 188423)) (node (lf 56628003282983) (lf 7084369465202851627036) (lf 56628003282983) (lf 56628003282983)) (node (lf 892997) (lf 1026940568519524410) (lf 892997) (lf 892997)) (node (lf 136905372803301) (lf 1130511270018580522) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 270353) (lf 3506547) (lf 270353) (lf 270353)) (node (lf 909359) (lf 100059450884136) (lf 909359) (lf 909359)) (node (lf 990909030104334484) (lf 8265096218100487585864) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 131407411994799) (lf 7969687068957837836296) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14563942551) (lf 94567328596012) (lf 14563942551) (lf 14563942551)) (node (lf 1515703) (lf 1080958476085575724) (lf 1515703) (lf 1515703)) (node (lf 52232909905947) (lf 8855491117547673960538) (lf 52232909905947) (lf 52232909905947)) (node (lf 206716307161204) (lf 828747003226963980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 1053947873035026439) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 9150485880549023481910) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179297) (lf 1130514567077117972) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293455) (lf 828750302701420570) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3424597) (lf 101166881488944) (lf 1138699)) (node (lf 26940786663433) (lf 1035913683047759900) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1080992560946430010) (lf 16040714443) (lf 16040714443)) (node (lf 13355938164705535475754) (lf 138003206307928) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 963875879145439272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 8634085142770878251080) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419314353) (lf 765686708141637640) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878685320429716) (lf 963870384875814966) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4094124077) (lf 8265096202707324796972) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 16845283364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 893021) (lf 792710504929165324) (lf 893021) (lf 893021))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 8412697182392592056374) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024035) (lf 137999044345882) (lf 6913024035) (lf 6913024035)) (node (lf 3326235) (lf 87965628137504) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 972878685319921696) (lf 90117)) (node (lf 53330676293661) (lf 981902375571374166) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 8412724203990356328502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 1130511268944838682) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 3178841) (lf 909823886718713904) (lf 1155211)) (node (lf 32438613270563) (lf 7822284264148849655836) (lf 32438613270563) (lf 32438613270563)) (node (lf 7584096335) (lf 8043681241621995257920) (lf 7584096335) (lf 7584096335)) (node (lf 131407411962027) (lf 1130525565414785092) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 1080969471201902632) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 9150639012831959007304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731804336) (lf 7969786148149640167432) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 50029859676187) (lf 1026920779927552054) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362559543) (lf 8265123224305089069100) (lf 4362559543) (lf 4362559543)) (node (lf 6241869853) (lf 138002266234954) (lf 6241869853) (lf 6241869853)) (node (lf 2056429) (lf 882782497476739084) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1204359) (lf 3244331) (lf 972874282441244708) (lf 1204359)) (node (lf 12953329809) (lf 1080987064931844192) (lf 12953329809) (lf 12953329809)) (node (lf 128106595131529) (lf 963875879145439290) (lf 128106595131529) (lf 128106595131529)) (node (lf 129757943210180) (lf 1130522264463933472) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 647199) (lf 3514795) (lf 999917876880851032) (lf 647199)) (node (lf 26941055131661) (lf 8043735265026314502172) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 8412679173491640680512) (lf 5839151123) (lf 5839151123)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613))) (node (node (lf 1286293) (lf 900805696441352220) (lf 1286293) (lf 1286293)) (node (lf 1466515) (lf 1008926169741606952) (lf 1466515) (lf 1466515)) (node (lf 12691900407449987498056) (lf 9150611997831264501844) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1859795) (lf 127552476200968) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 117656804573242) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362477601) (lf 900819985864540214) (lf 4362477601) (lf 4362477601)) (node (lf 6510338139) (lf 1130525561388253192) (lf 6510338139) (lf 6510338139)) (node (lf 1157561459784024256) (lf 828750302298767380) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 828759099599880230) (lf 2483200005)) (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 963886874261880890) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266394278) (lf 101166210785318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695919) (lf 3244399) (lf 999917870841004102) (lf 1695919)) (node (lf 129754184654988) (lf 8855446047466539712540) (lf 129754184654988) (lf 129754184654988)) (node (lf 102762974708232082422267924) (lf 8634103152771341254720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584210991) (lf 1044916486537379848) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282224791) (lf 117656804573224) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 8633895976193365557292) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 9150666042126304673878) (lf 16711885013) (lf 16711885013)) (node (lf 7986798647) (lf 7453151215494289850380) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 900825487650652224) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 8486367065097252634678) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 1130522263121756172) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293449) (lf 101165136658454) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3342667) (lf 999890383050162214) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 8264961085922410414108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 647243) (lf 1026943867054456890) (lf 647243) (lf 647243)) (node (lf 1080992019110461640) (lf 138004279935018) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 1080963973643681832) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 9150539933640156676168) (lf 48934106488855) (lf 48934106488855)) (node (lf 1080995317645164718) (lf 7969714090555602108424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12416458901) (lf 1080958477897957420) (lf 12416458901) (lf 12416458901)) (node (lf 1581241) (lf 8043645201829859950636) (lf 1581241) (lf 1581241)) (node (lf 12765570287955624935450) (lf 9150639026026098540640) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 136905775325369) (lf 6125039685380314759180) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270367) (lf 954873081225707592) (lf 270367) (lf 270367)) (node (lf 125908377182403) (lf 8486457137089800208438) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 137998775910422) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326229) (lf 828755800259641370) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 127554086813728) (lf 155659)) (node (lf 10625756967207516225552) (lf 1026938371845161046) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964805) (lf 9150593966940080570422) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 999883787524096026) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155085) (lf 3359067) (lf 8191327243009885143088) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8412580074508629049372) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 925793) (lf 8855337980866691924032) (lf 925793) (lf 925793)) (node (lf 9224444023324234301610) (lf 138003608223814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 9060024331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 1008916274136809512) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 8412679184486756958292) (lf 1777753) (lf 1777753)) (node (lf 974931) (lf 909828288926007304) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 1053942377691824182) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362526767) (lf 8486511174787770613804) (lf 4362526767) (lf 4362526767)) (node (lf 761941) (lf 1130485978969063432) (lf 761941) (lf 761941)) (node (lf 1941725) (lf 8191327223218675843084) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335435) (lf 3457325) (lf 15570763812) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1080990363466727526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127556839309448) (lf 1035933474257109050) (lf 127556839309448) (lf 127556839309448)) (node (lf 65428391780391) (lf 137999849668644) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1187975) (lf 3457381) (lf 1071978769453793374) (lf 1187975)) (node (lf 33538124898317) (lf 8634031075386093895708) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916691) (lf 9150548936441364922432) (lf 14295916691) (lf 14295916691)) (node (lf 15906726061) (lf 7231754255613330292744) (lf 15906726061) (lf 15906726061))) (node (node (lf 1745045) (lf 1008892087498440732) (lf 1745045) (lf 1745045)) (node (lf 12349489300) (lf 1080987063388209192) (lf 12349489300) (lf 12349489300)) (node (lf 14564384981) (lf 8265123247394833252438) (lf 14564384981) (lf 14564384981)) (node (lf 991349) (lf 8781623031379431981064) (lf 991349) (lf 991349))) (node (node (lf 15944730714125) (lf 123154362794042) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1008906378532044854) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376054863) (lf 666609718516678668) (lf 6376054863) (lf 6376054863)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1044931881713664038) (lf 13221568645)) (node (lf 55528357437477) (lf 7822194192156302082076) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398212746) (lf 1080980466318344250) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1108016365720846502) (lf 1130514568285077542) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731789) (lf 3441009) (lf 130857453862982) (lf 2214731789)) (node (lf 401455) (lf 9150638988642703196188) (lf 401455) (lf 401455)) (node (lf 117112149942421) (lf 8855473088855513284672) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449927759) (lf 828744803935240200) (lf 7449927759) (lf 7449927759))) (node (node (lf 7896026205551422750854) (lf 128651921014824) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 828762948696850582) (lf 900814488306401324) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711885001) (lf 8855446081551400173658) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 8781316788803793485836) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 981890281211904064) (lf 88521223348365) (lf 88521223348365)) (node (lf 1017928978064244931) (lf 7822320307239519846454) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 53332690018337) (lf 1130488178797658132) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 972859988790263830) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 1044953871946547238) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 864776894657544220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084363) (lf 1130514568956166192) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 119852807700520) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 8486466154184659615816) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584210993) (lf 972852292208590856) (lf 7584210993) (lf 7584210993))) (node (node (lf 14564139157) (lf 864791193073483830) (lf 14564139157) (lf 14564139157)) (node (lf 4094124075) (lf 8633941012189639344172) (lf 4094124075) (lf 4094124075)) (node (lf 122610245066907) (lf 9150666049822886068324) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315186392) (lf 127552744357900) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6375596059) (lf 1008916274136809483) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 8043744286519220420662) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214430691488) (lf 137998776188950) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277079) (lf 127555698114586) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 792724797103849508) (lf 548883)) (node (lf 12953329823) (lf 1117010364392734806) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964745) (lf 8634112154473037873206) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134604257418382426148) (lf 137999446999072) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 95118293049477) (lf 3490139) (lf 107764488126532) (lf 95118293049477)) (node (lf 783720904639398026) (lf 9150449837458353291292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583899665) (lf 8265096213702441074752) (lf 7583899665) (lf 7583899665)) (node (lf 7584194667) (lf 1130525565817438282) (lf 7584194667) (lf 7584194667))) (node (node (lf 1243008891726479364) (lf 105562176487435) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8855301943827497320592) (lf 963886874261880872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 8265123246295321624660) (lf 53332287348809) (lf 53332287348809)) (node (lf 13651122103079349665842) (lf 882780298453483528) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590957989897410068490) (lf 1116992772475125814) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483375) (lf 8634103141776224976940) (lf 483375) (lf 483375)) (node (lf 14832853205) (lf 1130494775062216712) (lf 14832853205) (lf 14832853205)) (node (lf 909407) (lf 693635708891643924) (lf 909407) (lf 909407)))) (node (node (node (lf 1597603) (lf 3309873) (lf 122052099489828) (lf 1597603)) (node (lf 6644080675) (lf 774704900767809564) (lf 6644080675) (lf 6644080675)) (node (lf 1663051) (lf 954873077803057210) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 138001863180324) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302667) (lf 3424615) (lf 999906875724578884) (lf 1302667)) (node (lf 90673421238059478307602444) (lf 9150548916650155622428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569923) (lf 8634058116775067467840) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 5682263782215928414216) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 1116978478823964700) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1117021358502264872) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 9150566962934502342742) (lf 136903762043081) (lf 136903762043081)) (node (lf 991351) (lf 5903624713299868942348) (lf 991351) (lf 991351))) (node (node (lf 33537319477269) (lf 126452897726522) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750441808032) (lf 1080963973643714614) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025195679) (lf 1130491476795719692) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 972878684514615316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 909828290939273254) (lf 882786900221427845)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 761931) (lf 1035945568885194810) (lf 761931) (lf 761931)) (node (lf 136905372803303) (lf 1130534359494672422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473609) (lf 3391859) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1026915279751708712) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 9150666030031676768320) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192090799) (lf 1044917586049024008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563860629) (lf 136347495235595) (lf 14563860629) (lf 14563860629)) (node (lf 1107986675685179542) (lf 1026915279751823404) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52233044189211) (lf 9150612001129799385178) (lf 52233044189211) (lf 52233044189211)) (node (lf 1117028512710705334) (lf 693631310845132812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 720662262378037388) (lf 1008911878976176192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 8412616117599299239990) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517664) (lf 1130496974890811412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211535) (lf 1071984264730230806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490004101) (lf 3342673) (lf 127555698245674) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 981870486714007580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1053968763756265530) (lf 7449731143) (lf 7449731143)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446953) (lf 131948912001064) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 9150566955237920948296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 7969741112153366380552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139145) (lf 900819990360948790) (lf 14564139145) (lf 14564139145)) (node (lf 3959775259) (lf 8412616112101741101100) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029675162) (lf 137997837049864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058409375531192) (lf 7969759128750899150860) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805829787) (lf 1117002667811340360) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 8634040096878999814198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806339) (lf 138004279771158) (lf 6778806339) (lf 6778806339)) (node (lf 3195163) (lf 8191327230915257237530) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 127554757672996) (lf 1138821)) (node (lf 12953329821) (lf 1026943869403299936) (lf 12953329821) (lf 12953329821)) (node (lf 5973286921) (lf 9150639002936354357302) (lf 5973286921) (lf 5973286921)) (node (lf 1062977070778040516) (lf 138001058627616) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 774704907479523466) (lf 3318163) (lf 118759604551750) (lf 774704907479523466)) (node (lf 1053937981793255562) (lf 8265042150715703230492) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107603027) (lf 8855392024062220468288) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 1130534362850115672) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537312403) (lf 85770966990876) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 981902372551442472) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 8634085149367948017748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 8781532959386884407304) (lf 2023603) (lf 2023603))) (node (node (lf 711654513434574986) (lf 109960223064122) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11732417493144888000542) (lf 8855491092258906521644) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997)) (node (lf 17249018049) (lf 7969687075554907602964) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 1071975465952673828) (lf 2483101701)) (node (lf 3422904355) (lf 981870486713860124) (lf 3422904355) (lf 3422904355)) (node (lf 7181393995) (lf 1026930672914726970) (lf 7181393995) (lf 7181393995)) (node (lf 135805726957799) (lf 16846225444) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 3441003) (lf 1044957172494745668) (lf 1433735)) (node (lf 96768634470540) (lf 9150566931048665137180) (lf 96768634470540) (lf 96768634470540)) (node (lf 51132995625029) (lf 8486511185782886891584) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856929839) (lf 7231790284410349322248) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10256777031044682629126) (lf 9060171816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7986405415) (lf 7379517379178834346028) (lf 7986405415) (lf 7986405415)) (node (lf 136904298930389) (lf 9150593984532266614870) (lf 136904298930389) (lf 136904298930389)) (node (lf 974951) (lf 6493920523659648335884) (lf 974951) (lf 974951))) (node (node (lf 85837127663781805736280076) (lf 131950724382778) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033746499) (lf 7896071254737473241142) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 1130500272888872972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178761) (lf 720658408449245206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3342663) (lf 1071957877524906022) (lf 319495)) (node (lf 56628540153895) (lf 7379517370382741323804) (lf 56628540153895) (lf 56628540153895)) (node (lf 565261) (lf 1035947767908483130) (lf 565261) (lf 565261)) (node (lf 132506789388489) (lf 138000118366250) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 864791188308672552) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573102740) (lf 8412670170690432434248) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317913796814) (lf 1044919785072312328) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416376969) (lf 864785695783780396) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 1116987273641410604) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 9150639022727563657306) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988264583256) (lf 693631313126834188) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489035404) (lf 1053947873035026443) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778691653) (lf 7896161326730020814902) (lf 6778691653) (lf 6778691653)) (node (lf 141302345490593) (lf 1130525562193559572) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326223) (lf 720660607472500762) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3473749) (lf 972878686393663536) (lf 106507)) (node (lf 26940786647049) (lf 1053928081825677340) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 1117021358502264890) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535279146) (lf 138003608961118) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 981890277923356712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881943) (lf 9150593976835685220424) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837160) (lf 8781415865796572561416) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 972878684649324680) (lf 963870385144250422) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4094124061) (lf 8412670155297269645356) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 137999850315814) (lf 1810525) (lf 1810525)) (node (lf 892989) (lf 1044931879968833548) (lf 892989) (lf 892989))) (node (node (lf 14966579355) (lf 1035944471588290644) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 8486484158687564480566) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459491) (lf 1130494776270176282) (lf 7181459491) (lf 7181459491)) (node (lf 3391773) (lf 828753601639006240) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 882793492593016864) (lf 155653)) (node (lf 10625612834976808796176) (lf 981902372551442443) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 8486511180285328752694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 137999044624410) (lf 15772475619) (lf 15772475619))) (node (node (lf 1269899) (lf 3227993) (lf 972874282441424944) (lf 1269899)) (node (lf 58827831877675) (lf 7896071240443822080028) (lf 58827831877675) (lf 58827831877675)) (node (lf 794697) (lf 8265042170506912530496) (lf 794697) (lf 794697)) (node (lf 131407411765419) (lf 1130534361507938372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1116998268757737512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108004270019068054) (lf 9150666034429723279432) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153054011597586608) (lf 8781442887394336833544) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 50029725442067) (lf 1035927979182309430) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362559535) (lf 8634058105779951190060) (lf 4362559535) (lf 4362559535)) (node (lf 6510321749) (lf 138003608412254) (lf 6510321749) (lf 6510321749)) (node (lf 2056413) (lf 972854491232124940) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1335431) (lf 3260715) (lf 127555160375332) (lf 1335431)) (node (lf 15100813457) (lf 1117015861950873696) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906121) (lf 981890277923356730) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 1130525562998865952) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3375461) (lf 127557845844056) (lf 647215)) (node (lf 59926672416811) (lf 8265096193911231774748) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430150867) (lf 8486466149786613104704) (lf 14430150867) (lf 14430150867)) (node (lf 892973) (lf 5682227753418909384712) (lf 892973) (lf 892973))) (node (node (lf 14295474325) (lf 954848891969896476) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 1026940568519524392) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 9150621005030519259220) (lf 123709622509781) (lf 123709622509781)) (node (lf 1859763) (lf 1071931485487415304) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 117657073008698) (lf 1286173) (lf 1286173)) (node (lf 1441187618913386528) (lf 954863182198292534) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338135) (lf 127552476585992) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 720657308937617428) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 792724798580326438) (lf 4630683653)) (node (lf 12013887651) (lf 774704901707366428) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 981901273039798330) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071984270166999206) (lf 138001058676774) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7600842271574581133446) (lf 3285391) (lf 127557845057606) (lf 7600842271574581133446)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 8855464081656258527296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449960551) (lf 675614713312362504) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429708439) (lf 119855827861544) (lf 14429708439) (lf 14429708439)) (node (lf 135802102669463) (lf 8855256905078282829868) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 8412724223781565628506) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 900825483422728203) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 8633941017687197483062) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 1130525561656688652) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326217) (lf 972878684648833046) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3375437) (lf 127554489466918) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 647239) (lf 1035951066443415610) (lf 647239) (lf 647239)) (node (lf 1117024664621465800) (lf 1130534359763107882) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11879456905) (lf 3473785) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1116992771199516712) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 8043744296414825070664) (lf 52232641470535) (lf 52232641470535)) (node (lf 1076488969238724782) (lf 1044923083607244808) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14563942549) (lf 1116987274916986924) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 8265006130714777223212) (lf 16711688377) (lf 16711688377)) (node (lf 12765561280206010400794) (lf 9150666047623862812768) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141303956185305) (lf 828750301761896460) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375612447) (lf 963880280480464968) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 8634031089679745056822) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 1130494776001740822) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 1071944679626948640) (lf 286731)) (node (lf 10805829789) (lf 1035945571099918422) (lf 10805829789) (lf 10805829789)) (node (lf 40136939708425) (lf 8634103147273783115830) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442787) (lf 1130525562596212762) (lf 15772442787) (lf 15772442787))) (node (node (lf 3020136461) (lf 3391835) (lf 1044953872617635888) (lf 3020136461)) (node (lf 90068884532267569981440010) (lf 8486367050803601473564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 794641) (lf 9150485886046581620800) (lf 794641) (lf 794641)) (node (lf 9224435015574619766954) (lf 16846225478) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1220629) (lf 100064886702087) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 1035937872303685672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 8634040113371674230868) (lf 53332287348821) (lf 53332287348821)) (node (lf 811091) (lf 972878683709308936) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 1080963975187660854) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532535) (lf 8634085127377715462188) (lf 532535) (lf 532535)) (node (lf 6241820701) (lf 1130488177992351752) (lf 6241820701) (lf 6241820701)) (node (lf 140754267504860) (lf 1044953870201716748) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 1597579) (lf 3178801) (lf 130854232637476) (lf 1597579)) (node (lf 1335331) (lf 1080992562758418538) (lf 1335331) (lf 1335331)) (node (lf 1044953874296242312) (lf 1053947873035026490) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61029808136231) (lf 138000118136868) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3506533) (lf 130857454469230) (lf 1302673)) (node (lf 59926403964941) (lf 8855392004271011168284) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698602707) (lf 8265123235300205346880) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 630578719320277000) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312389) (lf 1008892087766876188) (lf 10537312389) (lf 10537312389)) (node (lf 12349489300) (lf 1117015860944044072) (lf 12349489300) (lf 12349489300)) (node (lf 123709622509769) (lf 8412697199984778100822) (lf 123709622509769) (lf 123709622509769)) (node (lf 958565) (lf 1044957168468213768) (lf 958565) (lf 958565))) (node (node (lf 33537051025429) (lf 123154631229498) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115221553312) (lf 1026920777309962294) (lf 106115221553312) (lf 106115221553312)) (node (lf 105784551419033653416149022) (lf 1130484879725854732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3252619) (lf 747678906701889556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8781442903887011250214) (lf 10000375941)) (node (lf 55528088969221) (lf 8412490002516081475612) (lf 55528088969221) (lf 55528088969221)) (node (lf 1053962173196812426) (lf 1117009263874179130) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404901) (lf 1130522264866586662) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473613) (lf 3457393) (lf 8191327257303536304202) (lf 3288473613)) (node (lf 7449485359) (lf 94561892663336) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 9150620994035402981440) (lf 121510599237829) (lf 121510599237829)) (node (lf 110620845065368920025317422) (lf 7231799291609604079624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805764245) (lf 128652189450280) (lf 10805764245) (lf 10805764245)) (node (lf 1107986675685277862) (lf 954857684640153644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9150593986187843240136) (lf 9150593986731289870426) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16577781975) (lf 5682272791614206427148) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682645) (lf 1008911876090232839) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 6510338081) (lf 1130491477332590612) (lf 6510338081) (lf 6510338081)) (node (lf 3260685) (lf 127553415725078) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605864921497911300) (lf 3178833) (lf 828759099868315690) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 900805692213379100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1053967664244621370) (lf 6375989323) (lf 6375989323)) (node (lf 61030211084331) (lf 1130522265537675312) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 123151745237032) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907479) (lf 8634040106774604464200) (lf 65427317907479) (lf 65427317907479)) (node (lf 1657386792662171696) (lf 828753600028393480) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12416458889) (lf 864791188308672523) (lf 12416458889) (lf 12416458889)) (node (lf 4094124059) (lf 8855301941074556616748) (lf 4094124059) (lf 4094124059)) (node (lf 122610245001371) (lf 9150639029324633423974) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058410315186360) (lf 828753600296828940) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 253975) (lf 1026930675263766600) (lf 253975) (lf 253975)) (node (lf 1026937276696404162) (lf 8265105215404137693238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 1071957876719599642) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 101166210138148) (lf 548899)) (node (lf 15100813471) (lf 1008926172627337306) (lf 15100813471) (lf 15100813471)) (node (lf 5973286981) (lf 8855473083357955145782) (lf 5973286981) (lf 5973286981)) (node (lf 13134604257418382180388) (lf 1130494776672829472) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 6346382602072256233604) (lf 3162463) (lf 972885284000301124) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 7822320292945868685340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473472877395984) (lf 8412670166292385923136) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7315742821) (lf 138004280197194) (lf 7315742821) (lf 7315742821))) (node (node (lf 10182981046450943836164) (lf 109960223064075) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564880016) (lf 1008922871206674472) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769431) (lf 9150566961834990714964) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 7969876220142187741192) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 105562176487482) (lf 87421711769747) (lf 87421711769747)) (node (lf 483359) (lf 8855464070661142249516) (lf 483359) (lf 483359)) (node (lf 14832853149) (lf 1130496974085505032) (lf 14832853149) (lf 14832853149)) (node (lf 210014640652382) (lf 6125012668180596998164) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 15569829924) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 85765799608348) (lf 2886000675) (lf 2886000675)) (node (lf 6107553867) (lf 963880277192015930) (lf 6107553867) (lf 6107553867)) (node (lf 13208400238163494748198) (lf 16844898340) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433739) (lf 3457383) (lf 127556502732868) (lf 1433739)) (node (lf 97318390292621) (lf 8265123215508996046876) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8855419045659984740416) (lf 14698569875) (lf 14698569875)) (node (lf 62129856929895) (lf 5903624711100845686792) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 100064618266664) (lf 1237015) (lf 1237015)) (node (lf 3691405351) (lf 1117024657037197352) (lf 3691405351) (lf 3691405351)) (node (lf 14564384969) (lf 8486511197877514797142) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 666609713080860684) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 126453166161978) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027619828400288) (lf 1116992771199549494) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025162959) (lf 137998104821772) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 882786895523250196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3227975) (lf 972878685722574886) (lf 1105927)) (node (lf 30239321546787) (lf 9150359765465805717532) (lf 30239321546787) (lf 30239321546787)) (node (lf 614413) (lf 1117010363385823290) (lf 614413) (lf 614413)) (node (lf 132506789404873) (lf 1130500274902138922) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 139273) (lf 3424627) (lf 139273) (lf 139273)) (node (lf 385063) (lf 1080958476085461032) (lf 385063) (lf 385063)) (node (lf 990910679573217428) (lf 7896161336625625464904) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192058063) (lf 5903651732698609958920) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805764233) (lf 819749699509993516) (lf 10805764233) (lf 10805764233)) (node (lf 1107986125593821334) (lf 1035922479140782124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398212635) (lf 8855473103149164445786) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 1026926274868150279) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5704851525) (lf 8633977046484216512566) (lf 5704851525) (lf 5704851525)) (node (lf 123710025212121) (lf 1130500273425743892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 720660605190799386) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490069641) (lf 3375445) (lf 909820588183830570) (lf 13490069641)) (node (lf 26940786663461) (lf 1008892084880883740) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 1080990361923141690) (lf 7449862223) (lf 7449862223)) (node (lf 58830516477995) (lf 16845832262) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3422773267) (lf 3441021) (lf 3422773267) (lf 3422773267)) (node (lf 62125695639569) (lf 136347495383080) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511405016791359471638) (lf 8412724213885960978504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419363505) (lf 1044926382142177288) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302433935496) (lf 954863185621057590) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11584825526706189451290) (lf 8633977040986658373676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029609626) (lf 137999045009434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056427) (lf 1044928581433901068) (lf 2056427) (lf 2056427))) (node (node (lf 10805829783) (lf 963886877550231636) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 9150548930943806783542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806307) (lf 1130534358420930582) (lf 6778806307) (lf 6778806307)) (node (lf 3244315) (lf 8781623041275036631066) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1071950177184858148) (lf 1204357)) (node (lf 15100813469) (lf 1035951068658057312) (lf 15100813469) (lf 15100813469)) (node (lf 12101460469257547055112) (lf 9150666024534118629430) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 129757943210210) (lf 1130511269347491872) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 774704907278172292) (lf 3408225) (lf 122058139484230) (lf 774704907278172292)) (node (lf 1417261) (lf 8412616103305648078876) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 9150539929242110165056) (lf 5704933443) (lf 5704933443)) (node (lf 925805) (lf 138004280361054) (lf 925805) (lf 925805))) (node (node (lf 117108525670547) (lf 819740903416971292) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405347) (lf 1008923970718318632) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865737) (lf 8855446078252865290324) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056419) (lf 909801896486158344) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 109960491499578) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 9150638997438796218412) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329564) (lf 137997836664840) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17248952545) (lf 8781343814799604269076) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3211583) (lf 6494019617145101828134) (lf 4630585349)) (node (lf 6644129827) (lf 1008892084880736284) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 1053952271081603130) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 138004682096676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695879) (lf 3457387) (lf 972888576092618822) (lf 1695879)) (node (lf 129754184655018) (lf 8412724189696705167388) (lf 129754184655018) (lf 129754184655018)) (node (lf 48933972254741) (lf 8634085138372831739968) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211047) (lf 666607516339306504) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777044239291965446) (lf 9328607272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512780695877238806) (lf 7822239236948668891180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 9150611998930776129622) (lf 15101272277) (lf 15101272277)) (node (lf 974935) (lf 828743704692031500) (lf 974935) (lf 974935))) (node (node (lf 85837127663780156267462668) (lf 136348502523962) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5570617411) (lf 8043645207327418089526) (lf 5570617411) (lf 5570617411)) (node (lf 8265145767599913156766) (lf 1130511268005314572) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211529) (lf 101165136379926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3490121) (lf 882796791127900198) (lf 581639)) (node (lf 56628540137507) (lf 7822239228152575868956) (lf 56628540137507) (lf 56628540137507)) (node (lf 6241689613) (lf 1053962166686400570) (lf 6241689613) (lf 6241689613)) (node (lf 136904835899593) (lf 1130514568553513002) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 963870381587218472) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 8486457146985404858440) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796782) (lf 828750301493461000) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563860617) (lf 900814492534374444) (lf 14563860617) (lf 14563860617)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 9150666044325327929434) (lf 50033349713947) (lf 50033349713947)) (node (lf 206716307144792) (lf 7969687071156861091852) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302559) (lf 1053947875249963072) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 8043735279319965663286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 1130534358286712852) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 221195) (lf 3490133) (lf 127555698294832) (lf 221195)) (node (lf 1333091880732491784) (lf 1080949679992553500) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130856783569098) (lf 1117024657037197370) (lf 130856783569098) (lf 130856783569098)) (node (lf 13355929156955920744490) (lf 138004682702958) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 1008911876090232872) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068439) (lf 8486529204579442917448) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445818464107210014896) (lf 828759097586614280) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878685320429704) (lf 981884783653765174) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362575917) (lf 8634031084182186917932) (lf 4362575917) (lf 4362575917)) (node (lf 6510321755) (lf 138000118751274) (lf 6510321755) (lf 6510321755)) (node (lf 761917) (lf 101164465569804) (lf 761917) (lf 761917))) (node (node (lf 14966579351) (lf 1053958870366240852) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 8634058111277509328950) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 747685503771656224) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 909815090625691680) (lf 286725)) (node (lf 10625756950164884652048) (lf 1008923973335646294) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 8634085132875273601078) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 1130514567479771162) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3277145) (lf 127555160555568) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8043645193033766928412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 925769) (lf 8412616123096857378880) (lf 925769) (lf 925769)) (node (lf 9224444023324234498250) (lf 138002265882694) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 954873077803057192) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568621101206) (lf 8043744303011894837332) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958563) (lf 882806691161735176) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 1053942375476805639) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362559519) (lf 8855419034664868462636) (lf 4362559519) (lf 4362559519)) (node (lf 794717) (lf 1130480481410842632) (lf 794717) (lf 794717)) (node (lf 2105581) (lf 127552744636428) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597575) (lf 3309867) (lf 12348604452) (lf 1597575)) (node (lf 15101075617) (lf 1035953267681312868) (lf 15101075617) (lf 15101075617)) (node (lf 127557845983428) (lf 1008911876090232890) (lf 127557845983428) (lf 127557845983428)) (node (lf 61029808365607) (lf 138004279853088) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81605370723245044590002182) (lf 3391845) (lf 1071975470918910040) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8412670146501176623132) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 8634040102376557953088) (lf 14698586323) (lf 14698586323)) (node (lf 16175177963) (lf 5903588682303826657288) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220741) (lf 954848892238331932) (lf 1220741) (lf 1220741)) (node (lf 12282388627) (lf 1080983764853276712) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 9150639019429028773972) (lf 119311441764553) (lf 119311441764553)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 119856096297018) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 963870381587251254) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001951) (lf 138004279656456) (lf 53332690001951) (lf 53332690001951)) (node (lf 3187075) (lf 7969714097152671875092) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 7453277330577507614758) (lf 9463472261)) (node (lf 15235113123) (lf 7084324429206577840156) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 1008922871206674490) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1108013067185963174) (lf 1130511269750145062) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1187857) (lf 3342703) (lf 1071975465952673862) (lf 1187857)) (node (lf 3288719403) (lf 8634103132980131954716) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 9150611986836148224064) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 61030076833871) (lf 6124994647185017716744) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14429905047) (lf 123154362794024) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 8486511200076538052698) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 8855301946572114755638) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 1071947978161831974) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 8633895967397272535068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 778319) (lf 1053965465221333050) (lf 778319) (lf 778319)) (node (lf 1117024664621449416) (lf 138001058758704) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 105557411708968) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 8265105225299742343240) (lf 47834326425623) (lf 47834326425623)) (node (lf 1974385) (lf 101164196855816) (lf 1974385) (lf 1974385))) (node (node (lf 12416360585) (lf 100064618299446) (lf 12416360585) (lf 12416360585)) (node (lf 2039993) (lf 8412580083304722071596) (lf 2039993) (lf 2039993)) (node (lf 122610379350219) (lf 8855491123045232099428) (lf 122610379350219) (lf 122610379350219)) (node (lf 141303956185273) (lf 720652910891106316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595991) (lf 981894678989979720) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 8855392018564662329398) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564941984) (lf 1130496975025029142) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211543) (lf 972878684917268506) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 8191327234213792120864) (lf 548875)) (node (lf 106113677910173) (lf 1035945568885194763) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973286983) (lf 8855464076158700388406) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 138004279803930) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 8781623053369664536624) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 8633941003393546321948) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096329) (lf 7896161332227578953792) (lf 7584096329) (lf 7584096329)) (node (lf 9224444022773874507946) (lf 138004682096710) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46731190509587) (lf 100064618266635) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880044) (lf 1080973869248479272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106603593) (lf 8855401042256591503444) (lf 48934106603593) (lf 48934106603593)) (node (lf 811059) (lf 999900281473581064) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 1080963975456096310) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959873583) (lf 8855446056262632734764) (lf 3959873583) (lf 3959873583)) (node (lf 761885) (lf 1130491476527284232) (lf 761885) (lf 761885)) (node (lf 974959) (lf 8781623033578455236620) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3244337) (lf 111055641034788) (lf 1335443)) (node (lf 2617548835) (lf 1117021359777448042) (lf 2617548835) (lf 2617548835)) (node (lf 127557845983368) (lf 1080969471201902650) (lf 127557845983368) (lf 127557845983368)) (node (lf 65427854647335) (lf 138000520839204) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433745) (lf 3359079) (lf 909834881834991684) (lf 1433745)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 8412697187890150195264) (lf 14430134467) (lf 14430134467)) (node (lf 16175177901) (lf 7969624018563054534664) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670533) (lf 1053928084040663068) (lf 117108525670533) (lf 117108525670533)) (node (lf 1458324) (lf 1053967664244621352) (lf 1458324) (lf 1458324)) (node (lf 136904298930391) (lf 8486484176279750525014) (lf 136904298930391) (lf 136904298930391)) (node (lf 958549) (lf 5534689831825006821388) (lf 958549) (lf 958549))) (node (node (lf 33537051025421) (lf 125351036928007) (lf 33537051025421) (lf 33537051025421)) (node (lf 140750441873584) (lf 1035927976698921014) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025195735) (lf 1130485979237498892) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260675) (lf 7969759133148945661972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 882806693175001126) (lf 13221601413)) (node (lf 10773096719422698307588) (lf 8486276978811053899804) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478159274122) (lf 981902372551442490) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835916005) (lf 1130525563401519142) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 139277) (lf 3482023) (lf 8781623067663315697738) (lf 139277)) (node (lf 3154468903) (lf 864785690750451752) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 8855491103254022799424) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090855) (lf 675614715594063880) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659209) (lf 131950455947304) (lf 10134659209) (lf 10134659209)) (node (lf 1107986675685277846) (lf 981879282807029804) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 828744804203675660) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 1008911878707740736) (lf 121506840682637) (lf 121506840682637)) (node (lf 5704818755) (lf 8043681236124437119030) (lf 5704818755) (lf 5704818755)) (node (lf 6510321697) (lf 137998641692692) (lf 6510321697) (lf 6510321697)) (node (lf 3293453) (lf 1071939182068809750) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152083120300038) (lf 3244369) (lf 1044931881982099498) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 954848888547131420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 1080989262411497530) (lf 7449731147) (lf 7449731147)) (node (lf 59930564976683) (lf 1130525564072607792) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 125351036928040) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426780905495) (lf 9150548940839411433544) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 7231871349203642138632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563942537) (lf 864791193341919286) (lf 14563942537) (lf 14563942537)) (node (lf 3959840811) (lf 9150449846254446313516) (lf 3959840811) (lf 3959840811)) (node (lf 120410684874907) (lf 9150666050922397696102) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315055288) (lf 747674508655378444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596055) (lf 1035937874518523976) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 8412679167994082541622) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913040483) (lf 1130522263792844822) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 1071941381092065306) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 91264163037220) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1053962168901124186) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899512329) (lf 9150620988537844842550) (lf 4899512329) (lf 4899512329)) (node (lf 128108474425541) (lf 1130496975696117792) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 702640716170477700) (lf 3244383) (lf 127556503666756) (lf 702640716170477700)) (node (lf 1053937981860438154) (lf 7896107269240841109532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 8486457142587358347328) (lf 1728595) (lf 1728595)) (node (lf 893035) (lf 1130534361910591562) (lf 893035) (lf 893035))) (node (node (lf 1220755) (lf 117656804573195) (lf 1220755) (lf 1220755)) (node (lf 1080969475564863632) (lf 1080980466318344232) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882121) (lf 8412724220483030745172) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023651) (lf 8191237149027105013768) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 105557411708939) (lf 120407194837147) (lf 120407194837147)) (node (lf 450607) (lf 9150611975841031946284) (lf 450607) (lf 450607)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (node (lf 17249018097) (lf 828747003763834900) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3391803) (lf 130849266253860) (lf 872488965)) (node (lf 3422871587) (lf 864776894657396764) (lf 3422871587) (lf 3422871587)) (node (lf 6107521091) (lf 981894675969933370) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777123) (lf 138002265882660) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 3359083) (lf 1071964470836248644) (lf 1695883)) (node (lf 130304007577771) (lf 8486484144393913319452) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 9150566950839874437184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211051) (lf 6124985639985762959368) (lf 7584211051) (lf 7584211051))) (node (node (lf 47832447049751) (lf 100064886702120) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 819749694074175532) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 8634085150467459645526) (lf 16711885015) (lf 16711885015)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 128649974464519) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 1130494775330652172) (lf 123710025162911) (lf 123710025162911)) (node (lf 3482023) (lf 972858889278636052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 3260743) (lf 999900283486847014) (lf 73735)) (node (lf 30239724216359) (lf 819740897981153308) (lf 30239724216359) (lf 30239724216359)) (node (lf 5033730061) (lf 1008926169741606970) (lf 5033730061) (lf 5033730061)) (node (lf 136904835915977) (lf 138001058709546) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 3473779) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1116987273641295912) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 8043735289215570313288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 131407411994831) (lf 693629114103578632) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12416458903) (lf 94561892663303) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 1053936877918699564) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905995) (lf 9150621008329054142554) (lf 52232909905995) (lf 52232909905995)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084556) (lf 1026926274868150283) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778593349) (lf 8855337975369133785142) (lf 6778593349) (lf 6778593349)) (node (lf 141302345490649) (lf 137998641971220) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260687) (lf 6125039693076896153626) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 7969903260431649685546) (lf 900799099506311300)) (node (lf 22542605918217) (lf 1026906483658801180) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 13355938164705535475786) (lf 138002266783818) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5570256915) (lf 3473789) (lf 5570256915) (lf 5570256915)) (node (lf 91880723694654925561987088) (lf 954868679756480552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 8486511190180933402696) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856689) (lf 7231889363602151653384) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972865490509791368) (lf 954863185889493046) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362575931) (lf 9150485875051465343020) (lf 4362575931) (lf 4362575931)) (node (lf 9224362949183415074970) (lf 137999447662624) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 828759097855049740) (lf 2056411) (lf 2056411))) (node (node (lf 14966595743) (lf 1008922873824018516) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276696404100) (lf 8265123229802647207990) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7181492323) (lf 1130491477735243802) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 101165807468576) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 101166881308708) (lf 1335429)) (node (lf 123705863938193) (lf 1053965467167572064) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906181) (lf 900825483422728250) (lf 128107668906181) (lf 128107668906181)) (node (lf 127558718603460) (lf 137999447277600) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 253969) (lf 3440993) (lf 15570763846) (lf 253969)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 8043744292016778559552) (lf 5704933395) (lf 5704933395)) (node (lf 7584194605) (lf 1130534363252768862) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408787) (lf 85771235573788) (lf 14295408787) (lf 14295408787)) (node (lf 1499315) (lf 1080981565829988392) (lf 1499315) (lf 1499315)) (node (lf 66526963769417) (lf 9150593983432754987092) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 972852292208869384) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615114) (lf 116557292929082) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362575921) (lf 9150666019036560490540) (lf 4362575921) (lf 4362575921)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 720657306655916052) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 828755801064947750) (lf 1409392645)) (node (lf 11476983971) (lf 1080949679992406044) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1080973869248479290) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805324288167) (lf 1130496976098770982) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433759) (lf 3506539) (lf 999910174259494982) (lf 1433759)) (node (lf 1062946280693907596) (lf 8486511165991677591580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 8855446067257749012544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856897071) (lf 7969660047360073564168) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517546408279781031942) (lf 109960223064104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8043600165833586163756) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 9150621006130030886998) (lf 136903762026697) (lf 136903762026697)) (node (lf 974903) (lf 7231790286609372577804) (lf 974903) (lf 974903))) (node (node (lf 85837127663781805736230924) (lf 136348770959418) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6644359235) (lf 8265006136212335362102) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708973726) (lf 137998105100300) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3162443) (lf 909818389160575014) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 7896026204447548293148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285399777292) (lf 1080983764853276730) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 136905372803273) (lf 1130522265135022122) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 981884780365135912) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 8634031099575349706824) (lf 52232775721031) (lf 52232775721031)) (node (lf 8855513644349823500462) (lf 7231844327605877866504) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139159) (lf 1008900883591462956) (lf 14564139159) (lf 14564139159)) (node (lf 136902151184567) (lf 7822284272944942678060) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955625001034) (lf 8634103170363527299168) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956300009) (lf 8781343810401557757964) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214846491) (lf 1080969472745799744) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 8265096208204882935862) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 1130488178931875862) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195157) (lf 8781370839695903424538) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3359063) (lf 1071957878195994672) (lf 352267)) (node (lf 1400875) (lf 1116978477548388380) (lf 1400875) (lf 1400875)) (node (lf 6510207049) (lf 7822320312737077985344) (lf 6510207049) (lf 6510207049)) (node (lf 131407546245347) (lf 138001863196740) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 1026926274868150312) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568621101266) (lf 8855464086054305038408) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1085498367919587504) (lf 7231916385199915925512) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 972878685320413320) (lf 1008906381149601846) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362575901) (lf 9150539918246993887276) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 138000521404464) (lf 6241869909) (lf 6241869909)) (node (lf 1711431637323710524) (lf 972878683977744396) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 999887088878043286) (lf 1080980467862077524) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98530627489893313900199942) (lf 8855419040162426601526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772459235) (lf 1130500273828397082) (lf 15772459235) (lf 15772459235)) (node (lf 3522845) (lf 792721500045443104) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p40927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x365c23084dd019a480292bd2510e4205b41955253a46648e43c09234a4a3490c3bb9251010a457407d81a1229607040fd9252a4ab23143eb5253a46648e43c083b10e2a1c7c092836902d6140c1c887770eea2ff45f28c1b17e616a42888e98a4a348cc91c83631c01493e3c0816102ce0ec2926c151029a0ec2921c775137248cc91c83630eee1e04700924307611ee63dc887ca24b44942e9524b8e661d62924c5cb09c2167c28185e51a6d491e1b18328a48b2404446c8f31119490e0f9821b033d238647188e0a4831f64053487791e621da91fc5310bc948d61b183b0a4670e743ba9235246548e63ba9238a47b1bac63c523b8eea2d5c1c48b6aa47348d4616523780b61dd48af825f239637f291ac3910eea0e245e25233871a2ec2918c6e70db948be042877505320a5c01780bf229548b60f99190a2bb07e48ae522b810a1ddc07d81c70341468606f91a08fbf1f7c47687bca45337f43398e068b7f16fc6c652278f021e0c3ba847b0e0a1b82912c3bb002d488e2388e48a44309ec715521f815a02cc8a7521da43a487c6d681a71b61487e0d881a91b9548766e68df7035636ca90dc7750dba1b94373846105f5486671081e11bd91ec63d886cb80b61f5c40b80a70d96099a90bc0a7230e208240fc8eb103d485623091f923b9484e11a862d04cd484646d8814a41f04e46f3520d81a603346c3520b84ea09e46c85209900a481e46d87bea3e3016c13c91f0a40b19cc72547ad8f5a46e2901c4731c91480602c80a7235a04fa8ffc16d1b2547f63bb84dd09d6171472751fb81b6029a8fcc77723ef1dd48fac089089547ce06b80d31b1d47c601c8068a3df392c3168e86a3db23b43e45159a2b20be28f5cdfb0c5a3812875c7130efe43ac468516b8c261c4c8b588a4a3c347848f251e991da20828d5d1ab1029479e0278098a3cb020c0238094a3c71dd435b8c72a3c31e140aa814f03a9477e3c28047009207623d3c0370f6601b413087bb002a1e9c4288400a3bb11bc2398e86a34b216c3dac0a70f6a1f6a3d9c81110321e9c3d987bb10b246928edc7d5014d476606d82cd0eee468c6fe8e5b1b2a11cc3758d5518ea06248ebc0a70fa21f543d387ad0f7621548d2d1a500d947561dc91d3814e10043ea91d191b621528e7c819113621628e6c05b00ba39228e5c22d0535472611a8260a38f39a431691c5877610128e1ce6923830eec2758404a37f00bc14d51bda32238628ddc4731cd14576042915ca3731fa409c51b781e246a28dac069000a04e28d3c0db08d2469a17dc2fb014d46ce8d680a6a35346a405351b191b61fa2665c775199e1b1466551af8eea2c0435b8b02a35b1fa48d5c8db0fa946a63d887d6a34f029c37582fb8fb20bec419c7b3106546960048400a34701f403f8dfca343020c0e5914ea33f23ac3f2519d80b200ec068919b80d246660539155a2aa1eea3fbc8c50fed38ce7198d91081a38d28cbc39d0409465640b87b18f621fac09c5173a2e620428c9c1e7027146460e1917ea31f23ac408518d91da1fca8c5c8eb10a146263f9918791da1f4a8c2c801040d460e10280a723034554400517f8eee45f6042819ea2a345440d480831b8d45ee056830ca2f31fac4628816a2ef04e403491758fca45ce47587baa2e3044c8b7c80322db23b43ef516b91fe2342885c089221545a63d98818a2cf05b46d4516591e622e28b1c819014e1ecc3ec515d8eee45728b0c08522b9457e11a825ea2bb04040d1515b85ee45660539157905a455647587d0a2a7036c17b882d0f4e1f4405384651d1d45460d281a7035237746e3914f809a02528a6c4711d1d233637687b78f6e23328a5c777229302140d151478482090c39451458cae1daa3dcc7b911cd450e3a083fb09e1450618f832aa27f1d2c1ad876ea27b1d2c3cd835f0edd44ee0a38504a273174c3978499113e21e4260483591fe20d289bc4a50a5644d62cd812509a944ce1b1812b065544c63a48537225f1e6c896c3650edd235646a871290f3238c43c48399126228c41c488b91fe222a895c0e7061944a632f876aa24f21d443fc8ff10fd0c0e185830301891bbe377878ca24b2384471889ea247186c3c584d2a2431cbc2878499097d447e00e803107dd44763cc8772a2372044475882ca23302b405885c0a22f103c7914001801200140008465081e138c1ff813b222b215c889c8c50fd544460fb85c0a21f02dc05e8034a21b1dfc45488e311e9442e23b844ea2131d242dd51078df61c1416f910588f60312881c1f70b7944063cd8772a1ff1d1c3b8489591d6225287ec0ab017208aa87dc5450ee543e602f842300ed43de07383a7062943d642890f391d621b2878c2df0dc5141e28387190a0116fe6cf855b1b4516ee2df80c10b7543be2c0843b0d2e43b62af877f111643ae47f88eea1d30b8c14b50e7847e0a4a872c72b0eb2184c871c8df114f23cc453482b8efe20ac46788f6a1c3160421d856491fb23fc47e4d398f320d8468ec5490edd343e6878d1d0a2234e2687c5150a36343a3adc72b0e721d6a86fd0df06ee0dfc53e50df95220dec61750dd86fe0e045b650db95220df452950d9895212ac01a46bb8d721aec05350d78afa1684250855ea1ab435428a851719094356640851f1941434e8698bcd0a3e2fb2869c5150a2e2f423abc72b0ead) (ReplayFast.packedGroup 6 0x376c18681a524560a740478dc4a5c307ec2328e8aa59b4b340fd83330872393c9418e61030249ac06080bf017202cc3bb877504d63a74019896d089e3a7c96fc6731d254b3621c81f303ba030405f80b300ae1ddc3ba92cd245a385491192dd25b638fc917829b053a00bc01981a1089e38ac0d28e4b01024b7c47687c9011e36dc94b8e4107460b2c13d915aa5bf1f4c40180a70716081296dc43924464654916818124d6077406080bf00ae1dd403f82d1014e1f5446d885525b6392c3398e530dca18948e08e48a5bb00dc01c8db72456374296dc4392446465406080b300ae1ddc3ba844f1c920edc1e084eb07fe103472352cd818202cc3bb8775259a4b5e2368471259f112c74352cda59a215446d87d5250607cc0ee805725ae385c06892cf1cc602044b680a725b30b6473252d7a59a215446d87d503ba015c03f82d125ab035405352d387460bf2719c0c10166015c03287770eea38dc2278e35076e0f042758e3307fd4b469418e2ca59b4b34967d283066607cc0ee80c1017e02e405980570eee1dd4135802f0066068422781a51c423974068807f05a2029c3e888eb10020e3410252cda5060ccc8ca818124d602fc05c8057259a19cc13886252382396a966c333232a02fc05c805704e218948e08e8f257325b474652b5881a100292dc62504d9494e2e68494a32b45740fd8df1087237946f9925312db030405f87750c7a1b9221cc1f303f645740ee80bf00ae10e48ca8de11be2034416a92b112da4ad405387d511b6205495b91cb817e02cc3ba915f04be472c6f3496da2ba465416a81f31bc2034421c87210e2a094c1aa80570f020ecc6f48279074625b492d519583e601948ca92b9259703448f98e18a573465495c827904ee38ba95cc43903ba0b548bb527f817e02cc3ba915f04be472c70b517780ae46d444d881904be00440039176a32b10e40fd81dd017e02cc02b877524fe0b548ca92b9236a226c40c915f04be472c73051b580ae1f0c3f691b4a32b49fc16a843903e6077405f805701a203246d9922b252e373470b80ed232a457a95cd27f05aa10e40ee80c1017e015c3ba92b9118a1f5c40b825f04ca003431280a70dca4b2623a914ca57310e496492ab257146ae8d58264a57307cc06080bf0eea4ae2964d27f08724574390871504a60d543bb8adea58f389c3798e28a58b1ddc961c38917514b062258e92a557201c3f581dd0166015c3bb8139027a03ac2d081a1034a081a93fc0bf015a49fc18a827703f638e471d87930de638f293fc1f304ee49fc0fd80c1017e1dd41ce92ab1c5a38e491783070dc21e4c71e52bf8f263992955c439030249ac0f981fb03ba030405f80570eea4aac46287eb100e4abc71292b99c4e1e4c9498e28a55f077405980570eee04e410280eb255d10e619c8438a303029c8c0820a887307cc8ae80570f02378406882d508720ecc95682790746496c1c88996a4b745740f98de1074607ec6f892b103ba02fc05387d111d620b417e86e724b510e68ae92b91b5e00dc0fd8df125620b540f98de101a2077402b80bf256a029c3e988ed0f521f4447588010f761f1c0c0926b015a02cc3bb806904aa10e40d081a5040a023c95ec39d25770a741864439a2ba030405987770eea00c4075844f002e10e46f652b9a2ba07ec6f892b105aa07cc6f080d103ba015c05f92b5014e1f4447587bb2456372401c8069256f09dc6f152b580fe01ec6f392b3a52e36ba958c4711bd54abe0d281a0a55b0ce46f4519783ba02b405f87830582384c8cb830ca5570b3c11a807f0eea1f5c40b80a704ce189436386e5229a3a7a954d2331859461e00b80a7230e1ea2953c89b104d4a9637986dca5470b7c372529da53a3842950c44f1c6d4a7e42a83fea53b0dcc732529b8de643da42dc84510b54a66162929705a238fa94bc0830eea0ad414b52958eea11849018e5305be4a4e37986e0a52323b4947c7d3014d46261b980a723120632879c0a7092a43cc3e8528d85be1bea945c03900ae03440d3806b25131f7c089522d81a2032470a922d1b6d4a1e07780ed1bf645746f2528586e63952941c08724b94a061b9818ca4fb015c064927ca4ff03447094dcf8072373a93ec08f00d649ee90387caa4f303c409c527786e60a1a93ac57d094216842b0527381ce07cc8a58023005e457404287210e2a0d5416e826d018a1b5418a527180fe0a1a92ad255014d492e395924a8dab1b5438e87150c81067e04287850eee0b7418680ad01c2067c8a580fb03b549be1be82ed074949b63c1877505860b0416d829aa4bb1dd492e526b930e49841ac915d0e421c541a7483791e620da934c05701a20784102813924cf46c440252658f0a1ddc3c085eb0b7549263c287150f021dd438f9248a4c7226c3e75261930e0d64700525f844e17aa3dac7b510e5497611f82e10535496e8ae8775018207ec37092579be2494e3c98df4a4a30b7413552438eb2372e3bf88df11e623c24c3c9870722490a4c4c50902b213fa4c3d251248648cc91c87770eea261c4c48bfd13160e4c1ca925324ae086c1098227033e301c6e585a3007238342e084611c0a035492cc41122ab029c8aa806aa4af495c9218775072a0e4c4c5877717fa262491992391b1a45740f9914b2322362c0cf80eb1b0e088460385a31b32368c1d385c10b76)) (q (ReplayFast.packedGroup 6 0x98c09a82810e421c5419c8355258a4b2c40b92d725b5498e03e82d5017e02cc02b877506e6061c730829b052e4a5c116829d1b8a097c0648037011e498c40c52db87122b6296bc2771c71205e19c82d503ba015c0fb92790fd6231440b927f04ee384a363c2350d8d4b3614e8286a59738340fb8df6a58b0ce409a82810b3e07fc9628389255f168c10a8baaa407098c09a8281018202fc05987770e421c543ba871f1bf638540fb83551c9e480c916855b1c96113c7248509006613ac14d8e3f06e64aae1c68ba6a45b0e34962520384c638540fb8e4f244602fc09a87210e2a0d541408dfb00fa077406080b300ae1ddc3ba92031ca61b84373922d1c7e0a6c14b8033053a113c725855b25320c1c72080d305960bea94cc777252b2ef41c88c24a45b098c70a81f71c9e04d41408dfb0eee1c5438f8373245a30942d48509184548b605f82631c2a0b4406087752406394c37086e703ee393c911922d1c824a1e1d38e44a45b0a046fd807d03ba015c06982fb053e38aa901c2631c2a07dc3c98e4e8f7f0a7490f443980ae09dc01d806884c707743df9203104a10e406880bf0166015c3ba82d522ee09dc1318297245a49e43f488db107e0e6c1b98e2ca45b0a043ba80bf01660a5c8d181dd015a015c6ff8e0f1bfa0c4411a86f31c2211a405391eb0faa48441334263a40607743df8825026a1c8438a835508720a0406080bf0e3a1dd4916926b1bfe098c18386e11c2247ac32586b7182948b60ee80d105aa45dc13b8201018202fc02b87770f021dd403e80f124f249a43f587e9118a236c13187d7107e0ecc18380a707361b840c38e3d17fa1ae45ff52038f7e080409a828103fe10e406881dd017e015c6fd80f124f2480c93487e91b6e06940d388db1ba220fc90f922d1c7e0b44418c37307351efe1008135050207fc21c80d103ba02fc02b83391bf601f40788e45240636dc41881a5034e374490f829d245a38fc16883731c5605ac01d82311c9a0a1c411882111b623b43df87e9100601ac09d8513041548b614e8057252e390471582cb04f600ec17b8069105f481c4174831a40636dc1408dfb087203440ee80bf0166015c3ba82052372201c1c78373118a38fc4188297252e0a747208e2b04f60bda901c2811bf601f421c80d103ba02fc05980570eea06a410291b9100e0dcc4628e3f0f9a0a5c14e8037011d46e6078807d232e06328dad19900dd465e3bb87f50fe6236c47687e9100604ec103919589ba171c2dd4439871a0e74068828103ba02b405f805704c637ec03e92790fca1fac47588c50f8e1eec3eb8439014e38ac01d806904f639041869299053a46546db46cb806e465221cc0c1017e1c7438a87752406394c37283a31c824a543234263850210e46fc80d10502077406080bf00ae1dd413b822f22ee46d416b889b1c222064131443983ba209421c80d100ae49e43f288eb0f761b2c6dd8e2f006e09dc034482581a209e416491768d97015c0ee92790fd6231440b87e511d61eec3e3843901a2030405f8775104a1b2c8bb806905ae001c01d8e3d04c7098c71dc6250dc91b2e06880ad017e015c13b830d062a0a748cb86cb05ae38f43798e3aa32f01f405f80b30eea08b4003829b1b7246560d4808e8d9701f40ee8817018202fc3ba82670c4a1b943658e3c904b015c0ee92790fd62314412807d015a02fc11a82cf061a1b1e14e9276887303440ee80ad017e015c21c807d24f21f943f588eb118a1eec3eb8817104a465413c82771c5e4a5c1868315053a38b471d8235059e1bcc14480a704ce1b1c71e519581a2077406080bf00ae1dd48bb806905920b3c16b8007007638bc13192970c4a1b94732443981a20a040ee80bf087245dc16482cf1bfe4a5c6fe4439850209dc6fc428183ba030405f80b30eee1c8438a877522ba07ec0f98439232a4b341408355245a393c70a92dd25b638fc917829b053a00bc01981a1089e06947258081232e0e8c9628e4125564a5c4628db70f9a023a8cbd2dd245a08149348807250e23146e887cd2456023c6db4281a32a07cc0fd915d018202cc3bb877525064b848cb92d70501465e3c287150f021c7c03f8e171cb613ac28485e70b9a2822140d2e125064b348ca81f303f645740ee80570502385c06892af014e1f548cb88db000a46e2957d2831c2e1e1438a87810e3e179c2848e5b0b9a13ac1c98c50a32f46540f992831c2e034497092cd03ba02b405f80b300ae1ddc3e887d511d6236c3e388010fd204e495780eb073a0e8c0d08e55034a0c348cb829d011d0a0606a92cd232a077402b8281000a4b2a140c0d5259a46540ee80b300ae1ddc14081a101d64b2e09c87eb118a1f5c971428183e6019414092cb05020b440d292e1259a46540f981dd00ae029c3e887d5232e23ac46d92e510021fa4151813d25ce3862140c1a525c2077402b828101aa4b8c8cbd2cd232a07cc0ee80570fa21f5447588db10021fa409c813d01da465c973c5a5040d465e6d9922b1b990a060d29283030249ac0f981dd00ae022c06492e505020a9c05387d111d620048cb52e58192077402b808f0f9223b43e992e385a2029a970d283259a46540f981fb03ba02b405f80b300ae1ddc7128e6101a201fc16892e1014e1f443ea88eb11b61f1c40087e9255e04e41ce83a301d600140768e6f0342) (q (ReplayFast.packedGroup 6 0x1e0c3608e111cca0af435d46c1850204d494191a303ba030405f80b90166015c3bb87750d82456c13d922304d64b4491c80330ce64a82911c281026a4a0c8d181dd00ae1b0405387d7118a21043e888eb10021ddc3ba833307361adc9308cb3030e08128d7c2ef05e22b9c17782f101821dd405f86e1050204d494191af253947763c08201026a03043ba80bf0f6a1b841d9928305021ddc8ee83a3196a30bc66782851cca37f43c9818b030e0e4473081fd24d2379a8eec135250603043ba80bf0f6a1b84165878104020ecc14081dd00ae0e8c8d1877505f630bc66786c925391ed63c087830f6a1c028e5c3a305f539468ee8e8f08d63a5a408c7d1014d1ed63c08783026a25b438246bb87460dcc5a44263a506398a09ac28103ba030405f80b300ae1e143c0877504c604d40fa86bb0dc21b9c8e587b51bf63854727922300fa034440883b31c820e8c17d829d052e38fc2f383730b9a309a408c7b51ca21aea3dac0bf0eea1aec09a81f504c602cc02b87b51c4a034440892371cde0e8c973822d046a4aba408c7b50d76098c13c8e6f10223a72957c29b1cc11ed68e580c1017e1dd435d86e50c4a04d40fa828103ba02cc02b8777255e1ed46fb80d122ae4ac414d8033045a113c88d80811c0d4ac68d18dfd046a446a8abc4711c091ed695791cb018202fc3ba86bb0dca189409a81f503ba015c03e87b522ae035488d84711c3d455e05f80b30eea08b411a92e48f6b034403e92af239603043ba80bf0d761b8437381dd00ae48dc95887b5014e0e8c8ab82fca56302fc3ba80b308e239a41d192e7045a08d414d8e5aa55f03043ba80bf0d761b84359813503ea09e495880d108ce1ed614086bb256a01f409a81f50d6603043ba80bf0dc24ac48e581dd00ae1ed495752b59bfe4ace4088e0ea5634b1c70c52af81821dd405f86bb0dc21b9c91b8e690b9a4a4e2088494a46f03043ba80bf0dca1c7438a88110c8d480e1b98c56a3970b5435d82cb1c8239464088e508d771aec56cc2d905aa394a35dc0d5026a07d4131828103ba02fc05980570eea1aec7298e111c523a7c8a6807d014e1f44475880b15b2399414d8297045a0a7471e82770076093a56cc2811c2201f40ee8057229a029c3e988ed10421fcc06080ad01661ddc3ba8373046a0a1c14e91510322156c2258e968d77035413182810f26393c70686bb1cc20dcc56c84731d152b6635d8e61046a0a04706807d03ba030405980570eee1dd405387d30faa23b446d882110aa0a343398e93089e3a2c1db83c10c5a1b2e95a8e828d770a04706807d03ba030405f80b300ae1ddc3ba829b006608b42278e391d2609dc237911b0c5a3a2a19dc33b066a43aa09ac263026a0a040ee80bf00ae377c6f28df100fa1aec9588ad91bce378c13b91cb1bea0b5c365911b01a603249598de8a39704d41408ddf04c637c40608775017e37946f1827725621aec03e81dd00ae1b9431280d505aa446e8b1826095b304d41318df12562379435d82811bbe01f40ee80c1017e015c3ba82cf15b237d437286252236098440c889b0fb24b5288dc2791bd220446f94ad9826a098c3c98df084c704d40fe8de5256e098a41fc71d0e2a1dd43258c729023030405f87752525098e09a81fd1bca07dc6f087210e2a0d541319233245a1aec1408ddf00fa0b5406881dd0182015c408881911361f64053843d23f237b2408c2d50f9f0e3412f4263826a07f46f286bb05aa030405f80570eea098c13086250dca37d4365c62d1bd51aee05f80b30eea08b411a829b1bcd098e02b813503fa0a046ef8de503ee3784068826300fa0b54390871506aa077406080bf0f021dd440c8811113623ac3ec882d0d964ab41d982fd24721b9c35d86e11be91b2e0fe813503ee378406882811bbe01f46f282d503ba015c40c889b0fb2029c40a88db10461f3c06080bf0e3a1c543ba86cb1bce08d41b9828d0d9237d440bc6e50dc21bcc32346cb850207f46ef807d03ee378406880bf01661dd414b9297053a1b2c6d7426380fa0b540ee80c1017e02cc3bb87752396206440a889b11b61f6441f80a707360dcc6f3829b0066113c2318dec826b1c8438a813504c6480c962833906aa4b5c91b8ad9102e0ce409a828103fe446c078833905aa030405f80b300ae1dd4957837324fe099412f8625045a1b9414d92bea4ff07743bb881911361fb409f85a50b524a6410b8bf6a4c711cc70f511b850207fc73d8e6f074e4a649318ba095b3098c90192c5067204d4390871506aa4b5c91b82d500ae034c88d927f102e2b6474f481786724b5c40b923695b301f416a92eb1cc20dcc56c52eb83ba030405f80b30eee1dd414d829700660a74227915b08de3a4a93fc05705aa0ce496b80d3223648dc03e828103ba02fc059927f255e1e4c3ba9153253a4b2e14e8296a237030405f87750dca1b8431286e72236099291bc2d50502030405f80b30eea4b2c91b881111d620b43c98e110dc21b9c9758dff01a60bf2975c0c10eea02fc370828125d31bcc70752d7850209dc6fc82771c2609dc13c833903ee4b5c9578e2f1c620e9c94c81870b4629641088bbea55f1ddc9578ba8a5cf0b2406080bf0eea1b9437086250dce098488dd11b05f94b9614d8e16a5c704c426c52e191e6234c389527f80ae077493f881911361fb493c52c5a406) (ReplayFast.packedGroup 6 0x1ddc3ba922325e20dcc62e86c91d1d4bc6911813508ea4a0414092832346077402b80a70fa623b4410921ea5df03c4972c37303254b7e004806aa5a304d4968847525014b463df813508ea46e471982812506468c0ee8057014e1f4c47688210fe6468c0ee92d103220dcc93452d1a4d2487e1b9921ea59f1e4c96f52cd9c5245441b9829d258b064c00882868fb71f6c05352c18f263a4a95cc58306e619cc2ad855d05160a346c2878f07024b1292bcdf10ab637b291bc7931d1538ce06084751c6607dc05987770eea3a2c2ad92ce9c6738cc91b919783fa11d414081352506468c0ee80571c3e37ac92b80f1232d4a0616892831cb5495e6f58e5b01e24a0291bd2370f7e11d40608e8f08de389a91bc13525061efc950818708ea0a0409a92832346077402b80a70fa623b44109223243f069470f81a70352375c6df921f259a38d2911c135250611d472d51b988ce3a2a719c4750f7e25b674587931d1d1efe23a92b9026911d6232896d050204d494191a303ba015c95080a70fa623b43f9882123721efc0fa81f71b7a11d4719818d24d2004407780f1050e372414e91a11bc60a9c6d74e33826a4a0c140929d06e648da6ded1a31b7a064c07892569b7b4a741b9922288eb069414081352506468c23281dd00ae25b495080a723721efc0fb81f50faa236c42a87d311da20843f9818724d211d46de92c125a20a741438e330462378a968c0ad0166026a960d2d10f26371a6dec08b03564b443c98ddc88eb077409a82812506468c232896d2542015c05391b90f7e07dc96084751b7938ce14081352506468c143828b046238f471c86731c654b0601b92eea4d3488c73251b988ca25b409a8281018202fc05c80b30eee1dd4960844f24d20f0470147bf850204d494191a308ca077402b896d2542029c3ea88db0fd21f4447588010f7e4b9473291b91c2d4b963df8281026a4a0c8d1846503ba015c4b692a1014e1f4c47688210fe60dcc972818ca57b385c0d38dd28f7f1efc14081352506468c23281dd00ae25b495080a70fa623b441087f3257a0dcc0c992e580260044143829d08224b9295ec281026a4a0c8d1846503ba015c4b692a1014e1f4447587bb082238b401d806a8f7f069414081352506468c23281dd00ae25b495080a70fa623b44108187257a4bbc003803b1b9e38b46da87bf050d4bbe14081352506468c23281dd00ae25b49509258a5db104403552cd84624b32975c05702754af60d48e171c2608c415382869b7b030405680b30eee1dd422580971b82156c6e24475826a4a0c4b692a108ca11d414091a303ba02b405f80b900a201346dc92bd1b7946e68dc9222a5cb0a0409a9283234611940ee805712da4a8405387d7118a21043ea88db10aa11d405680bf0172100496cc62525af09c41868333073a0e6a95ec057014e1f5c46288410faa236c42a87d311da208420683b9080218941368271045a0ccc14392bd07354b5600f826ca5a337c46ed8dc501e206ac0c652c5847a08ec35290eaa58304d49418281256f49ac9148e10a56b19cc22052b186e24abe1b690eaa3730a0409a92831bfa077402b81fd1bce49e48dc838304094a8616892d8a4d31f5446d8855076e00cc02b840d24b610028eece03007a103403551d7866609aa4b6c46501821dd405f86e50c4a04d44b682812506468c0ee80b300ae1ddc73182d10822029c3ea88db10aa112c20083bb1d2947063bb877510de21cc46d884510aa1f6c20080a7076e0eec168844f1cb946be8d18dfd05a243ce2e690f2a29b481c4374e71870243aa70ec2d106e6004c00a8193087e0a3223ac4751ce20a0423a8dff026a4a0c72a837303ba015c3c1896d1ce6387470c87931cde07f46f491b9034a069c0d48dd51b760af490f4e1d83ee1b063c98e6e88eb0a0409a92832346077406080bf0166015c3bb877508ea1b944b6862505961b040fa81f71c3a029c3ea88db10aa453474e8df3238213ac74a8405076e113a8a6c281026a4a0c8d182cb03ba015c05387d311da1fcc0608e051d16396c6f5837301e2064c2ad8e27a3f23a1a70ec0c101661ddc3ba8e1d1d1611b49674e1d818202cc3bb877508e211ac96046c188ea04d44b686c11c4d1b2e02b91d688eb387409a928305961b0414091a303ba015c3c08775229a11d405391af0faa37dc70b83b311b60dcc61688550ce61b2a8d7c1f70d8204d494182cb1c3a453414091a303ba015c05387d111d620b43c98e61235e38e28a6c281026a4a0c8d181dd00ae38a473281f71d3e453405387d111d620b471e91af84f60a7c17b4e1d826a4a0c16586c10502468c0ee80c10166015c3bb87751c3a3844714929d03ea07dc6fa8e9f01e2453405387d30faa23b446d87f310aa064c2ad8e97089e3a3c1db83c109d60ffc2068e849c3b015c14081350d824a0c16591a303ba46bc934867308ea029c3ea88db10aa1b2e23a80c10166015c3bb87750f261b1436581f71c42113c70f83b7078210042068e1c8d97030405980570eee1dd4749844f1d160edc1e086ca88eb498c23a91dca35f468c93091af24d3385c91bc1f724471e4c73051af83ba0dcc3c991af104223b43e980a724c6477623981f71d1546be3ba828b05da2bc23dac4eb24011b061d187b5026a03043ba80bf0dc21e0410083b323ba46bc94182cb0502)))) (q (q (ReplayFast.packedGroup 6 0x171426e92969017021c3e888eb10161dd414b829b053a08b4715803b04f6093a6dac057014e1f5446d8855261d0616043807d00ae029c3ba82db05620a5c14d829d045a061474387d311da1ea43e888eb0f8e01f402b8e351b7e00ec977418580fa015c05387d311da1ea43e888eb0f8e36d401d93131c9636dc1dd8184a627015c3168277223536d63e988ed0f521f4447587c700fa015c71b8db5077600dc0c2c185011d4c4616c807d03d2015c05387d511b6215472e8e3f1cb64c3e31691e6a4bb060c9578e511cca021c92e8ad903d201f402b930b014d4c36208805700da00ec71e530b8fa223ac3dd8e65010e497472984391c794abe3ba847b255e4a0c17286e50c7a398a957c81726064c1c957530984f245de19c9176a60f11942318e86a6070b2c16a8e40a55f205c23d81e900fa015c3ba80a70faa236c42a8815255e396c97fd2b905c638ea95cc0570eea392472d8e69010e0b8c14d8279045a0982957c777026a11ec2e284dd00ae4b441dd929788220ffa40bc47b0c571c7438a87750aa70b7c40b426581e20ce490041838306154c132862b0dd3035403e81e906e63a7c16986e91d1611cc94b8e6f255e31e63c087830eea1bac38086c518f14abe365827b1c714a5e3748e9f1d1611cc1698057014e1f4447587bb0faa236c42a929700c61f4c476882105ba4abc979862504da08b4362828ca55f02243bb877525fd4a5e74f8e8b08e6015c727862d25be1002315c1830aa63a7c1328e8b08e601f473080d503d218aa374c4111d1518ae745808908224a02132c0d504c9189e7278e9f0e3a1c543ba8e8b0c960e7e3168c7285630b6c94b42658aa63a4c0c185531d3e11bc03e805703d20b6405387d311da1fcc410826525063984339837325720a34008818c84cb060c2a98e9f08de01f40f4805705b2029c3e988ed1042393c1328e610ce60dcc11a828c84cb154c72781831d3e11bc03e81e900ae0b6405385550aba36149818e6f04f20ac437482651d150cd633890ea84cb11bc03e81e905b2029c3ea88db102a215438e8715077618b4325911b080a09948f1823704721d1495742b1810e0b6405387d511b620543e888eb105a36143ba82fd22b20e7c14e8299045a446c12f8e390c56189c19a82b121d54c0e04387d311da1ea43e888eb0f8e154c03e80570eea0b6c94b82970536371414e822d006e4bbe0478437030b061400b45538306154c97781eb00fa03543c992c905a2015c05387d511b621549818e8ea60b02c418a530380ae104404487770eea16a41ff92ff876e1132977c55301121ddc3ba92ef0186112a977c1830aa61e4c04487770eea399414d803308993a0e0ab834c8aa7060c2ad833b8f263a5a152c1571ced060e3bb877525de060a0c5c47923f1060e2a98e930aaa15746c2818b00fa015c3ba80d508c6060c06182c505be0b941718e6f1c9e398413c823503d2446c05386250fa61f5436d88ed11b61b9c410881522b20a348af82a5054219d419d41838aa63a4c2318e83030639840f4855325ee3a4a8f3c46300ae0eec8f352f78eea1b94312846301aa01f402b82d1014e1f4c3ea88ed11b61fcc41088551c3a3a2c979c05723cf104420041838eea1b84373855301aa062c03e813500ae1e0c043925d052e0a6c727829d004a031471c830904ee39bc16182c922b202440c18a349d07154c74985531d16104405880b708c603540c5807d00ae07a49408e6105a2029c3e988ed104210ec228845505163a0c6e2829d23cd4a0602b925d1c9e0b549408e38a5e3034c0648dba8ab30a848754553a5e60b9416f82c5018602d42a985590ab607ac0c5807d0eee1dd4978844b25ed38ce71980a6a5f709e488d52f780ae1dd46c18e6b1c960354233823504f2029c88d87d10fa61f5431288eb11da236c36d882d1042205437382f9051a097c34c82a10bee0cea978d2f305c607ac97852f38eee1dd497792f305a24bec2ad81eb031601f402b877524ae03c406a8467014e1f443e987d511d623b446d886d0fe6208442a818d25fe119c05b80bd01623a1c208925b25ee0a1a980cdc1057e1aee15186baa5f7062c3bb877525e60b44977855b03d601f402b877501aa119c05387d10faa23ac46d886d10aa4bec97fc6e10dca1b9c3128e8725fb119c06a8057082212542d08402a5f701f42ad80d503d6015c23380a70faa236c42a87d311da20843f987d111d61eec03080b701623a1c208925b050e4bdc0c692f9800a01aa92dc057045a005411a840124b6392a97bc1a5053a026c0468dc0a29f069405880b7034e06a46ec914f1b814bce2ad81eb00fa4bcc97a92f1a5e2396a979c46725a23a1a0c5c18903164bcc912c07d0eea0dcc730808724ba0b8c97a829b1c9e3a4c11682d51c7200ec02b80d508c6029c3e988ed0f52489474552f38ab60dcc9798e5b1d0e4bd6043877505c60a6c019877708f2113a979c37303124bc6238855b00fa1ddc3ba92ef25a3015c72e808724ba035496852ef811211e422552d18822392c16a8e372503029c13b803b1c671f54903806c826b035409a47bf9d3e13ac6fa4475a5823a5a140c4eb189d04d614084751c0a11d414081352506468c0ee80571c661efc0fa81f7250246e405387d311da1fcc8cbcdeb25de396a3dfd2d10f7e465a911c37303211efe3df8e3308ea) (q (ReplayFast.packedGroup 6 0x396c36380989b7b015c004806d04ee38d223acdcf0c562b642088465030601f40c0813500ae1ddc39087150eea07a405387d30faa23b446d87f310aa374426e8e4d01ce11d4044844f004e00c406282db1b7a3a0c0a544758faa236c42a87d311da2184232818300fa11d49798e8523de18b4750d2b5263d3a6e71f82b11b6d3a160c184110eee3a7c74b930b09be0dcc74d84511d4230dc20f8e8488eb0eec23a4e4d8c561f5446d88550fa623b443087d111d621b43dd87770eea378c8fa841108ca060c03e862f25e647bc31684411c9e385435a92529bc71e043c285e703061ddc74f8e29261617349014dd187fe100c1db83bb23b247bc74b4dcf8822119403e805703d2393456c80a70fa21f4c3ea88eb11da236c3dd87f310aa496c26e8de31b9e0534035800900724bcc6ee862d1ba1373e05e8183026a015c3908715262e052c1a6815100d600ec6e74de380fa07a402b80a70fa623b43f980c3016e060c0c087751b7a1efc940829b09d6378c11693131bc9496e3ea88db10aa1f4447587bb08221194912c05724b539360f4846500fa015c98d92d1244a029c16a8e4f09d6137c6f281591c994896968931b08f207a4061841108ca060c02b80650eee1dd43e887d30faa23ac47688db0f7621b43f98855262a4bcc31286dd0dce1bcc24a8df302b201ac2178005186e169491252d188f207a4208846500fa015c968932180ae1f4c3ea88ed11b61fcc42a931507fd4c6e23c81e908ca01f402b931b25a3029c16882d525a24c7e71f82b1263b11546db531b88f2030c05e841108ca060c09a805700ca1ddc39087150eea1f4c3ea88ed11b61fcc42a931507fe4bcc26e86250dba1bcc6f993172632052c217834d06ba30dc1c48c829be73a742758df2a63302f43908715262e052c0af834ca62f07a406180b700fa1dd401780eb01f20a6c0c9818f06e64af298ac1e9030601f400983bb03260dcc96852df814e46b409d52d9814e1f443ea88eb11b61eec42a925b80d600241ff50f585ca11943ba86e10dca1b9c31290f4a3b31ddc3ba914f8112113a87ac40321ea125211ec7d511b621543e888eb10da104402b87770776479c1ff862d09ba39042dd86eb047931d68f18c749017453c03e8057101639ac72582790dd645628a7c2cd05ae3902876c05700ca395471f82790c5a47620c1c0d503053a363398bb09d03018c16e80c4847739941588dc6830b1fcc410823a8307060c3bb8775261e061221ac413081a3a020c2c18508ca3a1c21a81849c570e8c6164c7980de0ef6904820a830b061416881e900fa015c05387d311da1fcc41083bd18f208ec7434c79877a060c2a98e8f1af631e47434d7b8eea0b94372863d1d1931e60c282d100fa07a402b80a70fa623b441083731c9208d421d828c9367015c312911b04f239a2132c1e900fa0992314c33912d1154e23d8e8e877b0614168807d03d2015c05387d511b621543e988ed10421fcc1b981830b3e04d43bb85530476360c31485c509ba10441ff88210fe601f40098015077a063414682870b060e0433690ec8c530614168807d03d2015c05387d311da1fcc41085530476360c31480630d661f5446d885506e6060c2cf80c30822496c1468287053a26cc7358c79054210041de90ee9367104405880c300c601f40f48057014e1f5c46288410faa236c42a87d111d61eec31792d925e518be02b92de847b171c24a423b86e60b440f4807d0aba1554339828d05161a940088231047a08ec3c7818d070235e487546298aa61acc0c282d100fa07a402b80a70faa236c40a88550fa623b441087f306e604d438e87150c9618a472591ef046a446c13391e3136626d41438279071a31d414e8e6b1cee30ac1d383031c424bcc8a78013031918a635987150e3a192c1b982d103d201f43ba855d0aaa19cc1468c7305161a940088235047a08ec314818d1af639c22a9c1830f021e0c3ba85530c5e38ac74b847b26230b9437086e50c7a1c12715c18505a201f40f48057014e1f5446d88550fa623b441087f3030604d43bb8e1d1c564c52317c553030a0b4403e81e900ae029c3ea88db102a1f4c476882106e6060c2cf93111c9639ac11a8279051a0a1c8e486990bee19dc31788b9917223cc949c9010f29154e0c282d100fa07a402b80a70fa223ac4368183026a1ddc3ba855305ba4c5474b847b0dc2170437385c725254c56031818505a201f40f48057014e1f5446d88550fa623b441087f306e6060c09a87770eea387420891e707fe189421d845509ba4b544dc828b0b8a0a74058847b0132371a2a9c1830e3a1c543ba93111d2e11ec2a95311830a0b4403e81e900ae029c3ea88db10aa1f4c47688210fe60dcc0c18e1d026a015c3bb841107fe10ec26e828d0b8a08d423d8e52830b060c3bb8775030a4c3e04492ef88ee112a92ec3a3150106160c192af1ca2497416c81e9030601f402b80a70fa21f5447588db10da21540c292831cba4a5c72d5195892a46541ff52978776015c3bb841123ce0ffc26e85bb0b8e1af424a4185a4ba0b640f481832622061494b81e900fa392416c8057014e1f4447587bb087238d294bc2d900fa07a402b80a70faa236c40a87d111d61eec4058e4b23de39ac13c8261000e01a2405c07d00ae029c3ea88db10aa04d43bb83bb1b6a39044058e2b8186) (ReplayFast.packedGroup 6 0x1fcc1b98d7a9bc709e40374d7b830601f402b8e849ab30e4c9818d59047a104403e80570eea029c6bd92f505c638ec8d54d7b80fa015c05387d511b620543e988ed0fe61f44475882d0f76060c3ba8e3f04f23a0c0368625000a001c36d819304be1b9c1c182fc9ab30e4c72a92f505c64abc6f18e6e847b07a40c18393047a4a0c6bd87810f061c0471792a1082201f402b80a70fa21f4c3ea88eb11da236c3dd87f3104221546ac8e4d86e6060c03e80570eee064c62f8005002201b417782869c5f1ddc3ba92851ce6317435b8c5e9ab31e043c187010eee1dd472a8e650dd635643c986c51cc2479c23b8e5c9af707a46bd4e279cde13ac6f44d7b88f211ec11e80b1018602f405b8411030601f402b87751af60b4405387d10fa646ac47588ed0c4a21b43f986dd25aa1b9c24a92f91d2611541b98dc50322069404b4d7b88f211ec11e9283018610441c9807d00ae1dd47308e55059635ea11ec1e90479202e3bb87751ab21b146aa423d8726389c56c880b04fe01f402b80a70e2a1c7432587810f061c0420881831c5e39348768e4f1ca611dc1b9823d23de31d2726c7150e3a192c3bb8e41250a39cc3168c5a9c5f09fc1c98ad91c5e3934876c07d00ae029c3e988ed0fe61f4447587bb0306060413c8e8300da18b4002929d032538be3c98e7290170e4c3ba80c3016e06042088e2721da0a5c14d829d006601f402b80a70fa223ac3dd8e2f23f211f44058e5304f24c328fcc7770eea1132876c7150e3a192c3c087830e0243b47324e2f9c8238bc739822f2625389e0f48e269ce318949184e2788f602dc2088393030601f43bb8e271c9e39bc13c92811cc20dcc5754e2788f2030c6f1c411072601f402b8775260635ee05387d1235623ac312886d0dba1b9c92d849487270e4c430c46108ca118c713439383d20e4a23ac5cd14290e4e7388475072635ec94181830eee1dd474791f91cb60dcc62e86e98ce63a1a1c9ce7108ea4a0c03e805708220e4c6f192a1014e1f5446d88550fa623b443087f308ea4a0c0c1807d026a015c3bb86e90b8a13748fc83ff2446004c97246e9830601f474f8e610dd24ad47494de388ea0b749418de321eb104409a80570eee17142e084dd0b8e43d26f1c1830eee1dd473092f706e64c54749439388ea4a0c03e805707264a840538e7108ea0b7494180630306060409a87771bc6039c06289a70f264a726f1c59f0f26378a985c3730b9a385a1c9c47505ba39c43ba86e50c4a1b84373928300c6060c03e813500ae1ddc98580e7018a02244d391ab0726029a985c59f0822060c03e80570f0a1ddc3c087750bce4c2c93c8e17014e0dcc8d59315934e112a985c7770b9a494c50a91c0a56b0eec95a52978eee315c2d28c4ea40713ac09d4d2b8e3e1c5428487810f0a179c3bb8e171bce17342758d2a9ce311d49418e712406060c3bb87751d1e1e4c72d837318ba19cc74584771d0d480e0f48475250639c4950807d00ae029c3eb88c510821f5446d88550fa623b441087f3240602c416e806303064a5c1b981930026004497982870c4a0a7496b5297a506398423b92238faa236c42a87d111d621b4941930b252e3972901ce7100fa015c05387d311da1fcc3e888eb0f7610440c192030f264c2a738c4752506060c03e80570eee1dd423d847903d2488c6c08e5b1d163a1c1b982d118ba029c33786750f221f4c47687f3104206440c9858f002203dc07a8e71050d488e03e8057262a029c16884752506488c72b52d18f0a1e0410085cd0bce4b4298ad223082211e423d847505ba1dd43e891ab11d6189443686dd0dce125473d847925f3104492dc5a52641488e23c847b016211d416e928300fa015c92d9223014e49e41d383150de60b44731527985a2385a911d25b08ea104416e928300c6060c03e813500ae1dd43e887d30faa46ac47588ed11b6189443687f30fd21b7413886e706660d0424a85c725f20e9c11581a524f2488c6f352f99c4a37842759320a4b711d4941818300fa015c3c287810402179c92d80a725a217341688e60a5a31ddc1c98c56a4b711d420882dd00c6015c3ba87d10faa23ac46d886d0fd246ac31286dd04e21b9c199834124a649e46f851ab8faa236c42a87d311da1fcc98a92f29d4317341054dd1a356029a6e7c307052d25b633786750f22163c07b80f51ce11b1e476886088eb11d4230846508d218ac747447588ea1b1c3158ad912d936f604382db018925b63bb81350b8a1374315807d03d2015c05387d511b6215436587d311da21843e888eb0f761dd47248e8f04ca37ac27d8e89083625b48fa8e8692db060c03e8dbd08aa4ad46df82b11cb51b2e02b84111ba11b1e0f48475030601f402b847b08ee2b6405387d311da21843638e491c96394c1dd8ea08d8f01f40f48057014e1f4c476882108ee1b2c20886c68d9701f40f48057014e1f4c476882108f611dc36586c78d8e3a1a365c07d03d2015c05387d311da1fcc3e888eb0f76060c901807d03d2015c05387d511b62154985862d0d96479c13b8e3688eb373c23a862b12d9480e1b98e85a5f2064a741c057014e1f4447587bb00da001c88d4e7f861203126e7c47500ae373c4b64e4d8f26394a6e7c1e908c201f423c8e871c920b5405387d311da2084363c2d5016202dc03e845108aa39fc6df82b1009e))) (q (ReplayFast.packedGroup 6 0x29c92887d506661eb262fc0f50f4e154c469843f15b246ea2a9c0c3016e03d4935855308ee1ba462f51bb81aa118406180b7026a015c3bb87751d0a45740d1802f01d60a6c72d8e491bd601fc8d7c339235146b623080f524d6015c6ac807f014e1f5446d87e9235619cc72590ed1bd946ae02b8df521da394a6acc461018602dc02b8d591c7e379c0408339014e46b49074e8581ea38123d3c0c3017a02dc21f80f524d604d43bb87750f4e45740d1802f01f60a6c950823d04da1894742847721ea455620880d508c2030c05b8057116235646ec807f00724552742c43f1d0a1e9a11ec0c30eea02dc3bb8135034600bc14d80eb22ba03d49358e8508ee08f487ac1ed1bea37b43d8c6731bcd08f695080d508c203d493580570f62218403f80a70faa236c3f4823d00ae18b46fa90ed867204e23d8c0d508c2030c05b805711623a5c7258d590f6237b2742c775016e1ddc09a81a30062113423e4e4d9c5246446e347b180fe08d419c87b090c339943168e3e8f4f03d49358e110f4e4a0c43047a781ea384416c841101aa11849358dfb0c5a1e9c430d22908ee21823d3c0f500ae0ac46fc8db104ee1e9a6f9c0f51af33844430c7931c1910fe21f80f51af221846f9877505be1b8407a813500c63a041818e0501ce0c240cf4df3887e18aa430c77505be1b8406a8465082218ac87a88609af302140418089136736c422a8e0690c303d4469928300c61b9c06a813500ae3a0418180e70612067c70691af1bed10fe21f80f508f6234c23080bd016e035416f813500ae1ddc62f8e0500fe0b448ae81a3014e37ac07587d511b61fa409c8e850672392221fc0f508f6234c23c8461016e10fc06a82df026a1ddc38a871f10c235647038e9300fe0b448ae81a31bda142407584eb189e0e44900486193664a0c07a847b11a6118405e80b701aa0b7c09a80570eee21848ae81a3005e03ac136862523ce22c442b82d1118a39846f387eb240521864d9928301ea11ec469846101aa0b7c3ba8dfd05a221824d9c0f508f6234c23c8461016e035416f81350eee26cc7258d591c0e3a4c16a807f1af126ce07a847b11a6118405b82df026a1ddc3ba89b322ba068c017829b1be638ee16882d51c7d37ce1dd80810822035416f80570eea22c405386250faa1b7446d86f310aa37cc1ff49b381ea11ec469846101aa0b7c3ba8dfb05aa2186458862525d21b72225c08522fe068c01180fb1c76031221fc0d5087e03d409a87850eee112c4308e05010a45fc0d18e8101f638ea430c0d5087e18aa225c77505be035421f86e10dce1b94312886105a201fc07a80570eee119431590f511a6029c4d987d10faa23ac46d886d10aa4bf47068e93010a112a21fc0f508f6234c23c8461017a02dc43082d100fe015c05387d511b61fa421f8e4d1d0b03d409a80570eee38148ae81a31bd600bc075813906664942726c0f5026a015c3bb89b31c0e3a4c8ae81a31bda03ac901443f90c201fc16880f508f6234c2308057014e1f4c47687a908f202dc717807f01ea49ac09a80570eee38147248e87034608d421f80eb01f6005c01c8dd69c5f03d423d88d308f2118405b81350eee26cc7038e931c9635e68ae81a31bda03ac3dac3390f69218616f80f5026a1e143bb80d51af24a0c6fe8861010a45fc0d180fb1c5e3a0471dc0e101ce076a717c0f51bfa45746f38777010a04d40d180fb1ba600e4935805708f211ec6ac8e6118be10fc20884eb00d6378e1ff8d81a3161eea6bcc62b05be02dc23c89b31ab1317e07a81350eee1dd47028c5f1cb5356607a81350eee1dd47038e5d18bf46fc0d149b381ea10ec93548d383da07c46f8915d1c1922c602b8081234a479a07ac0d501e9202e1d18c248d9748b494c46c187464a622acd1bb1ce5114e97a9306872713742e2423da40a394a0c1c087014e1f44475882d0eea374488d8333045a48b414c829d05ed03d643080f481ef0dcc19c8ba881eb03dc229928307261e043c180f50e0208f40c187771d1e396c375837318bd114e07b8183047a03d41c987810f061c0438e87151d1e192c40540f7872608f473440f5847a0e4c0c1807d00ae1ddc3ba86c10d964a0c6bd82cb08f611e40f48d811d0e3a2c72d80a706e61f4c62e88ed0cde19d43c887f31042064c00880f701ea114c2ac82868d9707a411e86c10d660e4c0c1807d00ae1ddc3ba82cb014e1f4c47687f310421b2c1b98c5d0326004407b80f5050e0a7c4d98c5b0bee1cec31888b111e6234c6bc87128d970e4c03e8057047a1b0416580a70faa236c40a86cb1cb61dd497f49b393663922365c393030601f402b8775016e030c0f48e4905aa09e405387d10faa23ac46d882d102a1b2c31286dd0dce456417e829d245a0a5c199915f1cb51b2e724805723924ae2360c3931cd108f60f48d590d824a0c950807d00ae029c3e988ed10421fcc3e888eb10da1eec0c183930f021e0c3808e2f047a104409a8e4d0eee399437584950f26171c2e08e608d830e4c6ac823d030601f402b8ad90d8207a405346c18e2a1c7432587810f061c0420881350eee1f443ea88eb11b61eec42a86cb09ba17143608de310171bac4054de380ae378c72946c18d8239ca6acc393047a35ec0f48d589af71e043c1877526213566208807d00ae356416880a70fa21f4c47588ed0f76) (q (ReplayFast.packedGroup 6 0xf048ae84fb1c0637fc7028dfb086a00f413c8de300d908f621f930301ea08f47348e051c92034c8ae88b0847b10fc22593030aa61dd43bb8089026a1eb40d18031047a113a3d6d3030aa603d402b8e111bfe37ec8f5847301a609e437491d90782380c2068e830f66003413046e988ee37ca2a9c0f5026a015c23c92f523b200c41e0914b1c0637fc7028dfb234600f420680d304f201b43dd88eb0fa21194053444b8aa63a1c22586e90aa603d493592831d1e19cc72d46e98aa63a148ae86e903da37aa374c43f0896154c56c8e851af245743748dd51cd11ba62258ad9087e154c742915d0e421c541aa86e908c648bc0408777010a04d40d180eb1af2457402b80a70fa21f5447588db0f761fa43d68add25ba48840344add8102015c14e80f524d609e48ad843b24591eb602b8de921da3902374d1ab1d1d154e225843f01ea49ac2a992830f5a45746bc87bf21ea1eb43bb8085026a068c07d92a11ca2015c3748e5d1bb201fc01c92588dd34a8402b8081014e1f4447588010f7603d49358777010a04d40d180fb22fe069437484550ce63934507c3a304091ec63d88df48f7f39ac72a86731ce5154e225843f15b2154c8ae87bf047a374a3dfc43f08962b642a98777010a04d40d180eb005e1c548ae8d790e3e36d456e844b15b210fc2a9808522ba35e43bb8135034600bc0758db51ca2015c50780a70faa236c3f48dc9089610fc56c855322ba283c3bb8085026a068c0758d791ca22c2462f922f053a1efa507c71f0e2a142438e864b01023a5c6f68e9323de13ac50747bf84f21c5438e864b00ae1efc8ad91590c5a478c1c18dd098bf39ac9568de91c4e02049004b098aa602148ae8d790eee04d40d1802f01d636d47288057161249a462f8e6b00fe08d48f792fa9b6b1dd4061829b2359154e38a871d0c96394407a87810f0638447038dfb0c5a154c380839518e9154e04080f51bfe034c6da444b887e112c6bd843f0896154c742915d1af24c0c7348e491ba622c69848dea8aaf07b48bb45518aae15448754553889610fc6bd844b0aa645746e9843f1af21c8438a930306aa22c41718b091cd6375672593091bd9374e07a81350eee1c5438f81ed03c6234c6f085c50b8217642824d79826a034406991bd25e12c261dd846b01024c0c3bb8085026a068c075915d00ae029c3e887d30faa23ac47688db0f761ea43f48815161235e46e4cde523fa04ea6bcc777010a04d40d180fb01d6457402b8235002e00e46ea8dc904f20ce48af4b098eee021409a81a301f639546e991f11c7d22c63bb8085026a068c011915d0e2a1dd438f86e5018a189406388b115bb17148df85c091634c0c07a87150e3e234c28488511cd6392c6f68e9304f213ac19c8adc90a311ac4584553889603d43ba8e070aa60b9437287cf8c7a383a2a9c3bb08d610fc07a8dff01a604d43bb87210e2a1e046fd82790aa617142e087cf1c1213ec29685d91bbe0d541d98df7067210441d18bb68f9f1ddc09a85c509ba015c20983ff10a223ac3dd806e8aa703d46fd82790aa60b8c6fe823508d6020416580d300ae1dd446980a722361f443ea862511d6236c36d882d102a1b9c3e782fc8aa703d493587770e3a1c543ba86e50dc2191c32a841108762c22225c43f01ea04d402b87770eea02dc05e80c308c211ec06a88d3089645740d1802f01d603ec14d8d590aa639a47438deb1bae020405387d10faa23ac46d87bb0fd247c409c91d71c91154e21f80c30eea02dc3bb81350896068c017829b1ab203ec07a847b11a602f42a9826d0c4a45526acc2d105963952374c0d500ae374c01c92ec8aa7030c3ba80b70eee04d421f844b034600bc14d80fb01d6457407a847b11a6035423080572606356403f80a70fa223ac3dd85531cd6392c8f88dd88aa70eec230843f260603d423d88d301aa015c0618775016e1ddc09a844b034600bc14d915d01d603ec6ac807f014e1f5446d88550e421c541aa871f0a1245fc93587810822455471783ff0c4a48b436584551c4e486c1d982852322088494b8dc4889703d423d88d301aa118406180570eea37fc7038e0d1c0a0b2c04088b108220eec05386250fa21f5436e88eb11b61b9c4368855092a0ffc2e484eb1c12377c0af8e00887f10fc09a87770eea154c374928305ba112c8fa87ac8dd3154c07a81350eee1dd46bc86e90112113c702803103451ba66bc843f15b2154c07a926b026a3a1422582db1d1e1ba48ae8e5d1bce07b48d5c777010a04d40d180eb22ba03d49358057010211bc3398e3f1bce0ce409c87eb118a1f5c05380d10192385c8c88db898bf03d44698777010a04d40d180eb22ba015c7328e9f235601fc96487eb118a1f5c62f80a69af3154c3bb877523ea154c3bb81351af2171426e85c1087e2b6438a871f237645748dfc5310a0946ee72880f500ae38446fd8e070c5a0eec2028df910b208bc13b889b103209826bcc43f0aa603d409a87770eea46ec044844f0062452c6bc51bb887e2b642a980f524d604d47288df308960b6c934807f259e1efe3bb8085026a068c075915d01ea234c6fa87bf1ca60ce49008c5f81a20324726444b8f0a1ddc22547ad81ea4ada3d3c07f2401154e23080bd016e10fc07a813500ae1ddc06a87a70aa6234c62f928325423a148ae81a3005e03ac72d8deb00fe) (ReplayFast.packedGroup 6 0x3944325849106aa234c2cf8daf1b06392c6f68e9723de370419c8bfb18262ebc067836d04ca12848774daf85621c5438e864b04fe08ec6ba931f1af30ce44b64d75856209fc6398c75263d31ce3bb877518e62fea63ac62d08aa36fa639c43b182508ee22a823a91a7062c3ba808705b60a6c01282b10f6a234c072847d0189317e1b8836d0f1e43aa248c7150f6a1c74325818b0eea021c16d829b005e0094158827f0f0a1c8424888d301ca056c062834d0296053c0ae81550b6a076490e8e7d18be3a6c22a8e7698bf39d470d8e790c5a174455f44918f6a062c3ba808705b60a6c2488b0981ea36a44d9c7931b451ed60c582b10f6a26ca40bc4551b611ed603e87b50eea062c04382db05360ac440b930711a612445848e4b1bda3a1c6e08e9305aa0ce407884eb019e4802584c71f102e1c54284872106aa18ac05882b10eea021c16d829b004a007c14b827f0e3a25b456e855b0d960c1c36e80770c8e2c2421183391c8e116c74d4b098eee2fac27584e10b4a3a242a38bf695bb11546e2496d88aa36ba469c0f5116322c46cf4491805e009439087150e3e056c1a68491029522c607a84551b0d062e0c587b503d24ada3dac1e9102e234a3d6c89b0fda04fa11ec55b24ae0ce4727418b8e2a08f438e864b0f6a4adc390818b06aa0dcc3d68e4b1bda3a5c8f78339175d1eb63da823d256e1c8438a818b06aa38ec8d187ac907f295c1c68a6a8f5b0dcc3bb87ad107e21864308ba8907f1c5438e864b0eea0e7c7298673246639141d38c2c873f1dd419c8deb1bea1ec41cf47ad86e61ddc3ba87ad18ba2ea4339883f1ca51eb61b98e51239a218441f8e530f5a385241fc3391bd637d43d8862d107d21863ba843b176110d61b987210e2a0d5438f85090c4e22c42ad84351d3d1ed611e92b70e421c540c583551cba38fc6f383390f2339946be87770e3a1c543ba8e5b0c9621845d78bfb182615461b8836d0aba15543c7836b8ce219ac875423d8e421c540c58355047a381c6fe8dfb1bbe0ce493086750cde35d43bb87150e3e205c70285091c1a13ac5d38beb054b1e441b5836f0aa108f60c5823d0e421c541aa8e3b2346205c07b871f0e2a205c284862b06e60a9445892570f6a392c7438e93067213ac5d348b18d96089c45847b58e3e1c5428492570ab6393c7458339174e138c0b78e98854b1c7c38a850908c247343c287810bce22c492b82a501e2392c7438e930dd21ed2458c77717524a5c72783391be10a96230855b24ae393c71280f1067203648d440f78e421c541aa80f50eee364c6c585bf01ed08f6390871506aa397471f8de70672379c3bb87150e3e205c72d85091cc213ac2ad8bea831708f40c592b711620a9223ac7850f0211d2152c2a502aa1c5438e864b00c21ddc1b9896d1c963a1c74b862d0f2631d44da8e9306061714615838d028e2eba4b6c7850eee1e0431385c10b8a13ec2f5462786e625b433987930c4d25b63c287811d3e156c23ac5e708e922c60c5823d054a055411e818b054a22c40ad8e769163062c8d1823d054a38ec8e6846101621ddc3ba8373116231743398e2901b2029c3e988ed0fe62084966819091630dcc38a871d0c9647342308775116219cc0c28c7311da1f4c05380d91c2a18b470f48b188c202c47298e29046a036405387d311da1fcc4108287053a45440c680ef029e37723d6c0d90aa74a440c244758eee0dcc3c98c570b9a38a221ac6730c4d0a9607a871d0e2a1dd46c98d9f1b520dcc339864b073e36720c5c62b031603d415281551b190a9623d818b01ea0a9421a81551b4510d68e68461031608f471d91a3086a23b43e98853014e05542ad91cd08f6118407a87850eee1e046ce8373077611d462b81590bc111d62d28474886b11ec0aa88210fe6156c07a8d931ae608d41b9828d086a064c4b68190831738ec2a98df701b2062c31545538c5608f471d847b03161ba42a980d91c491ba606c8e208aa70dcc21f87810f0a179c38a871f0ab64a5c248c15d09fd11d624883fe887f03d406c8d8e847b03d46ca8155047a468c70b8e5d1cca11bc71f805b1c7610fc06c80a6887f39942378e3f00b603d46ca87d511b6215472d83bb10c21004207815d1cbd08f607a8d9502aa0b7c07a8d9501ca37f472e80611c761e143bb87811c2e03640c58817018a179c730855b08e9062e8e6847b08c2468c053818b047a10fa227ce770897156c73d443f81620b7c21f92e9062910fe23091cd014e1f4c47688210fe611ec05882df061a0a741b98435850e004411a81931c96156c727423d8f021e1423d85e701ea0ec411e80f5086a056c6d1443581ea1c5438f837302be056c27f85bf252d08f60ad8d8c83171f5c46288990fa623b43f984611cba37f472d8e611c2e156c2e685ad09ba137c98c8e5e826b11ec6bd40f5887e03d43bb87750896022411e92831ab2062c09a92ef11a504d63ba8777011203d409a84351d1e38140d18031089e11dc91b44358eea1ddc0448135086a154c0d180310899154e07a813500ae1ddc6ff8ddf234638440698473014e1f5446d88550dd247641db83c11c0610341ff84dd09d61714706443581ea015c8ae8dff234638440698473014e1f4447587bb0dd247641e091dc847b1ddc225843f01ea04d402b823d013e028c46984770b8a47646e984dd076e))))) (q (q (q (ReplayFast.packedGroup 6 0x9498187210e3a1c5406081f50dca1b841aa8625056237240fb81f501ea364c2df8da32416362c02d922d04c203c419c927e83071e0c0c5877501ee021c171829705360b0c11d80df004a4c0c0f4807d08a6031423d91cd15b6060c0b6844b10c1060e1718775010e0a5c14e80f51b2616fc06d920b030639c48ac423b81ee0b8c3ba8087052e0a740c5930303d201f411d8e4b1cd638dc710805b04ea0e8c06b845322b508ee0c5877501ee021c171829b045a009400f871d0e2a08ec05680c10dca1b84158823d01ea364c6c791f32416016c1d192e68563009400f80f50e3a1c546cb823d95b2191a11dc7830eea021c171829705360b0c1168025053a4c0c0f4807d01ea114c11d847b018a03741588d9684771e041d9930303d201f43c2877704760ac42f391cd047a38543138e4e847b01f40f4930311a61f5446d88150f020ecc3908715086a0d54365855b047a38e413a825e886b01f40f4930311a61f5446d88150fa223ac4168775086a189436e86e70c56156c0ad88608c57389471c80d704ea4b4a21ac26104ea056c71842b181ea364c6c791f32416016c1d1915a84771e143bb87811c3239bc2ad85e70b9a32b41c48c5681ef07a40c587210e2a1dd411d80bf01821b9431280f71c96397415881f503ee0d546f687911d250ac607a8d9f0eea030405f86e10dca02b405c8781076638846df8db71d2903de3ba823b018202fc37086e5015a02e438e8715056207d40fb84350c56372407b462b815a02e407a8d951b6e398a21ac18b1b5e2b7407b42b18eea08ec06080bf0dc21b9405680b903161c8438e87150f020ecc15881fd06aa10d431583731b8a37266db86469b8b03d46c98d971b1e362c1d18339174136de0238ad88c5707f4981862a886b1c8438a823b017202b40608775017e1b9437082b103fa10d235dce150d7636da158c78103160ecc3c182b10fb2011c3828ad98caa01da11dc18b01ea08ec6cf8ad91b8705b473b4ad99cba0dcc73587850eee1e041d98e2107462b646e0c777184a1e143c08e930b52168c611923f184d36fe72e8e6b0f064c026dac78102da0eba56dc0f51b2e2b6c7374daf9cc2156c43080f502da36526bcc3a3185a10ec6124d75857a0262639c1e900fa1ddc3ba8e551b72385c0d480cd074608245478a87100e10f492a4c158fae029a609c7210e2a39bc405c55b10c2202c36546c18d822184405c15b06a91f663c28783057e075c3ec83731016209c2ad8e250d763712413c777184a2d3c1d182a31b65202e3bb8e191b7639bc0d4855b14e51f663bb8e551b72385c73081a90746156c54342b181ea1ddc6ca8d971b1e16fc1b9880a8477062c11d82b10fb205b472247d9856238fc1b9818b1c821e143bb8781076638541d18c250ab62b6472742b1831608ec98181e900fa1ddc02d82b1182611ec2e085d9182a31cc1b982351af20a746ba8287104e226c3ec8d8388c647ea6bcc0e3043a47926bac16d1ccd31ce23d87770b8a137498181e900fa395472f80db18e5305623d87770b8a13742e085d92606305263ac2a316ae10ec5a74c1580b607a403e846308aa36ec6e180db014e1f5446d8c151b7d31ce23180a70faa396c46d8c158776103c94f4c1380b64c0c0f48add18260dcc11a8adb08c6038c03e8e6f01b6029c3e988ed0fe62084143829d23ca46840d28ddb01de0632609cadb1cc12b7622a8dc515b7156c0b688618e421c543c0834d075e1b2a158c18b04764c0c3c287770f020ecc158886115b311ec4b6c5c10b8a14c42f5486181ba016c0f4807d102e0dcc11a88d30fa623b43f98821050e0a748f28861034a06440c680f124ad234e23180a701b6036470c486181ba478240bc7810f0a179c3bb8e551c2e3984313c3a30ab6173465642b18f02062c1d987850eee1c8438a81d7056211ec2e085c50bd613ec21ac35508690ac63c182bf0f0a1ddc3c085e70c4e0dcc56e855b14e6315c6128b4f011a080c6d9423ba60607a403e80f51b2636546cb805b01b6118c1b98235014e1f4c4768821050e0a7c6c8418b831608ec70392b3256e0ac440b48198ce64aa223ac55b08e91eb696d8ada8f230ce407882d500b61ddc1b982351752099c2d487ad103118ae0fb80ad017203d43c287770f02365470b8e3f1bce011c23180d904ca13742dd80770a8e17aa21ac62706e610d44b683392639189e22a8db88aa71e043c285e701ea1ddc2df8da31b1e12462e68c56886b1ddc430439f82ce075211dc71503160304315871d0c9602fc05987210eea08ec7258e9723de0e7c1aa8ded06722ebc609837307121adc72e8bc31b9e30521cfc1fd258108ee0c580c10c562b6438a871d0c9639448e6807d03ba1ddc390877509220d5411d81f7086a022c15886270f220e7c74d8e1506e619cc06c855318b90e7e19c839f06e6379a3c8c7750f221ed61b98e8c8c4f1ddc3ba8e531bea4a7419c8bb108762ea221ac7150e3a192c21a931d1af231d4639443588aa371a11dc7210e2a12441aa818b018218ac38e864b086a07fc93482b104762b746ba855b1af24a1c36544918316030431587210e2a1e040fa81fd1612189c934815b069a0ec4365855b05622b720c5c18b0f6a38446fd8e070e421c7438a864b1c0a18b424883551bbe0ce4639418b8f6a2b640c5877505621ddc390871d0e2a) (q (ReplayFast.packedGroup 6 0x3dc16e92832346060c072833b073e10d4143830d062a0a7437983710922036470d4491814e1f4c47688210fe639ec2ad85531cc50dc6941843506761e043c285e703d20dc405387d311da1fcc248455386e64b12248ce9d03d24a0c38a871f0ab61b2c1a08509232e4a5c1b98d2a850f4a0c21a839f06761e041d88371050d10d616892791cc2156c968439f88d646e21b8c7810f0a179c94187150e3e036470b8e2506e6156c94b817309fd0cee3c087850bce017472d8e8b1c3e0dcc2e689a8850f07a494191a306761bcc38e87830c3a029c3e988ed10421e043c285e725061ddc1a68e9d0ab60a1c575930b16450a1e3bb855b1cc60dcc1188287049631621a6c7771c5a38e470983730ab6124219dc0e505ba4a0c3c287830eea1b8418880b70582011c92781d5012d060e07a8d9506e6154a07bc18301ee062e70080f502da36320c1c0f71bf6016c703808103164c0c6ff92610f021dd41d98df703c60e8c06b833b03064adc708808708de029c3e888eb105a0d348ad92d3053a1ad414c822d2235060e6fd818308d638120c1c0d703c6016c04080a70faa236c42a818301ae078c02d80a70fae231442087d111d620b41d1877525a60bec14e83711bfa021c87443719c1e03d46c6805f24c20a14151839b185e36c412d80dd1b6e30aa0c1c47b0eee1dd437386e10db602fc31285c50306381219dc18b01ee37ec9818dff1bee035c703808103c6016c7069157014e1f44475880107460cea1a6c2751bf10cee7068df701ae3a8211ec39f23c908ee17186e4830713748e240f781ea060c11e80f703161e043c181830e021c8438a843504760cec1b8834d10c2156421d92328ab31bac2aacc2f07222f1a1b8c18301ea47fc03e81e903164c0c07b81830f021e0c380823b08de0cec1b8816d01ea1c8438a86eb02ae0d546c5833908a70e245d9433b8676399a225c77506e6206211dc23b1cf910d63c0930303d201f41ce83af047611bc19d837182da03d46c980db00b6029c37587d111d620b490582fc86d703d43ba8d9506e619cc91e433b81ea05b46cb423b81ea459a0c1c0f703164c0c0f4807d0e421c543c087750766060c05980bf0476392c7358e971c42016c1d180d706763a4c0fe83551bda48e419c8ba106e61b2435b8e5d25960bea11dc183017e02cc3c0818b076603dc39087150eea08ec2cf81fd06aa0dc414b84351c2a35dc70c8e291bc2384c19c827525b60daa21ac29d0e421c541aa86cb260607a403e84350746035c91c843d089615546f2805908a5155691c805b08a71adc17d444b9ca638f402d827522b510d6390871506aa1b2c2ae8e411afe39cc956836b074243bc919436b8d9615542ae836b24710dc6390871506aa1e041d993030eea0dc421a8e151c2e38a46f083390f6910d636585550aba07a403e83a301ae48e421e87b100b2029c3eb88c5108210d433986710cd635f471f833904ca2e8439e92b0886b07a47298e65067220c21b8c7750f7e4a14954423b8f02062c1d980f50476304c6cb43358eee1dd46128c2d0ab60ac63398e9e8307062c07b930303d201f43bb81831c9639ac74b8e2100b60e8c06b82b106763a4c21a85c106e2201c46287d7242a029a158ce6b1c420e8c74b878107661e0c3ba8e5d06e630b435b8701185d060e3c0818b076603dc98181e900fa1ddc0c182b104760cd470a8e291c36112c2e085c501ea363c29887150e3e056c282444b80b6498c043877501860a5c14e80db0dd6384c13a915886d719c43358c5f17410cd698183a306d6394c38e87150f021e0c380864b06690dae06b83a303d201f43bb805b06d611bc05387d111d6200421a83710b8110d602d80870eea030c14b829d234d0dae02d80d7074607a403e877706d617041b88807118a1f5c053846b1d1d0dc62e3820a86d7016c043877501860a5c14e915304ea38f211dc78103160ecc07b8b0906e20dac11d8e4e86e31e041d987210e2a202c712436b8f020ecc3908715086a1b040f4807d01ae016c981846f014e1f5446d88550f020ecc11d83a30aaa15746c2846f00b61c7438a87750c963a2c1dd862d080a30ac664873d06e20db41b544358e421c5474f855b0d810ac63c083b3260607a403e80f51b2e390470c85591ce608ec73782b1008e037402d80f51b2e017c73488d3077618b43ea88db10aa01dc20384008563016c0f4807d0eee36ec06580a70faa236c42a82b10186171426e91c68563021c3c1877505860a5a11dc7210e2a202a0c1c78103160ecc07b930303d201f438e87150f06060c11d82b10e024734325843506e6360c3e988ed0fe620842258011046a064c0c28e52889703740238083050e0a7404c44359cca385c1d183358dd6332a158c18b01ee1e041d981830f0a1e0c15f81d705621aec0c580f70f020ecc0c1878503ae0ac41b98783057e209c11a805b260607a403e833511da1f4c469433586e601f44108185050e0a8c6e342b18f060afc98187770eea39946be8e3f1c2e36e402d83a3035231cc5438a4714d62a3c2be855d0d320de41b8878f066908ee07a87751b5236546c7867306e638aa0c1d3030eee1dd43df8e411caa4a1473989b718ba30b41c6818511da204c9098e6881ef03d411d80f7030608f66e18d9e81ef1e0c0c5877501ee021c171829705360b0c11d80df045a) (ReplayFast.packedGroup 6 0x460a131c7850e3e135403180770e3a1e0c13184270c3a0fd2143c135250603d46cf8d95066a19cc6d442819c2e19cc714418b8dce062c1408e170ce64b1a140c46301020364879418b8562398209ac0f7026a4574390871506aa07cc8bf81c10302261c390818b065508f607a8d9883170e9c0b686cb01ea10ec6cf413581ee4574390871506aa1e0409a83b10302062c4c3420f8e420cba09ac1350e42059c197418b9cee061621d86ca8307016402d8de4826b06044c3915d010a03d43ba8d931b3e363c6c582d503c60ce409a8da90ce6365416d829b005e452c0fd89b2826b020402d80f50eea0b7c21f8463014e1f5446d8815026a099c11682350536365209ac2df01ea1dd431286dd0de6369a07bc0f7250604d495b818303164a0c6fb81e31bfa0b446ff80d7074637fc702805d05ca4a0c6fe91a31bf20a7c3e7921a830704d407b9283256e098c7074135847a06140c180f70e421c5409a820f02da05541a78281069a39f2140c2e500c61c8438a834f0d9609c431e9227089d083e0c18135030a36d209ac23d06e606140c180f7250603d43bb87831b2e0a1c107813515d6309417682bd169d04d607a81350b7d083e07b8781075e0a0400f820e850f03d46cb8d9f0f021e0c6d4870106d5083e941828701be020c07a8d9700c61ddc3c182e51b220af414f8095169e083c88285be850303d46ce82e500c61ddc38a871f04da09ac31e8341244e362c2df8da30a120a02143c0f51b2e367c3bb87830eea0afc63a8d86830b060c07b92830e421c541b892a1047a06140aa816d069e39f4143834d889639da143c0f703060dc494192a1047a06143c182870582011c07380830436025a143c0e705ba018c390871506220c3421a83a7003e0d34928418586e607a494191a301ea1ddc3ba8d9f1b5219cc62e818511da1f4c460849101ea033c6c387751b5219cc4dc846f01ce0b7403187850f021e0c38f8287062a1b9c37d86cd0c4a09b400f80330912114404b8c3d1b36072c32d841f09aa0fd221ac3a701ce0b7403187210e2a05541a7821324a209c40158ad90daa3a021b8c0f703060cd421a804702da0dc221ac16d04c6039c16e928300c61c8438a878305820c441b8801f00364944136834f0daa07d406243718e3a098c3c1861d01ce018c3c287210e2a1c7c0aa8077069e05bc0b0925109aa109c01983f4869b05541a7433581ea098c6d3428781ea0e9c6cc426385ba1dd431e92a4847b03dc0c180f5250636540b68e5683071e040c183b301ee4a0c03180f50f061dd411e8d9f1cd6388472e8dbf07460dcc02380dd185a370409a8e970d6e1b146178c2b15b21bf211ec0f703061e041d9823d2506098c1a68373050e0cd41b887850eee1e0405680b112d90dc6941878107660d3419a80630f0a1ddc38a871f00ee0dc42f585bb0a0a056c0a3844b1cf90dc63bb85470a6a16ea1a6c7810f061c043bb87751caa39946be8e1707461bac6678cb50aa230ba19ac81708ea0dcc7378e2507460cd2143c7770eea012402391df243a29cc21d8a7a84c703dc0c18781076608f494187831af602dc058847b0fb2011c6ba423da50603d43bb87751b2a365c6c783731af1060e0c18263086a03d46cf80f7047a3a5c9418e5d03d24a848d187810f060d3437486fb08d2029c1438370886b0174743437181ca0b743e987d711da2314410884124ee0dc495d4287a50639741188e3684c708f40c180f72506468c1318287086a0dcc05080e525064a8416e80630f0a1ddc38a87810f061dd438f834d0dce1bec2a9867318ba0614476883d11820dc4366844b0c4a09b400f8077084a17ac89d85ba8aa703647144435a506036470b428781ee4a0c8d18183047a098c0f492a10f021e0c1438373069a1bec21a84918eea3944053805d136e19cc747443586e6039416e87d30fae23b4462882110820dc4186829d051649dc11886731c790dc61b980e503d20b74031839d060e20c496b833315b2007c928434d81ca0b743c287770e2a1e0438f83150762056c0b985eb0a0a16ea143d283254239942378e5b01ca1ddc02e83bb014e1f443ea88eb11b620044368855050e1b9c8ca928300c6101c204807700963962143d2831c2e039416e8315073a493c95e820484c707a494192a101ea1ddc3ba8da91b2a11bc339837318ba26dc0c288ed0fa610fc053423d81ee0b743ba818308f61b843798e9501ee0b743ba818308f61b8437986b32506468c14380e5047a0c341318373069a0dc406c92c686e30dcc168829d08c607a405387d311da1fcc410828b24ee004421d8192869b11ec02c805d122237ac0fe8e80847b03dc231928323461dd416e818308f61b8437986e50c4a0a1c359871d0f021e0c1ce83b1060e1874131837306e20d3411e80d9019e36ca11ec0e50f0a08f21a6c34d258d0dc602e8939135e255c1258e34869b0b4407281e900c6029c3e887d30faa1f5c47588ed11b6231440087f3104221544208e1d10620ccc928801f005601dc7408407040a100490f428781ea369a0c1c0f72506060c72e837301ea367c7498e210f0a1ddc38a87810e3e179c2e68c570b52314427f815d0a11060e0f480f72506468c0c19283050e389406c84630f021e142f392a10eea0d341438e9f1cc20dcc3398231136e0cee90b828c850f11d495f418383d2))) (q (ReplayFast.packedGroup 6 0x205e077928a902b01ec93e418b83c2062a409c1e125d520460f08824901f1194979480d8836445a036c05700d901a602b806880d7015c035406f80ae01ba0c6c07d0319097e02d825e851301fc144418f80fa063a0c9c07d0325100602e8400811f01ec04743ff80ba0ffa202c05d0809100e02e8402832301f40c8426780b6099a130c05b04c104fe02c813e8277016409d413d80b204f209cc0590271130e39784c2898f1cbc26344c58e5e1312260c72f09810a3603f828c8883020422047598e561d623aec72b0eb912fe39784be851701fc145480ba1ba436a30ac72d0c29184639686108c271cb4309480791c623523ffc8e311651ff647188a88d1b23cc34647fb91e6219a3f9c8f310511fc647987fa8b7f236c2df47eb91b622123f0c8db0fc11fa647588108aef23ac2bb47e591d6217a3ecc84d10951f5e426883a8fab21343ff47d3914622823e8c8a311251f3e45188808f93228c43e47bf914621aa3dac8a310b91ec645187fc8f5f233c45e47ab919e22d23d4c8cf10d11e9646788aa8c4f23fc313479191fe22da3c7c8ff115d1e1642288c68f072114444477f908a21ca38ac89b101d1c4e46288988dd3231444346cb918a201a2bcc8ed0af11b26476884e8d8323b440646bb91f61dfa347c8f90efd1a36478877e8d1723bc3bf468991ee1dfa343c8f50efd19be46c87128c57235c389462791a21c4a00bc7af002d16fe3d580168af31ea400b45778f4a005a1cdc37303d20b441cd457581e201648c942a583be0a922b9c06324a115c63cb9128888f0224223409d8106027204cc083013109ae031826a88930224224444d811211322aec7750d1109ce031827284df018c137426d80c609b2138c06304e10a6e043829a8527021c1494295810e0a5214bc087052d156604390e68533021c14c45538eee15ca2a8c7750d1912463bb857488eb1ddc2bb444f8eee15c20a5c0610295025e0418096812b020c04a409b8106026a225c7750d1510fe3ba868e887b1dd4343407780be01da0cec0850339066e042819a834302140d044358eee15e21cfc433014d03d607a8da086e303d46cf436b81ea36721a6c0f51b150cd607a8d888563201410242a580fa03bc0d3818c850f174420d8c788503182c01a42638072034c94491f08347034c8f8419f8596035c1d182f6830b17042e184ad0aed060e44d8842826b211443140f791d61fc2053c0a71cee03dc09a80a703021c8438a915d069e261c3c083af0309029e09a80f701ea029c0b68d9f010207cc8bf81c1034a46448ae80f51b2e362c9068d871b120b2c02c81ed007e060c04787c911da1f4c6c1418381ea0a74151922f1b29029e3c08135076603dc8ae80f50f0a1c5438f80a71b3e39ac7108ded02ce035c1d181731d22060c0fd8e930bca140c27085cb1941060e748915d1bda376407680591c4248648bf81a5040a201446d87e90276137427092651d25029e09a8183250635643c083b301ee0a040b38173033e01640f681a3017e07ec1cf80a71b9a388c71280ed09c2098a053c71522ba1c7c28187810f0a17940f6828701ae0e8c02c8081010a1ddc05381a1034a460a143ce6d1cde13842e58ca107123142053c0590102018c01780eb04d609b4199862502721fac46287d710ae029c06b91c31cdd068e07b81350f020ecc9418d590502067c0f68059010a1e143bb917f0346076c07580dd054a0a1c158826382761fac46287d704c50ac671184dd09c2499471242a580c6118406282e51ca10a1e07b917f034a04d43c083b325063564140819f03da0164040828701ae0e8c8c1428781ee1e148bf81db01ba1ddc04281a301d600bc0408135250635648ae87150e3e39b414387bf249239bc2829264850f018c17280c504d639a423d83331c4e0364900419f810204d49418d5901ee4574143819f08d637aa143c05d1bd50a06040915d01ea365c8f98d8b1b1e01640f683a305023624076828703f6368c23680a70fa21f5447588db10021fa4105813902760ccc2d086ca850f03d48ae8d8b00b202043bb917f034a0814402880711b623143f487d70276029c26e846108da17146d1428181ea36546cb8d730eee1e0c91580fb1b0e0afc8a582a324762d8c0fd8b490cde19d41528da2830703dc8ae8183026a03d41408d9f1c9639ac90c8e211bda059c19c80d7074637640c581730fca3a4447588010ba2082a140c0f7026a4574390871506aa1e041d986cb030210ec4c342638102234a0cfd15d1bc237a40f180d70746029c3e888eb1002082c1028def0b9606946f881fb22fd062e0768138826b04d416e806301ee457404280f50eee1c8438a818b03e6464407381a3005e0074928826d069e0e9c939831515b222c20c5c13505ba4a0c03180f722ba060439087150f021e0c0c583b1069e067c4c3925104e20b04143801f005e1894070807722960c5420380c103ba07ec3738e770302261c3658085010210f413180591c3639d473d80d92382494a131d15d010a37846f88deb01b2494c02e91c0831703dc09a806306b24944017914b03f61c548ae871f0302261c143801f015a05cc281816703ba02143bb81a100661e143c085e7031638846f68e911d26172c2708bed072231420c5c06300ee101c0d282dd2506457413192a10f6201640c58315073a0a04231808101b2) (q (ReplayFast.packedGroup 6 0x12b423a4781830a00a4059814b010602143c08e5513c2397c4e987891cb9394e10d8e52944322144c149fd93fa146c51049d393a6398610d83b09cbf020c042878b1cbb075c0a681d893a702240539137010e0214091832b0f1a396439285950aa2397c1c189d3139639744ee4e5f8112021c0428977130225f44c5851b1cbb10ec83b83731fe1396e4bb851b1301274e4e3851b13a5396604180850b3208740eb4e57810e02147f3837320e13956041808502ae05440e949e1805202cc3c0814b030a020c0428e55043605340ab81d90f12391c4c9838313c1395604180851ca7048c0e94e3d8f7213020c2c185123e048c01480b3030a247c3c0814b226e2684041808503a6055c10e89ad010602140ec878b0f1216544d38e3d0655391e3a4876e9c7b0224043871b0e4a1dbc2a889bf1372146c21d90a08f03020c042815302b2074a0c2ce471c7a06143c08159076138fe18c832a8f03391c71e8e3f030b02dc05a80b30112021c04287870f021e243cf87a11376061445189ad0922112c4d389b90b461adc8554e51816a02a41884e4f8f6e1a226bfcd7f0d0d39366dc84be9c971cac6654e3f92d202cc014814b1c8e38f472489bf0e72020c04283b1044e05344d68e3b0b1238fc7258f3d035a3d62725c1b5035e3e5a724c7490a6e1e6c3b74e4792d20d8c1c689989c8306ac7b44e3f8e56147c28d899d134236741f289b10d42490a71ec999071a25a271dcfb31fce06ac7bf4e3985c208fc1364e37a2ea04e271ac04f013138c6384870d09e138be12282470e5138b603f82c7248138ae2ec85c29c53039c1d3830c9c4f18b42014e2581e237da236c08108da1fa2711c2d503e2476a127c277045e093a710c1270661387e07082b5013138760738e1b83ee031270cc69b1bb9385e30a8e15a1c61d62709c0610a0d38461ed83d513d9383e22a84511e7d31d663a86789c1b1bb43db88e49c1321e445d49af935e0ffa703d2450ac13816223843e9c07148c3c187c49c031044201418d83ce03c40c64dffa4f6023a6fec7d30d1d2176022885c8fbf106425e87df00d537ee07680f11e611f7e3ef81149bf3041c8a44df780b24b7a6fac6070e9e1ca26f9c0b1015e1b826f8c2c704620a7c1444def83f204040a54ded83c246cc09e4deb8fa2241c44887af0d6e19dc3848794862f038404c430f862e02bc1874de988f643c26f3c77d1bb6169443a8de591fa1e526ecc3691bb137862a4911c98e716946398de09bc729bc1bf8c209bc31df428691389bbf1e946eec5ef0c25376e24c850d09813766113879b0761375e3c788a49bab17bc8b54dd3844e0ec26e8c5970f1931762cb8c5c9b9f12b42a94dcd81f6066a6e5c4d30e46186a6e4c6a70f19371e2ff86209b8b0d941d84dc38e5e162c34443f78f2e1e321f6c3ed00420fda6e0c04f07820fba6dfc6591a5536ee39286209b731f243474db78f321e326dac749225936ce2c984a709a936c646f924a9b5f21dc45386110e1a12fa6d4c4a709b1369e32d861a9b470d8c1984da18ea20d3a6cfc3e51b3b129426b4d9b87ca136a6ccc79d0bd5365e391861c9b2b129426a4d938ea2051c1a74d918b3e154a6c7c8e10eb136363ce878c9b1717fc21e4d8987ca448a62fcc5f113d361e3998d858f92360e47387569aff21e42604d7d91be1d5a6bdc79f0f1935e644e889f10ee2384260870b0ead35de3018601006935d63c8868a98270c0473f421f8afe304a108c21f042203126b9c131065d35660b581d49a5717fc30e4ccb9b961d5a63cc53f0ae131d647088ba98e708041d84c5f91c21d5a62ec7a10f19304e24d856490b3016c42c91d122d2476c0068260969f020423787e89613020c06f80c48c5718cc3d5862a95bb013c04b4adb880236040364ad98c0a10f24dbc59903b526ce01e840d080226be6c0806a935307e4080819a930f181437045e98a8e178e2f487890bc522260478889040d25b6083819a92af440488e822a92730394488c04b21f123fe0f68339027123ee25685910b5e113a47cc14b09f605fa47bc0fb03e607040cd48858d522212140c60d050123d62338465217d23ce2a785c491e3020c0ec48ef8b361e32476c07f05a2462219dc07f05a20dcc19d484f809a213a475c84107dd0eae1d5878c87530ea43c648e3845e10e48b9825e91b70c7c19448d98622235e3cf83b091ab119c3f448d38f8a1dfc24a48d18df21e32467c04d0131231e2ff861a918b0b7c18648c185be1bcc18848bd808e025a45bc2d323b522d600c809691670dcc16880f7103e22bc008828c9163013404b48af86e607a40c648ab861a22a618a86af0581228e37186e10c0a1542450c3b907fd226e36880c491331aac160489381f2052a444d1ed1005221e42083f2910b17fc2a848818d4e154243ec0f7031d21ce2e8820690d704ec8bc826690d304ec00bd113002d219e01983f090c7172c270820724ce04ea430c13b233e1f7209fc4eb027d217e3f4918490bb12f408a4855a2e2081a427c1cb01be025a426c69b0d19212e06f8098908b222c2af4843a54e0a22420c3c507861ca241ec1eb0fd120ee0d2809686a71da4332434b86961c6c1a94831a39e1002143c057050d20b602d911a9053016c6e847b380ba1eca413c1e12339209603f92769043119c929481981024ad2132c2d504c9) (ReplayFast.packedGroup 6 0x2dc05a8089010e1c5c3a3892e926f1e7c1d7491d8c3a1c94194490d849618523e8c3630f36398221bc7470ed901e61c88078855b16942d48a14850702d4015826a837702dc0598089010a1c642e1843480f301e41b18089010a264c4aa837913c206ec4c0828312fa18dc4bb872f0b0a1a3c3e4913112f60ab46ed859f021a10d4393832a855b27841bc85850e5e1a3c3e48083010a143424c84370402130408681d3123a069c72e428381060214141891d1cae0ab221bcdfd0ba50ab6141891d130215f44aa89e106f21e6c041808512ee1cbc724897b055a07640868db91bb50ab64c0897b0b4225dc24d872f0f160ab43b7854b090a25ca156c089010e1c5c2a890ef13150a0e0c38e49130215f42a7895513c20de405b80b3010a16f44bd92750b421f44705868e837701e44c983630376088448e81871ca625520dec52f1c8d06ee3cd8363016e02cc044808512fa164447d849108ea1c643b78e2b076101e61b1818501121cac7358379055a24dc1c889e1123a260472d89770b1a01e44be88fb12f6044639b8511199501e64bb858d13c224341bc872b010601e40438085030e1aec34587d51116087c04684371eae3d340de81bb0506044408780170315396e31b897d030e394e0418085011a3d6250bc8df0eb1274e11383b493071e841b18dd292c31c34198810d098919be337894d8f9212fa388c58b199519b6356878c855b39ac0418085055a1c444a6859b0cd9253615689d2924f10ec86b4711926e1c4449385850a361ce41bc872b142d24de04180851ca51c462e383790e56020c04289e1123a397c72d89770b0a1a3c3e4821b03ae074c2ca810d0e210ab673583790e560d8c0c28589055a0e444f089770d761a2c31b87d5111625f40c3927512f624dc04180850a5602347ae49378b12142c04681bd037604341008178925f154421f86a70dc50ab62c48e6b06f21cac1b1892f0a360ab449b87390eae237c34686a3130524de28d85890e5639ba496c6cf0df90ab60448087110a146c2c481a506f21cac0418085126e2534738875b11be1a34348869912c21e7c3c6892d1fc60ab47ac4e718112021c442898b050a41ca4a6c3790e562534737c9e11cdb1a34514c8df0eb9253605a802b04d60224043888506f21cac042875b11be1a34348869912c21e7c326878d145224b412d8fe0926f162428d83790e56253434688df0eb624da4a6c089010e221434c894c9cd70e444aa4e699f463e5c0d48f3c9ccf020c0438e658d620b02731c53909a50afe0418087060e0afa72fc083010a395e2cd813103b108860418085044138fe39c87589b6b1d342824a2d8112021c34c86a3137222144d84a218b2e14946ca49fd9f3e06a479a49838722260a496c57b06f21cac4c5892d0e72164c2c889fd142f1a94665498f8e56490a4c2c5f10c2524be04480a6925b285c49742218b3208840eb48cd8876157a3ebc49b09811c46260849b12f919ee142867a8c6f022404285930c6d19b610d81d68c6f129c23a45638c6e1ca20c2c18512de158c0c280290166052c3eb87110a6e19b23ebc79b0cd91c460c280b30052052c2b18710857f1abc15f4781919a1a22388cdb50cdb0e444c9466b8d121e9430845638ac606143c0892d13a60dec2bd878b0cd638ec5168711072219b2388c0b30052052c0448085030e263a336c72b0112021c4aa893713c21a2435d87a50fae0dd41428e63110a15443028983130a092c6ee466b92de06122b1c92d030a158c71f896e8ac724b43c58087030a1e044e9837b0af61cac05b80b501120214451844b1cae397c5108e631cca19ac7f2866d0d1e1f443c985628cd719ac339868f0d761f443eb83750e221e4c2b04e65810a39947ce81511fd9399604280831ebe06c47ef81571fd9398e1c8898a9cbf022405980290296020c04284ad086a397c27d8ff108aa3d7272bc0b30052052c0c28781125a274c0448085030e395c71d898f9442397c4c784ad09f610d272fc08911f6164c1c88e5a9caf24b405a878b010e020c15f80a9062935d62fb8699050a35d433c4e559146112a71fc78b0106021c18382be942f061c50b4a2d86c638fa4b1c725065d25864b18a2d0d3e25824b1c6930d32258a71dc789249924b63c08185125a274e1c8891c925b0614496815302be274c0ac8e5e93a700a4059814b13a628840c2492d830a24b405980290296274c510c39112f9263e041808706e63dcc0d58fae925b0614496896f87223952496c0b30052052c4b78d950f02061449687a1044e17942cf83910e5624744bb837b0b06061c24d85610fa21a3c6cc869d131d24b60598029029625bc6ca8781030a020c0428a2102ae24b41c88e5b1c7524b649689270a36395a510c0b30052052c4b78d950f0206141c8891d1cb6061c041808514423e6a72fc1871cbb020c0428fd91eb206c47cb4a219fba06c47ae49e18112021c34c86a31442262a4b7c9e10112029c0a681510f1a0ec4348812b016600a40a589d31cba0534086872b0f0206141c8891d12ee25bc1bd8583030e126c34787b10fa206e42b082030b3e17944c04e5d9cbe25f24f0c9e11cb9397e1c689ca9cbb06141c889810f4239561c4896e93c300a4059810d0296274c3c0818502560e4448e897712fa16240c3849b0a36130443a888b0b4615824e9c089010a)))) (q (q (ReplayFast.packedGroup 6 0x1702513c02700321ab41f84a118a560fba505c59b25c50ff605e802707f927fe0f38e2493f7009c00c83ee93f3164c3c64917922e3ad475181a91d65245e48b8ea703563b5248bc1b1034e3a921fec6a708910f4e6fb852b122d09564fd825507fa1da41e989f90a86101c05d80ab00c6017c013801913fe3c248288e9907e6196474383151c1527fe20380bb0156018c02f8027003210442048eed1e0e0fcc32c8e87062a39ca4fcc4070ed2017c01380190a8614dc50389ff0ca619644fc49ff928e273c05d80ab00be288c18a82f31dfa104483c49f9943a0fcc1fd89f19d323c224f6c05f1e21263602f8ec2800f00540038ada921b170c74a489d80c2017c769487b943a3a0c72d43fd87a63a544fd80bd017214dc2e143d384aa27ec1b38e7707fa39e41e943fd8a9627ea12ac36513f6150c3cd82550eda3a1485443d38a9625c212ec6ad0c35095673b825513f614dc05e80b900c6263474e425584aa04344fd854b04ba0ff41e98653090a27c22bbc6a312190f4e4fd853704aa04342a5825d07fa142c2bb89ed144e282c1e989f88aef09544fd81650a6e04343cd854b04ba0ff4285857713c627c44f289ef0b0a130c24c84c1127e257443d86a30496377a2bbc25513f604342a5825d090a0ff2261c30707690ff64fd850b13d227dc50d8a230a6e0f643298a07143a12648a1912709850976013801913f609542a583f3021a142c02f825d13d227dc50d853707b21a6c5038499098621ec43a87a510fe184471884111e0d09763cd854b021a123c4f189ed0a6e1cbc2c2869b13ca376c43c8c730d0d09564fd854b04aa27ec28580270032097474d83f30c9e196429b8577091e0ff44ff4577940e28741fd8fb087fb288c5158a1107a7161424c9143224e376a12ec25513f6142c030805f13d2278c29b81750b0a2794100913884ab39ec01c805f00c205d410d820113f6152c06a850b00aa009c00c8e9f04ba194c32783f31d3224544f489e300d6248c49f89f113da16143de810f0d36174c749889d12e236bc12a83d30af109764fd8e7b00723a7c03085370a96035402a8ea1213a3f1c20880ed122a01ac4f289ef0f760ff42bb825d1d2625c2750c0bd0172170a74fc9fb0a6e02f405c80631d3b170c82b4e7b93f602f405c805f0a6e39ea74dce9b0822105c7da4e9b80be3af42048eba9d33104420b9092931b263474389469d2f009c00c861907e53a5602f90c908223cb2748c6b10f1939fe02f8f270822430a4fdce7f13f53a1e32e8659127e123c4a74a0d893212fa4fdc9fb06ce428a4fdc06100be27ec4a38e7f0a0e250c289893f085e197c245894e93f73a541b2879b0ede1d1c38d8e471d2644cc7488a0d1d0e14344fd4e9580c2017c1b3817d02f6048c87e4e938e960d6c72e4e9180c639fc82b4e6f85e60e924c6c64f0cb239bc743848f131a096c51549b3877226ca747c06300be3bc4746d01704f64112745c06300be103c20d8ef09cdf193c32e8e6e9d1309d413b8f02905f20bc17c4e7d817a02e403085c31cfa17024fdc9fb04b625d2743c97f04b62872742c0bd01721d242e14e8392fe287412d8946941b28344bc825b128539fe05e80b900c2170c2e087491cfb12b42824e7b8b863c3a73cc38d138539de0318061069539d62cd83ee9ce73b9c13a8efc9ce309e413b901e9cdf25c412d89ee9cd71ac4730cdbb065139760318061063e0d4272dc06307f6419272bc0631ca717f43234e4980be3c2413b90269c17017c784827920f11ece3e0885708224892130c7b304c137f608380fd03a937ae2ca81da9bb30ee420583fe9b730b5c1304a2d816202bc3724a158782111a4f0c0ef0356063a066c2cd019a476a2b5c56b229126ee8a3826a936b156c0c949b187921ca2381c2cf04cd1bfe37f87870e0526b606e8076934f11e434083c9089122463d788908057018c136802b0189269646f88a70c212686252899d8ea21ca24b9c6a112e5264e1ec89818be218424bec5990bcd25ee1ac914092e70f5c30848cf8d26168c467870d0e1622e645c8676919f168c3498deb12e5075e3c581d7119e07524bbc5ff051e157208fc323023e0cba4b9c57d0b46157a4acc3e107d200d24aac6a306fa092c17682b2927b14f46d9492f809e027248fc3af0c530b9c37642ad9dda413c206905085571b1431942218e8e06ee3cd876c830b0f3426b407980f206ec4df818506c625a439c875904421cac4ac8a2d11be1a344dd8959016a02a40418087127a0c441778f77055641b2110c92f135a088448f85830b1a18a20c2c36300f206ec4df872b12d2256451682ad030a26b471f892f11be1a34041808720e60aac7c0418580f225a405a802b04d60d8c4ac81850106088448f808d1e9e0ce47b6492f8b0a15f4314c9a10c6e269a156c36300f225644b48185016a00ac135893d055a096c4da864d1362092c3148fbc855b25640418087050740fc7b682a7202906ee03c895912d20d8c3cd82831bb206ec3b682ad136a24bc15689b512b202dc05a80a90112021c4dd893d06222554177825b208e221481e89b90dbe19cc8264955936226ec4ac80b5015224f418882ef0496096c809492f8cb226c449e824b04b64052156c9ad0cae194c4ce848f137506ee05b80b50e921d1c0dd892f221226944da82ad13721b9436290aa925f) (q (ReplayFast.packedGroup 6 0x46c440280ab003203642768206812b017c0308ecf04723c2420e88611dc20784076813b2362201406c8485040e06940d88ead01b2017c0308ecf03c203b409d87ed1066444c0318ef10156015400c809508fe3be472b82b5091e120478089190592305223fc0d900be018476781e101da04ec8d8880500c63bc405c802300fe0b3c6fb847f040e066c0d38ed69caf02ac00c8095053a018c02f8ef1056a3ba478082750592035c17c486180be21840b88f1e90f71d441aa486180be101c013801910c212e425e83ef1e25218602f80610a16043405c802310f621847568e571dae06740e181769caf017c086887b10c23ab40558019012e017c0308ecf01da079c09d87e722da069408a80431dd1218602f80611d9e03b47418ed703ce218472b4e838172008c8a4487b8a1601846d989f50a0e167c2d7825513ee147c500441d8472017c0308ecf080e137420e8f1f09c21054790887b1e25395e01f81ab022921ee08680bd01723a1c4fd4763804e00642cb83ee883b08e402f8f09083a05c477080d900c23b3c0f085c701da018c7788763040e20143dad1b111fd1d8e02f823901560064276c1a50362025c756441d80be3c240308ecf1e9a3c7c0b88ee1080e009c00c87b50b9a10743b487630a860d8477783f31cae21ea20ec05f04723c240308ecf1e9a3c7c0b88ee10f6a173423384ed01b2078407680631de2289420e83cd1dde3a0c2438a229d07246402a83d71436193450e8e83128e0ccc12c91a88f6b017c26e80bd0172170c790441d8eae1ed420e4f4d89c2144c28b825514493c66378878c9dbf017c76f84091dc13bbe02f8ecd9e463ae62048f188bb7102477f45578dee43da11cc5db0472017c2ab8ec11e113a6e030805f08123b322abc2390aae05ac74d4eb59de23ac62048eee904f1d3428445db882e104411c8557212605ac7da42398aae101c013801907de133c4138eb90472018402f853d0a5605c42088eb10bb63ad2796ce251ce70ea44688e729d2f05c40ed48279d72155c11c8f2d104e17340b88fa4904f017c75e8f4d08ce01847c880631f5a05c47d28e9712323ea413b88269e9b018c16a8fac9e5b3ae40b585569dc7018439187170a113ae62ab805f1d76133c75c84111f613b560138019099a0fba74ac7270e361422724ce491e1210648494e498826102c783498d8e6e1d5a2abc2390b3e3b0c4c68ed502c639242ab8e8b083640242e68e949c93167c76a81631c913b560b185e2931b2634208841b1f6d263602f898d1d793b0e76184110836426a249c411081e124a724c411081e167c709806100be3b8c76885db8b9a13ac50345578b3e384c030805f1dc23c7c2e88ecf09c2281a249c05f1e5108e62ed84110472124c72485db0aae106c203909b082e3cb485848e384ee238a753c2e704f23a3a2abc7a10f3a155c2088e731d4b106c842455788223a2c164827913be034c2ab49df80c2106c7e545db9c92124c11c840700c2017c7528ec31d4e3c7c7458ecf082a3c4c774822f1e5a1e843ce85db1ce63b8478080d904ea0e8c7a6848113bd3a9e761805f1d4a101c207840908ca3c547538eeb1daa018c02f8ef3045e018476887a10f3a176c7398ee31e06036413a8f4d8592078402a83390746097c48991629e5b3a9c76ac1630bd53b0e02f8f09081e3c3275fc6af0f193ade0f0820a9d4f009c00c84d107dd3a9602f8f21081e3c9a739c0bb01560c52724c23909263924739840700be10240b5853d13f63c1a1cfc0bd00be009c8ec8371873e0dc2739ce491d4a08e23ebc57f0fad39262498239080e05ac29e89fb1d312b6e2089000892708e42428255144a3924753850b092628741fd8735140e1d5c46f887715b61034285852b13ee131c2c6812312552b6e753823902d6121412a8a2509262874753850b0e6a1d5c46e88fd1c92018c02f8eed0c5a1e52249cea70a1639242428255123208e4203806100be0154013801908223adc75f816b099e39cc765854d02ca0fcc26e8edd0c9a288c249846515b53afe724841100be3afc760c4091e0d3afe11c816b1d4d3ade208805f02d63c42753cea71d6d37963ab8de511b93ade724848504aa289402f89f70a3a3adc75d84091e293aee20389fa9d6f10447244eb3871226aa752c05f02d63c22724c48504723a9c12a8a2500be27dc28e8e491d4a3a2a724c06302d6414472489469d4f04ac11c4ea59e3e3a5674a8ea09d17018c74590609d43106c8184e9f8836431211cc48500c6017c11c8fad1d7a3a7c74a8fa89d3f08e474b4e9d91be21dc2634e9780be3af420d8fb71d36101c7424e9584ee251a11cc41104713a1e6d985c49d0b009c00c83358a7a0fba11cc48500be3b0419a8239123213740318eb700c23ac475c805508ca103c75f81711d6a036456d423980c2017c742853102ed08de11c82370c4d3a162ec898c866b017c75c83351d6a05c44c6c40f1d7d0cd602f8ec100c20cd4203820102ee3a142ea85d70a7a3a6c4c68e970f193a1602f8ea11d8139ee42b91d12226476c005813a9cf317f430e4e7380c6017c779816b1dd9396e39187170a091ed63da88e69c63199c33285fd0c41389605d80ab0dee199c35883108c9317bc30846458c921c5c3224e0b9c163f6c0d58f669c1706c40d38f5a9bbf1ccc3ca4adb86720b546f64a2b8ada) (ReplayFast.packedGroup 6 0xb741384a2ba5b2000c00789ae944f0cfc13749fb8d3618424fac5ff13db1aa430e49df8e4e0d424d2c7bb00d5252e449817e833f0a7c0cf426188f20b8c34286de800f001c1304703846a1c0a4a2cde306ee0dec541493186ee0dec542492b8d3a1a5c3508d6689eb144424c84f4883b10747208fdc9253165c26a492588220daa48cc0e50629203648c880d1e5124662088e9e913b00dc44e456b821215aa489c41b0ba2125245ec0dd1179243e2538552921b07ec6e646098c1200d2484c7331bc923fe3cf8700916b1a14224489d819237fc03444819d1a09e4240485588ee28aa3e5c7970dbb0d9c3b646db8b320d263ce8ebe868f02240308349068e451c39483c900691b0636d80c30db9176e38b871d0e46451c2abc2dd04d913b603e805d09be07ac8d28dd889271a84308434d8e6a17bc4d2875881eb03d44fb851513e903d628d8511140d02563168db88087025407a80430822018402f840f1da1010e04a841100be03d403084ed069a010c04a840709263b5444e84850ed23cb4764805f00c2018c7638ec504ea251a189c1b1062513b6203809501ea3a14249c4111d350cd60e18096847315fc24d84be81eb101c11c8027003203d419a80f50472124c2958eba8927025411c8407017a02e40138019090a281c1fd84eb143a121c1f88a230c9a2432244c56d03390fe6284854c84c71e7c1d94239812a098c244805f0926176c16480f5008605c476f80d703c208e4076805509da121410583f906c6244a276c05f04c6124c04a85db01ea010c0b883a31dbd133693892a71c590fe6402880123621fa41fc813a8927098c07a8043080e3bbc3b48e251c62025402f82630472010c07a8eef0de6124c239848902e23b7c0f080ed0032133406c84ed00fe01ec77b8e1f1d5513b616b8055235d133620480948927102478d448980c6017c758447f896e1ca207ac095082203d220ec1b1034e3d721e9ce13140d0ae60308507017a02e415c40f5812a103c07a42b99b661702115c8e1249503d611c810d00c2017c0bb8043012a08e4203805f092610242328f1507a608ac3b1841d01ea0ae4076805f00aa04e48d487e700f6000c8b684ed1d5d03d602f80f50176036c78185571ce50ae6203805f012a102478a822b0ec608e408680bd017207bc15c8e7e883b017c03183391de508ae11c804301da0254232822a87a7018c02f8ef301760b2416b8f0325363caa115c05f017202ac1e9822b083a018c779805505aa0ce40f684892351107603d807d1d5e070c76c43d380c6017c7798055074e3c0c16480db067207b48d4835d121d0ae64fd8db31b2a1712021c05f04c6101c11c80611d9603b4761809508ca102478382b903de13ac1e98efd083a1f9c8b688b513da08f4013801907de0fc425c84cd0c320eac7738043022a069429e90fc87a7017c0308ecb00c63bb401380190592036c1e983ee857322d4131805f1d86018c0308f0f0bb2121415c805f00c23b2c03183391dd91076131805f0472018476580ed00c623fc7764263882202520d1c06102f5062e0f784eb027502560d18095047201847e180ed0316098c06a841d0bb242740f7846700c23f0c031905100aa0d2c16a8339121e46a220ec1a300c23f0c0319051090a0ce415cc34b12fd098e11c80610346017c086817a8347062c04a823905721074752841d080e098c11c80950072277c076847f1d16068c3de916d09db02ac0138019012e0fbc0d2885488ff00e42038e8b04f2068c3de86c11d4211fc20d8f8488ff08bc0138019055e094430783f0883b05c40c54313855e023a131c18b012a05c413142b985720e9c20380bb0aae0c4c1b5c41721690c4e05d80ab004e006451383130d620fc215cc10d057205c474f42b981764a6c0b88407017a009c00c8e8b04c60fbc1f88db30c2e111c750843d04ee252c4a2843b083642f2131c41b082e42c20c5c0950472018c0c590011ffa098c7ff841d08fe0ae48058ff904ee02ac00c809700be0dac7398599090a251a23fc0ab0032026220ec0391ece032420e847f0f96023c14e84ec8f6b12e41f744ed817602ac6c1447f80c23eec07680630f6a3ff220ec0b90046069423f42638472062c04a80b90046098c0d2841d08ff066c705441d847202540c5847f04c701847dd80ed00c6098c7fe418b883a062c0f180950472034401c8485040e201490384ed00d1215625c8114831722d424280950836105c0c5841d0472034401c8407121203b40f088549213017c1b58061004e00647e48fcb1f9a1da473a8f2c84af16548a4418b883a08e4086806100be05d40bb850b1212025411c80d10072101c02a84171232171c29e85310a9224ac49289291262079423384990e6e081c3ab88051002237490391b10fd221fc03484f50316095c02f836b00c641748328ed50ed23cb26c1c3630619107611c81b1034a02ac0308019083a025c7a8441d834a08e40d880ab00c6006420e80971edd10760f08239034a025420b841b0362034402f836b080e10747be8f831f0e3e143b48ed51e5a3de416a93089257142c29e85310a922494494893109321cdc27887cf1b052466242892a916b08e4086886180c2017c0ba44ed9d4e3a3c240c277204111fe0d2841d815622d204ac05f04723c2420e88611dc202542e3805f00c23b3c0f080ed0276))) (q (ReplayFast.packedGroup 6 0x469e16082bd0122469616f83148e231cac2888710845708ac6ef51a3903e20028d0c019004e017c1fa8428a33b2fa41c68c9ca32f0b6c1884d0d9a1a14742888cec9a1b337c28b8d0ca32b31fc28b8c8ea32737bc0bb49738be225ca4aec04312b92276157889ca19f10ec86751918822001a698c49b093234c28c4c49b0932327a847c6b71c1a1d7281dc5471b313e3e8478f8f055e40ea8c2c123109545fe39e873f17e945163a387990a8a4512703c73d0b5212847038794a2f302c42e251778b02162c68a517587ae15da8b9c49b09423442665c59b09a918263958cca8c0f181c304517190ee3e124c2c695130944b671e875ca1c744b445244cd858e13324c2c75721c626128b6c87722a21302422c845114945ae1c68bf68ae3152c2b843698cbe0da27c3c7970e960d6c7c351698a661dc280fc5a3203d459e2fb87430d6a458e12d8632a2bf05440ab81d4a2bb11dc2de421f843e22464488676a2b700cc25b4f778d2e3dda8accb6304962bea7e4c3db1f91455e17289baa2ab02c42e1515382460cba8a8c10d065d3e164808f84a2970bc41778afaa2870bbc376513b895e1ca289cc6b7202544ce8b68852a25b222c8745101825a0cba7c2c73d0b4a3e121b4c54b06d24402894c48b090a322a893c48b090a3382568c2f315a1448e425804f03b144864ac861aa2370fa430f4d5982e2356288bc6b70e7e1e52886c68d2525441623b8448a1ff0f548904da78d5a369a796cf2d21fb0b9413550fb8bfa187a87cc6ad1eb543d63568622a1df1a9434b8b42a1db0f5411c50eb8d4a1a5c5be484b83aa212c0ec487b828e21ea874c49b21c1439e00f803307dd43961ea8c82a1bb161c66c50db8b3e3ed2810c69720412e3634b86a5171931d663a8758a1af1ce439a8be2a193302c28c8bd89cff05342804d3b9926147c63f4cd597be14745e845139a7639fc66a85129a77435c8648d3aa1af342468f851719b14326288851d19cd34ee67d850f1a75144e688851319c542f623b9046a13b17dc35a8678a1271adc4845085816216f2478c08511e141de10c81db01ba05da838c7390e6e2eea836c0c301620c4214ac2db0529418608a916f040d411e1e0844897371a5c5cd504580b246da81ec6970d4a2e725a2c6990d262d12818c59b024a150426d50218d4a2e1280fc5a5193d405e3c383b0a0273834925500b8b022fda804c54b21fd40063468847908e0e925cdc69d0d4a2e6a7fec3c1089906e62c481b89ff330041c68cb6958b3fe46a6858315893fe62be858915753fc62c3858119593fb6543857d15113f9687187569b1f363c7bc4fe38d5a17f4326861a9f5f1a547d74fdf8a8213527eec5870b1e2a227edc8bb0ffe18ca7bfc6ad1efd3a6e3578e9a9c2b1a5470a89809f971a8c3464fc9915a26024a6c3d9132622b64a688ac9f7b126c7ddc4991a653ede135864a9ee73dcc8fa4f859f0a1e527dac6c50e761e527d9c3db1b5d3ec612590e49f5f1a645b34fad88f21bea7d4c5a50f293e8e18686fe9f3b4a343824f97a5461c123e7c7cf0f921cf42784f918a362a6a278c4990b4a13c2726c72f1c993e1e329876c9f0b1acc37d4f838e6a1d624d8c3c713613dfe3cb86590df53dce06180b11ee53de62fb86c50ced3dde35086a517253dce1868f508f7f1efc22f4f6f8c42187432d83ee9ed3162c2c7858715493d9e2c78aae9ebf163c5414f5d85ce0af2514cdaf14513d6e2fe864d0c393d4623c87009e9f1a841a64f4d87b62832796c74d0c813cae213804b085d3c6e2888ab09e13010c4f44613a21a184a783c74d0c953c0e04490d909a613541e0811d0069317e62f85d293e7010c4f94ef98086270a41cc83906e9332e39b8cca9def0b6c14d4eef8d3639b276fc2e707493b6610680c49daf1d3427f4ed18bee1cd49708a169d971f244564ec987920f0430d4ec7848e1872762cec3045708ac4814d8f8e66363c45d4ec38e761af43ca4e199c321bb413a86329d7f1d2429984fe9d77333c35e8cc89b8b084c6e24eb18a96109a683c5a30b4a341a66ac5150a3e3352278c4bf081213c2757c4b10e5134d62d48d349d571a5465c45e78f3a179a753cd85098d252e4a5817c804b009405d829a9d4b0e246384ea18a3214346764e9f83e6031274dc30711fd36c63468db09bdb01646f64e8f86ba0d2a746c5190a362a7a745c733131d248e02189229d0f010c4f141b9840606e2742c5131a193a0e28c850d190139fe28c851b0a1a33ba739c6c518c935a66b8869b1ad1398e17186e09997145466548898196222247cc1fd11f1218e0f2886291db07a4476433b83d20cea143c0d5050d244e06a8912916b11e445a44ed88e213b2189c0d706251ece06a87b2819b01ec0664e2380b6388a72bc0d1040d379e39e8de690a3035442844f58e6e13d2467c6b7119d26d60f589b493271a544c9424f8076093a713c4731c4d38ae0fb8e2a9c831e74382482585a22092410c0d9104120662358818902b00dc40a4e2d8b2e398a513c241144d21560fd8854891307ec24442b994420ae2712c79f098525de35589769bb716146ed4dbf8d5a36fa6ffc79921f5362e3548d8a8ad707ec2b545db8c72176a0dec79903793796091897a935b011c4d6455985c215626f1c62d000d377623d82e3018936e629a85069b07092c3518ddc9acf) (q (ReplayFast.packedGroup 6 0x20c4ae89c296ef154436982929387187439286010c060cbc4cdc11b00690e8608e804f01060e846e0875f9c6a02ac861446f87122d2c2428b50874311bc08e804f01061ab44ae90c307410f0e190832300690e860278e35015a02c451687010f121e741d083ef223e0f0c8dc914923090e862cf85c3226e37941d08767187a1d7a1d0c3a123862dba1d0c3a11e310dc63958e6c864b0c941b848d18de2029c3c6475f96ee2e4428c8b7e8bbf07f40be429988de047414c824522a511f63958ed088df185c08e86ad0eea362c2a886f10da60a4c019804f1ce908464cd821086e30c9c01a4257871a0e44573423b808624fa106c2e504d904760278083047604746e083c1208e02f483441ff91a218720e4cc3107222f220cacd070bbd050e850905521363c348538fe705ae18b40f48850823b08ec027811d0122020c356846f057a0c040a1859b07c6049489b80a70f1a1be430e87230c0613546c681c90b3e11f48dc81950086279c2d18f08832b00d4062820d032a07520e4c50b0392010c4f983a11385072601a81c90b76066423a41c988fa42a406281951ab1050e356846f057a0c0411d804f023a26b41f786010c3a1be41b88d8d0f1a07240e781d10b2a013c1f7802701220f344d680831ce6167c23e80c503fe05dc0a281430a261d7c12b901f21911d7e289875ea19332f43628cba88df08ec0278083004a11bc061829b006641a41f7446f84760094027808308de430e1f19069824a3c9a1d0d24b1212239c1c487d312ee161c1d085d29e4f047c1978321006911be71c82b50476013c08e83cd135a1ab41f7911f00660f0c14d80bf058a029c6c687010f1211bc8dc859f1ce739cc3b38de517663c664848ed59e320e4476a4f19978a1b145e14ed5985a1b146154e739bca470c61ed24b11ba0e241c688fd17623ed45d749779ce6319a1d0c73307120e8472584850d2e30f2237d1490b82048c1988de51ab2457c283851308de1e4c864446fa1a240e484590cd218641a4793846f0c5a09d406991908477013c08e86ad0bfe362c2ae89771b820f04148823b023e443a4cdc27b04ea3bb211dcdc10122013c0418a15133608ea37ac131066108ee253859b018a3c0c0cb84cf237a154a08ec6ad023a08ec15e86f30dea187438e86011ceb39d43c6423b8d5a0b8c11d829b08f200cc76380a707de1bc4477411d8d5a1dd42ff811d0c3a165478c411d8d5604742ff8ed5239b196c30e507d9e2241f413c90589dab04746df8ed4a39346bc3ca4ed58eea1aac08e85ff1daa166c3c686f10c393b5635585ff1daa18726c6c5991b1946de28c8c40a34f076c0ec820d22913b5608e86d1234e0a3c2ff86ab0eea1bc4379878d1daa46dc16151c78b3e08aa8dbc599010e1acc0488093135a07440e786211ede0f3401380c5065e0c7c0bb81450a26432276ac6ab023a1bcc76a82c2a35f0e341c48bab0b462ea276ac7750d560474378878d0b32142c36891a7051e021c35985ff0122073c0e48621079a3b5406281ff0b3e46bc6f2875e83ff15340a281fea1931d7c12b4d3b82460cc2689c3892555224e8648be88ecf1d9c6468c9d0a3233023b3cd3b0a3a146c6424765843a178a3afcba72385095e8d78257028346fc3ae88df10ee08e494a411da34e0a4414785ff0d561dd4310861d0282193c32e86e3016211ec18a82c301261d7c88f859b095604743c6876509a91d7e32e89ad0182443c1e183e31a1207440e5878d0ece1d7c3b284ff236e224c0be4d0986ce0cc22efcd090b52344a108d0431ce23bf20a0d1c70d56469c14785ff0c3a18843ba82110bbe194420f86e308f6050407c80ff0a0e1d4a0a0d1a7051e1aac2ff861d0eea188410885df238e05028e2c0d51457017451541418d5617fc30e86510c421dd48e28141020604146fec7530e51177e332911f0c76166c255811d0f1a1ca426a87a30bbe37f28dbc051236e0fba8e3c21102360c9c19751c58d561dd420f842302f605dc87b821d05861e8c0e7878c8423048c10851c3871a0e245da51bf97720dd61c88c208423469c043828f05221aac2ff86210c3a471436b821106ea1dd431d80930ca2266c01a91b7863e210241bcc6b090a310212bccb70b463302108c28f010e1aac3ba82c3062a02ac05680e70422095c0e943758d5617fc30e91a7010e0a3c1488621238a194436b868504fe1acc3ba8091012626b41e6832f0e4e0c641ba87a30f1a16542cd81c9039e0fbc01380c5106e167c8d7822b23670e345ec8485181546be1158bb3a366330241bc1ff028a20dc1c683891746121c5d948378a2646bc48491b7203e0e445df43758b3208743c681d503020dd42eb81fb02ee01840624375843a46e42f1850b0a7a14c41ba883722ee2e9e3ae838d11be0e2443b8ba504722ea241bc38d07122e9c7038ba886eb46bc3ae88df106e46fc3be8375045630942d48c22a37f46fc1c891c2a35f46bc669499b80863be41c4899aa38b1b8c33280bd12b1470e5dd8e07177947062cc8db681ff03f407f8728a2ff1ccc8bf42118f1a076c10887a2a37f30947038c229d2f166c74b84d49db307dc2e1421984323b628dec1f703a946ee8a481d2a373165422751b7a03e309a8d3c5ff0d56187435582bd0de6469a8d9c48519190cee11a833aa35f121c64651ad896a154a8d5c69d1c95) (ReplayFast.packedGroup 6 0x312850c5810d0d14be297876aa117162c87f507380a20fba834c14b06460caa808c53d12513e5e16f8e1c9d8f080c2c485d29d5f3e5c37d4bc98d2e1a746b84bb385860b0417f829a96f302fc06086e08ab315742ac864a92ef05241a84893864a2f2241bc0dd01311d7e311861d0c020fba30bc7510a090c068c687bc83ff126c26241958b1643720a0c74f0c8d04763af8892804b0474356819505860b047338301028207fc76380251df105062cd85990d5a065408e82c316f21bcc18086170cf633546c58595142a11dc2378331202225dc060906922020c7c0ab8eaf028220dc5d94141879a050281cc6972043161c3044fe78c061872763c6ad05820c047f3861d1d8e17fc66a4fe78d5a0b0404382c30c2e1be433d926d0f193e8e301867a86031ab416082c30c420c0430185ff053537d63a8913a99ab0b0416183010535076618f8df4832b076428581950d5a3e8c0988d9509aa1c7c6c68cd513e6010c4f4851513c93eee74380430a3627a27d1c1d912ee1ab47d18fbb0ece37941c688929f471ab47d18fbb9b1a1c848a94fa383b225dc3b3838917053e068ca85110a3a32027b9d02b1f020a9c8394d9780ee05da0eccd970d5a07643ce89771b1a1ddc7b986ad014e36327c7c1251279365e0ec86ad0eea36320ecc1d912ee365c66ac6ad032a04c44788cd51df30fac8614e7387c612a426c4d979df2010c1c68de512e1363e367855c974f0c7c0e441d992ee07646f281c896f33f9c81047ad8b16161c68f467b8d5a3e8a237c6ad0c42014480841d983b21ab4739861c83b311bc32681d912ee1ab48a987270e4a0c7c3108ba7079a1eb2237c1d912ee39cc356901f0866193480891010e4e0c7c6c7867a874302245bc41d98bfe1ab430e85ff0d5a06543ba878d0de2362c4bb875d07420474356862120220144880833103b2076c393871b10aa05c427f846f1f761e4c7c7446f91ce11bc6cb50118d5a40447b74fbba0723e2c157908a9eb70e341c48b369b2f2d7c5ae8b6516c21f3c5af858516c90e860ca8977023a1ab41d08e751f76029c3c686f91eb641ec8508d97014e39d481080310c0245248dc859f0b8626745d350a182460762823c0a9016a0c32810c61d0c461c9488083ee9f771ab47dd84491fcf180430e4fbb8d5a1be43c6877723e93b9e0cc91ac9ceb030c81043a1832a07fa1b6c2db05be15720ffc5ff0eea1ab40ff41cd85b60a4a0cac59b0b3206544bb83a0832b06544bb8ee6838b193438241958d5a1e242cc81c50af616542cd8e75039a0cbc1988de50e4e1c6c392817102ae188428283cd032907162cc8fbb1cea07140e689770b3616542bd87890d5a44ac0618f9d23ea1cac100833102e20db27ddc59b0b2a1e244bb90470bfe1ab47dd8d070c413b9e2cc8ee69ceb166c4bb811d0d5a3d6c7f38e750b3616641d0c76707420e346f2875e9ceb166473a8ee79bca3b9a73acde50b32166c2ca8ba7235e05048df8e7521ca0e442d18c26925b1ab4326892ca0f702fc8bd5069803a04848dd48c5945a2312823c5ff0d5a188430e86f31b1615741e082db088e4086058830c92ef086c7fa436d8c9a1bcc1b689769feb1e7c91a4c4f9a6610ec6a04b79878200d20cac75d11be21dc38086b31212065425f82390932313c1c88bea92ef2e345bc89769a0f0f047a8844686db1d7447387d30ba6168c3c99021208e3fd41b68e6c98af0d8c69d4b83970630e428e8c469707146c6834b798e561d7473688df10ee0de45bc8b7121da2e0a4bbcc5712ee433c6335047890a30da80fc44d0c0240461e086209fcf165435685ff1f7618841e0911f1ede111c0968fe69f773eec6c54fe7818246ea7ddc6ad0bfe2ddc7d1c01f00663dba38ec0ed0275083e18382c2823b04743cf871d0d5a166c098820f0f191c7608e871d03a2368a38ec6ad0f3e1e3438e86211b82029a794c67305113c661e3844699ab136439186208ebf335428f875e9dcf46cc5d94ed59e1a41ec13c90549da302b48bc4811a0223ca48468fd1102241aa4ffc4eb13fd3abe28585070a25267618f899c8cf72e9c2cf91b908663b5492588df22ca19ec5a48c2b185a17dc34c86768cf7492c46f9165072243bc5e2867b1671363e1c6838921de2ec46c78bae906f0e2441b4e75977a168c5df4adb95b63b7208ec11d1ce71c948a9411d8d5a04743104d758b2a46e42a984490332443a6acd1731f763452660c1970aa5327631689b2987b3d448fa475f97962f4428d8bd8823b1ab47ad811c85331d3c19287288393470c0e4411d823a0a74041804f05321d7a618c389174523461c88c1a8ebf1ab430e89c30bfe02ac05d80bd0dca3e8a18bc03900d50a6608e829d009e0c5c08e829d0d5a1d7c6e082990b321e7446887008533047414e82990ebf013c041875e853304746e08299110a30f46ac8cc1193a30c46668cd10e5e16141bc86c51ae935663b38d58987b0a6461e8de5238539c60f08df6987b37044428d590a16144c0918de5065e30f4393871b0b3e13fa6accdc1110a0f340918de5065e2e9c39387ad8b3e46e40a042999b820a6212bc2570f592e9e61e8f1882832e9c0a0421184223b9c738901487431d9c1c483a1236e31aa683c51f18650e8664e838918990476027811d062e0e825e4c7511d5d25764d3861c87430e84356811d009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fb42c48583195929d62c3858f14e935262c385811a9147ae04380891109479616091e381c2025a8f0c6931c951e063958780a3bf0e042c4868ca3bb0f6c4c051d98d36392a8ebc2bf00f1440e2b691029c2f1a6c70b4d819b02286a8e7c5ef0cd5284e06a89ae81eb03d450951c5935a05da8e1c6ab0c0a15728b1c74322c546f68268d670df931d62fb86b518e93d7613f8f5ca377090419451b7878e15a48a74daf9b5e35f2433c01f10cd0276026809ca3670c8419451af861e46b63588e78a3531ac430e4893912600d27cbc47b1f2d28a61ea858b0d4228a28cac47b08ee2b628c8c5cd0411461602b80d3058e30524fcc77713f1377e2d18ddea0c303b40f09060906f011c41b48458afe126c2f883db092610ec4224fd9932614747f24fa780a2134a466c4a11199363e3028d8e9eb33e9c7ec8f58a2f71bcc13051798b3613628b9c6cf15b13e9e0d88f589eab06c40d38f54978730ac1c88bc29bc711cc6f14fa5819201b27d0c2e305353e6e397858d0d193e567ca8f409ecb3d9479b4f999e8a3e6c0d48fa69f2b3e940d48f989ecb3e540d48fa090633cfc79b8f4108e608bc1dc840b10613d667b281a71eb13f660d58fd8a2d300ec035434384e209b41a19146a2bf03c409d513b81e2063a717ce2f052544b623b856d142943fe23b8a14a1e308fc31e826c878b0f141f850ef8eaa199a872c6390e51436e01b806aa1971ce439b8bcca123165c29e85eaa1131e642f5487381b221ca843c23f05c209aa416c00f002a20b283fc2df260a43c27d8c5db0c410d4e20f835293db1aa44f6433d8d5e0af200bc33d1f62016400b504d85ca09c2417c0d3105e01b2297c7990a5d3f7e3a491689fa70f0c01a811706553f0624c85112259364e18f8d929f6b04ac2a084d687931c8c2a98475079244127d8c33d03da04ea7a8c7770b2a0fda784c477088d3c16393871b0a053b8e0988db2923f232448f46438c0a190a759cf510da210f2749c445089d3a3e2a387649cdb0d5c8a04e6386f61a326d8c72b06f6163c6d84e5d86ae236a131c30704c538f6395858f06fe39b26c9c3591b250d5628883550eb938ce316909e9c3307cc0cd4dd980ae38ca512d14704dd0c0601c80ef034e03440c7830100d5288e0f784e10e39287e2388dd8943b11942718dd8943711ac1dd83fe852f03bc0ef818e848f0a5c14982470879281e2e581e51cad280e08084888fbf00e43ef413f83de04fa4fbc6851cc527b62ff855c921f164c48749e9867241524e7c38912cd128e07684a309e526ae02189e4930f018c0308e8e92ff166c0928fde92bf15046d9494781a20814904806a920b00642d285a314051da62d289e487a7161428d8c5e86a3018c03087250e2e0d421b4c3190c4d00664a38019144a3a4c1b489cf071a25fa1b4c3d300322894021836913d11b8671e8756828313ac00240199356010c4f483d30dc2196c50d86a10ed21e7c3578141143a0e7c0558019069a0f6c4fb878d041e166c04b47698282287402189e907a61b8432d8a1b0bde1cd44af86a31f611b860a08a1d0e6a285c4538141143a0f4c37087691436360c4af89050b3e08ac359898713573acc4e749878d5e1e7c18386fc8ed31b840a08a1d0e6a1d6446e88fd0ed224141cf80bd017217042568f05133a25fa482c04313d201846dc47698bfe3b8c86d8a1e8dc3050450e87350eb2237447e8877008627a41e980bd01760184503876914361b842ff8a1f0dca1b147da8fd309d6432a3b4c8a7028228743b48141143a17bc02189e900be10b424983db0a8227da3b4c5ef114e0f3424946e1940e369c1e683e513ee03d42c58a0c828305041e9435591be21dc5064141808627a432a8fc100c601843a781410e4a0d521e9c9ed120a0f4c05e80bb00c61b845128747130e191a370c6e112fe26ac51146e193da288c3708a1b120a0f4c359806300c23a4c18f874f028228941a8860506ae287c4e7876921c927b648283d30c7627b44bf83591cb927b65118905008627a432b8a2513571b8450d869b07a61acc39c875911ca1edc37682f3139e0d8c51183d30d661a6c3ac88e50f6e1bb4173806300be0842370c9050dc2194478446e1920a17f41e980bd017627b4370490587a602f405d86e2920717bc34d89011206241445387ff0f6e38621e9c3d300c601844d583911d1e25fa825c2ef0d3e404a7e0c97f1e0b0e444d543d39446273c17983d300c6191402189e90ca2286c34d8657144a404c35b8a1f21de18144bf874f0c951da602189e900c2017c2858e5b140e1cdc70a83cd08510f4e51189cf05e602ac05d8315143a412c826825907a628943328735080e1d6446e88fd00c2017c76186bd21123f0478281ed09d611c48e243d385e6412c03082550b3e1af4844907f1f8213ac3b483d2a09b287451189cf05e602ac05d831500c61af4826504b80c64244843862d209543be1c689cea1cb1a6c3ae82f31c19280626e80f51402143451250dd9c5e0a6a0dcc37f037137163cd8dc4862700fc18947b388ca1eca297c7490a5d363e3538d8e93031a544c04ee78b2a3b9a868c6b11fcd34e63a58d38a19f01648d44e7b80b239ea418c62d10620252864c1e10e3926be20b803d00d500163d984112226204c0098005135d3f2e3968fcaa18714d421750a98e5a1a3217fc30505fe) (ReplayFast.packedGroup 6 0x2047078f3b0cfa3a0c0f191da9c1f24e47074eb98dc63d2a741ce8303c230c47974e838cfa0174040846301b21fa443683bb23a210043128cfd01b23d144148e0f0dce1bac21189e31e96384605780b10dc519f616282c705920b3479c8f3721e23d2a236c2c908ca017406d847b08f23d1c7a1808108da3ccc0f291db23a219f43d4c40f1a5519f650d84eb09be3cbc0ae8f4488db0204232805d1b6e19f48e891db03de1ea212fcdb700ba3cec06d827b007601b43dd918b231e384479b82c9045e230c12f8f4b066611ec23c8f471e8611b450d81ef03d613747978def1e6138466db8f3b01b609ec01d806d0f8a1dfc3e188330f76462c70886251cd23d2c23d84791e8e3d0c50d84eb09be3cbc0ac8f449cd33cec13d80db059a1bac71c82f9053e3ce2708c46101b6479c7a184791e961bac150c2a109292076168819b251e20747984e0784820cba6f3d0f71e79378e1d38f3c8cfb286c3d484e30cf9371606a806c9b6f10442078ea30cfb05bc7a245a786823cf2150c41108e6203c8f3840305423d0c2d3867d1e8d3696393832e82db05b479e4da184ea3cd200ac62d08e647449088401002a0252695cf4519fb05cc79e48c381b60b5c13c88658822378a3d4c1551e5d19f623287a91186474420083b90cfa3cfa3d4c2cd0dd6036c23286cd0cd21ea420091d110de12542e38855077d1ea61db91048cfb43fc2b683bf83d23cc2150c00f059a1bac06d846500ba1f6c920877f0f0a4a9c24a82a10d9a18943168f371e6a37c417dce391e710a862c383bb07720efc00a800f01b6119402e8dab0d2e117c43287a90f221a2433e82a105f60ddc2664cf79e7a33d60ad815f1d46104c7a24cdd83c63372675c0d119bb055c7994cc18f263d1a618c15b1e79158e31d8562812302440ed4bc38812104478a4baf9972146c64a4a979eb239a2513ca2717820e446144a27871a0e245d6434397860e341a149e79eb62ce41c88b48920f2efc1c88c2692030c946d048c78b2a330233dc033048619ec1fa488783c2138c09e482988ca17442078494904b03b4867481da3d22092406c0d5083612548a6806a8f2b38e416046438e8e1b3c32147739bee39ec3b1c01307fd1cc6815905904ee3c422decd67210e363a0a0cffb20ae3efc8288eed08ce05022a1c2150bc514ee1c4836b871a2eaa13ec5850b1228e211bc38d1861065635387750f2e09f43b581950f1a27e42cb9108832b1e5c13e877306ca1e5c3ba86a70f1a15ec37d827d0ed61d243a582370d6606542c891c106d6320460f8a811906061c70341958f2e1a9c13e876b0e921d2c398871b046e1bec359859f22123d444fa8195128a0cbc0868529190a379c640452986fe0ddc5364195a52621dc0ca85290a760dae1c4836a8a7731fc741854286d72e8c1c68c1e84fb1a9c3ba88870d4e0dac46382370f2e1bec36786d10d66167c29b85c30b7627e413e452999ea1a84854427d8a161a9c3cb819504fa1cec3ca890110ee14ec66c8ce70a52283229dc73b0f2a240443b853b1b8a150e6408c871e9a31fa29dc73b0f2a241c3e989011d8e14ea13eccdd04fa0f6c67e453b8a763d4454e453b8a8614ec7a88a948a77126429d45439ea22a5a29dc87707b612fa294c3db19e90fce1be837f14910dae2a189f507d909f667b8ceb19ba161424c9171097d08de3cb86a70e0a20344f3823704f90d0e1c48bae84fb09f41b584111da509f63cb86a70e0a1bec1b5853b0da21dd40fe84fb144d08de3cb86a70df61b3c1b58411101a1c1429d8f9d046e0ce477a83431e2108de1b584111e221e5c35387050df61b3c1b5853b0ec61b447ce880d07e638742088ee503c203646d2846505ce0d0c77a82371db607ec294423785aa017403e826523b60fec27384ef242220a4133822f046e207413e45298a5216f2513c5c3110f17541fb480d86d620342088eb8901b1e5c353870506d614ec0b98409212d14ee40680e500ee012c204840f21710dae35387970df61b3c3688f9d144e2034791836b01aa15242a18537110e170c83281fd1f9a0b5419c88e3206914a629d85290b8516f669583ec87e7006c01691eb0b7a0fca1a1c775110e13241a14a278d4e1e5c38280e5144e278c85a4a27882a43140b9909e93cf03944f1c04b00ed27762b390fe910f1dd44fa888704e6007c01983f2910f1d2c3b6826d144e007c443476380861a9c4f389dd0a5e02f405c87751b6e1d8c2c88597118e17144f18e112175279e4ee852f1ee2010c4f285a913cd3dc64ee86a70eea16441fb49dd803209544ee8749090a1da24eec2550b3e006403080430ed2168c28484ad13cd256e2cc821d20752486490895a8e231cdc38848818112021c44049cb893214442604921924227744e58999050a3d5e0448083010e02140468f711eae10ec0c389b89ba31e746e8441d883a3e626ccc5391b31224629c89288abf10ec34b88910abd25be1b38fde92d325bc4b44fd58e5e44327cfc7770b221e327c9c71b0e4a19024fec9fd1f253d867b08fd503563e7a2dec0b7016618dc29d85290b7926fe14289bea003080c8004f6383563d8a7cace67208d382e7058f94a3f706a410351f9a3a21002825c6b7209547ce38d8328a3e31a5c2c7868ca3df324c2c48a82a3db3f944c04c45988a160c2bf8a6e988b29cc2c68c449fdb)) (q (ReplayFast.packedGroup 6 0x19c003840110ae4744389886f10423d242128f450bc6137c2d686c30a9e1f542768a091e62458428342659e7e3d041dc846500ba02242038067000e11dc1328f4b0fde3ccc1a3805f01ca3a046de8f371e7218b40f191f91de90d1e044847704ca3d2c7a08f3f000e36b4751842b103618943168f3705ba3a042ed8f3500a638e46b3826d1e7200bc0198f9920ca0d1c797481b88ca019c4d947ef9e82119479f8067000e05b40738ea31d02327479b426588ee3d0479f800705be3c8c21586f304ca379c79942658de6001c23b82df1e463a8c232806704ca18944d9426588ca017403382611e7201fc0f182d104c9025669580671e6e3d04117809510361dfc0b68f33106220a43758f3b12723d223f6c0d100d518be0f8841100ce11cc02e82d300fe30543f487db22261eec42d87ed0c5e18b479b8d671e6a0ccc01d806d20563cbc2758763027d18be03f82d308e6017403387db10b61fa43dd84110c5d1fb602e80670fb6216c3f487bb08221894317c62f101d1f56033805d02da24e47998f3f03ca10248ea439585ba0c4414e831508ee0d7c7a191e710a647a43ea8f3905a619cc428839505151f5616e829d08ee3d0c8f3885323d21f5411f82b7232a2eca3eace3904da3ce411687b185a63ca21afc6250f623cdc16e8d67062a0c443ca86b10cc20d7c79e47b18c4a18b46f48f4a899339ec1ff439b800e0b141668f231e75001e0038f4084cb476c90389ae80cf035406c806683bb0b5479b400b80d60024200400780163cdc1328f2f05aa07d479980d907363a8c2088465000e18b40ee8f4a800f086400341dd84ca3cbc0fa8f3301b207e4798807d03ba002c79b805b05aa07f47a3839b1d4610447a886e7018202fc31286e287370994797839b02ba13223c0c409114113261328f2f03ea3ccc0fe8f470b9a3d142f1840f09be0514673439b88ca099479781f91e6201f40ee800b1e6e016c0fa8f3301b20b548ed91d103fa3d1c06080bf080e3d4437384c91e8a137c2018e270c4a3ae2132c46500163cdc0ee82651e6603641cd84eb1e8e07ec7988dfb05aa0ce485d44c9884a3d221cdc2651e66119406c80051d460e6c695426588ca002c79b816d03e607dc7518f311e8e03542758264873711940058f3709c60e6c799816d03e63a8c79880d504c90e6e271840f08ca002c79b805b03ba03642e8839b0fde46c442d877f0f0620141ff8e271052148429188730416003c34e858b06fe476c16487808737002c79b8339110d0aa66188ea2843309dc79a41bf9e86067e342829a8307035c06980679e6605b4751400b8016169c264400b83063cbc0058066830733f40c140679e6607dc7a38067221a01a63c98f4a80cf3ccc0f98f3100ce030405f80b9016636ac11f8f351e720dcc10a821904262bb451a8ae70b120dfc0df87d50f621aec42482a9159a3b7c15d400b9d46019c068800b1e96443411f8f351e7200ec03487c31066067c44c400b9d4643c4005827180763cd2005c0671c0e03440ee827100d2002c71b427180ae019c0ee80d105b2466a121c4e31e81060e0b68f451e5e13241998f3300ce3d0427188870fce1fb48c6818304863d1c28385cb0a862c72121cf4109920ccc0b68f3300ce07ec6fd8243047e44344558f4a848707ec7988f3906e60e6c4578ae9040616dc576406784863cbc61880668487090c1384ded8fde216c2014271817e09c47ac8f41017e09ac00f80ad00ce01dc20382710c4a07747a584731e7a05cc7a284e30806215c889813b217237ea455c33302da3ccc06c8dec84870d6479e406783ba02fc75180671c7209c479a90f31e720ccc7698f4b00fe0b4c79782431e663b6c06a81f31bf6433a033cf490c7a3d2c0338f2f03fa3302033cf490c7a3d2c7a084731d4622ac0338f4703ee4312455cea3015a02fc8438f3504f63cec4558ea31e7a09ec79d83a7218b090c79940679e8213ac7a5862503ba0ccc09e87ef10b643142028067001e004c16c90cea21b02fc884cf5904d943ce79a827b11333d2444c8f3aa1e311cc7a050c589d6100a703c333099302fc703826a84873d2475180d103ba02fc02b8dad218a0ccc135908704e23cd400f80330486090479c86250c7e18f43948f411e9611cc77a89b3240e3cfc8b4840708263d1426483eea18b3d2475180d11e6a09ec79d88991e9637b47a04899818202b405f86f30c7a230436f8e39113137b60ee82d908e637b42758f4703f63cc46fd90bb80fa433a6f6ce7b1bda01fc0078f39080a189471c50b983f6330285ac33304d541962b48e05236d40d627181391e8a07840b88f32a0570b741388ed31e693f361dc80d908ca0174437877f23a210043128e391e7201fc16981e30fb51b3631286cc8f0b0e8c10546cd85c23ce403f82dd1e760b947a58059058a030c05f80db08d21bac3ed928f0f0a463436686730f263d0c7a385c50a9e15b47988dfb10d70dcc0c9426783da016419c800d23b64804908801104cd0036005800d10d53e6676d8f4101ce3ccc0728ea303c2015c06384111ee345a49038ef49eb707bc0f28f2f1e66055412f8ea29eb318f47a44f5188ce43ca7a6c0891e863d247078f409e47017c07280c49e2b078c16587e89deb01fc16891da9dcb055c79e4edb88ca3d02769c2771d073cf41a08f369c1f1ea406c805d08c6) (q (ReplayFast.packedGroup 6 0x97c7a08e0f1e85090e49c8f3f02da3ccc7a6826502e6090c7a08f45082a1374234806702da3ccc6188f2f03c2383c1dc84c9051a141a132c9391e7e05b47998f41068e383c7a382651e85090e49c8f3f18623cbc0b98f4504863d1420a816d1e661744234806718623cbc0f08ce70bc63d0470783b909920a367a184770735097e23c82df1e45094e0f084e3099102567a08f371e6a094c7a588c3012a3a8a129c2c905ce11e47a1847b1e8e1ea4040806708c211b4751803b04be37640f28f32847f0b9c7a584791e8611ec7a387a907760204116805d00ce11846d58253047e3cd479c82c7053e3d6c92091db099a4a9c8e88df107fe100433a84e909ca0dbc315427384f63cd2135c1bf1acd099e47c8f46837f3cf409bc33306820bec79741358076031c3f6806d1e6609ec0738f3a820b078c3c240eb85ca18f401540698d560b0a02ccf37067200564718f34801b0cfc79e400b80623d0400a8f3100161184238846b00d23d1a005c00d00163cca006c05900ce3d040b68db71d46003442d87c500dd00367a08db7026a3d2c0068f47020a11ec00a8f310062286c034c0691e85016609a8f4b00b23cdc0068f47004600a40058f3302da3e5c75182791e75002e09b81351e9606fc033810500163cbc42480eb1ce104d6082800b1e5e016479b8067109204d47a04137820a016479b8f4100163cbc4248067026e04d47a54137820a016479b800b1e5e212407582e31e7207b419c87a6826b18b4133410580ce3d040058f2f09c63d1426e80591e6e00347a380151e6203ac08281e1026e3ccc0b685d904e63a8c0c98f4b1e8618b41dd880f10ae444c81a8f3c820b002c79784dd00b23cdc19c810500163cbc42480eb219e00347a380151e62008c014800701023d0c23b856d1da20312082c00d1e8e00547988007018604140408f43021315b42e24105801604147974059821200347a382e11e720b947a5807f10920b7479d818300163cbc02c81ed0fb604d413580c301d6001c1c98df684d700547988f410a9e15b440c8f42821300547988109006200740118029005e36b4135826d053218e47a4427388f638aa0c9c477220504fe23b80698ada111a006c0671e8203ac0058f2f032604fc8d8800d1e6e07bc27580591092480477a8f3905c206fc0344193801a3cdc199800b1e5e07bc2cf80151e620424017826f04d6209c366400d80163cbc19c8f4103263d2c316800b1e5e07bc275884901d6019c00692008327064c79d800b1e5e07bc7a084eb109203ac16f80671bee06fe017807f010206fc79c419380163cbc0f78f4109d62124075818303263d2c6fb802f04e5064e0c1800b1e5e07bc7a084eb109218b46d0819284e701fc0408f391e86067e171819e832721644168404821711c44ff4015802a3cdc0058f2f03ce01f47a0884901d6019c2328339219d016e8f38f42802b00bc02d80150306155c79d40158302016c085802f002a064a085cf410016008c014802f000e118423984711e963d1c1728273018a0c9c08584b509623b4202dc0670c4a3d2431c863d00b63d047a584730327002c797807d03ce04160758849219d016e7a08f4b08e6002c79781e700fa016442480eb006200bc003833300b63cec0c1826b210e4a3c3ed80c31e72463442d83730326153c702914f1e860eec4da840507263d1a02dc2dd005e42d200ac33304dd002e7a0800b002a3d2c16f8f3b05ca3cdc082805b02023cc41718f3906e608d40c1833b00fa21240758f3d02b63a8c67a815700de3ccc3dd87c10f860e8c40f80f70fd21b2c41982fd04160a340c9846b119d041613c82a8802b041400580151e760b7479b805b02023cc419d807d109243c49478c311e7a33ac751410582023cc400580151e760b6c79c837305ba3cdc11a833b01862124075803123d2463414681930cd219cc2a7914f1e85005600a8f37005e040c0828dad1e923cf41a0826f0c7e439200acda121e2060c19d805b02023cc403e884923b63d0467b8014867704041df400b910e3cdc02d81011e6201f442480eb005e07a4005806711561fdc19d846108f611e43ed8f411e8e3d0c09a855b136a0eec1b9889908810cee0058105020636b419d85631e910cee45587f70016019c0808f3103d2221c79b80eb006200bc76d89af06763d0c457829b22163ce42a7886a8677002c4d78f4100ce0404798807d109207a44438f3700b6040c0828edb0fb604d41dd86e500b6001c6d686690882153c27e87290d060cea27ec4fd0b8926be005806702023cc403e884903d2221c79b805b00623b6c3ed813511561fdc075802f1e8e26bc7a1855b136a0dcc79c829b0cd211041dd8f40935f3cc422488af80b619a4342833b86763ce2455c06702023cc40f488871e6e016c03e88491db63052005c06700152266334829b1e71002e7a590f11e823cf44438f370c5a016c0808f3100fa21240f491db240e47440ad8cf500163a8a443c5a7005e09aa424c84905b23d2a3d4c4110f523a8a424c1dd058a00bc884483183ca3d4240dc6611e910bee0f6805900ce09c43f787bb240e462c8cf813900263d04232880f1dea189417d47ef80ce01ac2088f408fab11a416c91da8e273cf4276c1ed19ba3cba1a3cf41080e0d1c3168f371f9a109635e8820868f17340f282010b3e3d041dc8465080e) (ReplayFast.packedGroup 6 0x1c6c3b745b38bde0b3a2d3c6a91b8d158e89785578e36491a27ec515131913de28680ea89db0c7c39444e98f3e0bea268c4990e6e1b82002c465000913360f08206898718f482644b18962291c1bb8a4489630df41bc8a6a88db0e041bf8b64889f0e041bd8b5a887f066c0d081fb089d028e32d89f48143148444187eb231620141ff80a30142081a202c419140e48243f6440190e645bc42e43c581de1f7a0dfc285037d0efe3ce8363044e130a1d4c6af13f107ce6bb8192833b03ec0f9819c874f0c6419741dd8f1607741cdcdbb065d0e563ce82fa8727192c3598908870f344c5dd436f8d4a2e221afc551068f11e450a43418b66231a19fcfe50c290cee28d8e4a83af1abc0eb42fd86f6392a17dc7751b910be62a5874b0ee10bde369889a85c30f0c19742db92c6187a167c3db09250ade2fe865122350aa61ac88da854f0c7c43d42a1844a17a214fc37f06ee29ca13fc58d153109ce04484771c35016602c8f7b1ed60a7c7ba42718f0e0eba135cd2f0b4a351a133c1fb22b909960fd914884bf08342ae42439ef217dc7ed423f860e0eba11acbc3082e3c7a117c6a71b160f1421e4219894e1ccc6d984d90a160f348f641ed8a5636520eec3e307d61344793411b8646046c19741bf8d2642720c9c6b10c41062683583391fa1060e1c88c4682db1c6c6b941378a2203aa09ac6ab23860af4359862881d712641ed80a58b1612fa04ac01d0236212a036c133065d019e23381f10fd1016602c906f054e409202cc2af0546406a00ac78903b5003606c88d48017013c1d04007800e077400380a502da3a8c0df8014800f3b6c0038f2f001a031c0b68ea300b2002c00ac16d1d463cd401d800d000e3cbc0f680c700ae421c79c8ef5240e1fba005c00b002a3cda015c5d9032500560b681bf1d45002e199800d018e05b400a8ea2800f001c0a3800b00da3cda005cf4100ce462c006802b01ce3ccc00384dd018e05b4751800b082211947138a1b08063d2c7a186251e9245ec79c82cf1456079466e826680db019c8c5802b000e13740b68ea304d618947a08edb1c01019e015800702da3a8c6d680671e6e09ac3a6806d1e8a13dc8a3857300ce3a0a036c00d02da3a8c3dd841b026a3cd2033c7bb02da3a8c10c800d018e05b47518f41082201ba015c16d00560032003c00b000e052c19980671e6e0034063816d1d460b5400a40678016001c2d3814a80b7145428d8c8e80573b94074400d9e8200340158f37059205b475182790306001c4618095082211947a5805b1e72021c17180c500c23cbc0f6890b00ae46d202dc02b1e6e01fc232816d1d46104400682c904f2060c02b8713236900ae006818302da3a8c01582c505ca0b847a58f391e82104479a807f00ae00ec13d829f046201b43dd87c3103e20cc6f8927100b60bdc1c386b90fd100ae7a4800d02da3a8c7a0802b0c4a18f47a5806704e605b4751827104a1019e375846502da3a8c20881830f761f148c5877f054100ae7a0800d05ce05b475180071e6a00ec13d82510f8620cc734826d047e00aa02dc2c70485003679d800d1e8208bc003805b1e86019c79c80871b7a3a0479b80611e5e05b475181ed05aa2142033cf41045e05b4751805b1e8603ac0338f3681d709fc7a0822f02da3a8c02d8f4323ce214c363800d1e92001c2ed80eb1d0210fc7a5808505a619cc40c8f3110a206244dc4067859e1c4c428405b80b6003400380891d023cdc7a0822f05b63d2c16f80c500c23cbc03389f71e71019e232816d1d46019c02b8f3d09da0ce477a92110e05016e006800701123a0479b8f411e9205b475186f3056e3d2a006cf411e9236b412f878b026e016c11a8f4b05b63cdc2ed8795055218fc6d2800d0e51016e230822f02da3a8c1328f371bc63ccc06882db1e9611ec23c805b1e8e3d0c8e880811c450b6e0b68ea3056f0b5c10c816d1d46019c432405b82da3a8c23c805a84cb04dc183878b1e921e5431e82651e950aa684382c084cb3d240b68ea3072a3d1c3178f39037e421a09bc22f1e9223047a5816d1d4610440338e7508c2015c1328f371e6a3cf41d38f33026e078c8438f711e7109960b68ea305ae3cf41d38f3303c621447a184771981097e0618f491b5a09941888e750dee097a132c46101863d240b68ea300ae002c003829d04ca1bdc15b8f391e6a01fc1188f3d21ee3ccc0ed80d103c62072132c0c31e9236b43c686f9062a097e1d48f3c84a310446e242358de64692117c25f1e6e3d2411786f304c908be12f8f371e9208bc4608264845f3d04128840704be3cdc033829d0c4a3d240b68ea30c5a11941af8f4b1e8e08bc40d82351e7245ec7a18f3504ee00ec03687bb2316286c26f854b1e8908d67a3806702da3a8c02b807f059e08d40f886c1248219a4421422f880e0a740b68ea30c1e08ba128c25f1e6e0a743128f4902da3a8c331860f1e821044117cf3504ee08bc01d8dc504a20a3638a87c284cb3d2c3168f4084bf18947a48e391e72001c12f8f4b05ba00ac7a0816d1d4618bc7a3835f0dee09943ca8e7484cb39746b3425f8de623043ca86ab0d8105b60b68f4884870a7c17c416d9e82090c79d867d18623cbc0b68f3300ce34ac129c46503c2103c2718253001e1dca129c40f04a5090e0b68f331e9a097c7a582431e79097e0b68f33000e)))) (q (q (ReplayFast.packedGroup 6 0x9dc7fd80d10281066e7fb85cd2051008e05e80b900c6008c2e1832903361c9c2a9890520ae09dc814435d86ba009c73b801912d602f405c805f0b860d8c1cfcedd0b9a3c3a1aec0271cee0d7474080bd0172017c011816502e20cac0cd87270b86154c4828f0e86bb39dc01380f500be25ac1b18f0c81eb280407a431186c605d2013c061004e36e205dc0611d29009e013896b00c601841ae882d0c2d009e73b80bd017217042568e81004610fc01380bb12d60e7c1b183ab1bb902ee73b801912d6018c02f853506c63b54055851b133e0e444ba40ab937a2642013c96b017602ac3c383fd004e0c441b183ae804f02f401386ab08913a0e4b5839f00c601841ab882d133926f61c889bc9d0325ac1b189e89cef39dc73fc36312d539de2a38e7693d325ac030805f043627a273dc5491cef25ac030805f044e05f2738ca01141939a62c883949b53164c6d44e3788ca0ffa709c72709b11fae0308e131cb6167c3f54e278d561e326f6cd991bd9383e39a8e0e9c3701846dc859f1d89273e34b898e92d7273c1ac896a9c1f1a4c35a87a69c1b14541584e078e72263a702c58f1d1538062a08dfba26a37d63938d729bdb151c6f5482b8d4220aa6f5c05f085e196c8d04de98d3a3a2a6ecc58d1bb1379e35091ce8c2f018429a86169bc7150409581a2939f39dc4b5c96b071a273a6eec06100be14d40be49e9824605d24f2c1e5040d248e4f48fc489a32184086804300c2017c0be81230a1614c449189e50b1a13421aac58d06a9372e4a1891b128216344e54995a04e18b4816496b9b96265446d839112d537662888a0c84f709ec7794dcf825624f23f5c0630fd63c1a15cc12b0571372e1ac896b072226526ccc5971b31372639b873912f1371e1bc837b14a937161bc837b0722290a323c7250e361c84393864722ae3e4a0d1c05f034529261bc837b149136f621e855105c638ba19fc3d7067d24964928ecc9b772cdc1c08a568ed704ac6d1453f8cba0f9429f876b0f0e1e246e54db78b36136a6d7c0e302de278c26d4dad8d6a19da6c4c7170e3214fc6c44dab9fce09ba6d0c04900ed150e298854293fb36844fe4da5810a3a7a6d0cf610362069c7a94d9f887a2eca6cdc54d0ee7144c85244c9823a0e343b3400f8ee6003c2644d9580fa41126c8c56908ee3c626bfcded027511ce76885e2880711cc2014d6f8f1e18d2449c7510a0a396c38f8727112535b6396872f1a45351e3578e409a5f14e42cb84da912737d4449410b80fa042a695c05d08e6474a687c4350b3933f62508c9099bb0d6466e44b58eee1ca4259c4b5096533de10e859903a912ce2598034878f159c2b681d483b30f1c0ec4b1d8a22146c58e4cf586c60eb2678c46508d2118c8604ceb88f61712672c4690dd6125266ec31f069d17862f581f70bc131d639a8c7499ab08940744cc19a1e35946a1850d1a513276355860d05221572618c65d1fbd2f0e0438ddc907b01f441e4b9789c220ca33bc45908a219da5bbc58f0b162a52574c04b07e9140e256850295b342b471990588b63162c7b34443888616c254cc381169916c62c885b10921236605f80ad03ea236483d4a299452074a515c1a5117928a66f58886943f01fc16391da94131ac432d862321a225624ffc6a10d4a2e5a4fcc291049127de3288e7893bf11e422349b98db22b62338d0d1224117b621985ed0d6619c421e8c2c920302d4480483f907e26d61c4839114b126be8f7858d0b0a2a2216aceab19790b4616a82d1207d14062568dcf135214024c6c71b0a0924360c08d9092171c6c390872721b9240e86684551f1523e64868e190bc510fe21f847491df041c0d04129871230d208cc119025200d2421c1df10851e56350879485571cec15547cf8a1e1f3a180c1df0601101601e840484a7036412948e383c204f2414c0d910511cf639e8fa8919b160446648d580fe46121d4c6a71d650d863cf83a885f30d8417c478188ca1e02467c1331b49231e35691cc8c87194c32148c38192436a19ec307067922be01b8fa49157137c50f4297834e0a5a44dc5271b3d083e357820e833b07040ce48998d4e45ca443c1f922c121ee39a91aa82231cbc088466f8e5e19ba435c6a716ed21963578cd490b71a547e448598d5a3dba429c1251d2d21462cd8f02909733942d28cf09093037c56e433581be0cd2133c56d04cd210e06591fa9067079c8af43f1809e0f041f8482d8e32277a11ac235081e2f0a11ac235082a106c7894235846a42c2415c58707b6146c6d741ed825607b2413c5870d421a3240ec5411b35206e35788ee90333f9c136430b8f3e0c2c356865b0e0913ce10082b08947167c62f42b1a24a2632089c4990e6e146c2c2875707a6237c46e887710fe272c50684f3094601140f0811301b21f8415842218cae08823f7c4a712fd1f3e2c287ce8fd71acc11547db8e761af44818ec28f871cbc6bf47a98a7a44d23d3ce0d0eb11e562c58fb28f0b147487647718d7a1c562f791628e270dfc34347038a62141a370c51d14511b4e32b9008847f1e7c11f46cd8d26423a363c6c71ade1b146b846c78d6e1af46b646b98d2a1a8c5b542ab8bee0aaa33ec381011a163c41582b28ceb1cb43978cda8ce71a948ef463f8aa210f417186e28c7b39fc2f246398cb218be356861c8c530d6c46d45db8652) (q (ReplayFast.packedGroup 6 0x1a9433e48398b2217aa19cc339115a2a5231ec3cd004d0efe1ed8e1484ff241405dc2370ed602ea075c4a50b2e2884292863c8177212c05d8237121203ac41c8391187630cc13f858d0d423a2c1c083bf169520e654a8a9d14da20e42c586a11d160efc52440eb90960e4407548ad8672162466c40eb8176242411b884b115a1d7446f8c3b186616344808b4b077e03aa480c3811f9522b639c891a909708dc4848bd30ed6296c5e5858d122a19d241ccf91152919d63508e8a8c8b111421e456b9096168c2d48ce686231e742b5423ba10e191205dc0bb0ed608da10dc7a113a502ee482821b062208ec05d8675120208ec10d8311017619d428883910a1604745e685018b22140233ac50b18662e0c2888591186a14062d78500817719d441c875d11be02ec49a8ce1152a1a6c5bb8e628177336c54e80bb1f3520e661d8c33187e29b434d858d06e1086e11d85951072142c11b821b02460d8c0ed89ad02fd20e64568839120224d63998280915b22b411d490187222f2a456cc3b186622b42858511170630d4477c21d0b5e178a456cba310c31ce4140423b920a23bc484823b12020e4411b890911de22b44304901987630fc34d8e8a90c308ec4308739072230ec8ec8c3e91df242411b88ef12020dec54a8e8d13062a6a477c909122a1ce4477837b12372a541408a9c91df242448a87390eae237c43b8237186629b461b87d7021a06b41b1832b11de199c7f5491597460dec52d490998ae08da430c67517ae2f4c4308eee86230c44482cbd90722310244fc10d1b450c4611b924b11be227c18888ad072224064c18b82915b260c08e431186220e443ca8c32913f30ec41cc39117a508ee11d88391529224e73188de90c32f2c2bf8bce86232f2c1888bd6907316342c18cd68db31b5c36c80c4846f08dc41c8bb690a3166410e89b703aa26b44438176907308dc1c88c1e8acb0a142b2466b8e5a19aa2b2c43b0942061c41c856485631454158482d830e4382294c12b12f50d76294835d183d02f605e8c1f06fa2d2a2b5c59b0f52049429e821d0bca15ac0ea47eb8e6e263a3b4c0e10135006600c8bc28e2300646d246718032224a25ac0190969046600c81188c2f00645044607803224022e0c0190ce10b8600c82e083e700640f94273803209ca2d0c0190c0d077600c81dc85ef006417b400b8032002a14cc0190531156600c8d7685ff006417f455780323f4a279c01913850e8600c83a0878700641e144d180323be2259c0191e4d0c9600c832489470064428449f8032256224ec0191c39124e00c8c1288b30064584430380320c0a1fec019220d031600c80c4806b006401a43f380324362158c5a105610f4e1f98a8107022d721cfc6970e210d761bb837b15010d4609b8c80867316342c28a9a86231df41ed82810e121c2c45689fa8573162c1ed882b0e121c2c456849285031e546be427f9706310212ac6050ab108ee2bf827e82eb237c7c14141a24e336207ac02f22b503ae61d8c41174630e439c882a817b0de41bb8b5c81771a743508cfe817304ac26c40ab803212cc749803480c30064140405f859e3b2c0754055803204b44cd40238f3a1bea00cc96b004600641b28e7a8033008c00c896b0087152c2b140198086008c4b58365065209542cf80bb0ed20062011c02312d6018402f80b900aa05d400c89430e6e14543ab88df10ee02ac10d8311021a04946ed8940815702e40ba801900aa008c4a185150e6e1d5c46f8877015604340958dca815702e40ba801900aa008c4a18515028225ac1b1806100be05ec0218541127d015605c802312d60154113853104761fac6f689491c36253a02ac96b06c602f40118941003202e401180610a36161405580551bba36e410084a2815702ac07a427d89321f0a0d1c6b1123905d673b8054828325ac1b189e900321cac01189411286246c13e87370eae237c43b8e711276116473140f58e7224d2055c96b06ae02aa05cc02312a102ae1a88e8280c71c9c4c640558476008e01189f300aa02ac011896b044e3a1c73f84d080ab02ac011896b00c2017c00c805509ba28042a684fd1d0e237c2c2849910ee1304086836302f5015601189ab0156008c4b58043017200647dd896b06c61d6c47287ab11be21dc39c8e870b0a010c48a806100aa03d426084970e1a127c24e80630b3e0f4c484846901b20e5c1cc87d51bee47441ff8fc280c7010c03180610a121d344f7825b22c61e4c82b40f59d0e0434430820107a6167c05d832a817b14ac15c40b9930e25c2055c76b12d5008e4b58987015603d429a850b12d60d8c6f18e77003202e44cf896713461d6c46f88771bb604342d28022817302e407a85351cee006405e85c302ea16940a04175872225e20a0c0f5004605944b583631cee050400c402381ea02ac285896b06c6008c2bd8e770032018402f84f302e903d673b896b06c6378c0d180f500c236e44b585571cf9068e4b5898712d60d8c6f18e770032068c6f5848b1461068e4b583630346043402f806102fa08046f180230af639dc00c83391b72167c2e9889f11c21d6c6bc897486733724100806300c2426c82a8fc518be0ce427589788283017c0a0839e804739fc6f180228337384c1974027826235cc3939178804725ac1b1835d1cee009c74080228283018c030805f0336) (ReplayFast.packedGroup 6 0x43544938a16997f35f4493d031079a1fbc453888d1302249a10cc2191bf5249e4b8863d9972328c4938cae843315043aa8219190a18f40128487197d18f631e8cb884331d5410c88cd804a44a210cc7390eae237c446859b024a12146408c870b4a08644668c828c7b1ce431e8e1487cb0f940364e7ba2ce32921a4c7770b220d2273cc38315e139de1c18c489ce3162c2634e5387860ca25ccd04b148d09063288a39173209048a94acf95fa2bdc5678ae706f20cea5d1c651174538b68f88a6a9c3b0b0477b82c29c2732fc86f8e1315210aae12d82aa94030f8c1e146358bee096c1fd8634932324044c88a009c37196c01243098d5e02bc184890b92160af2707ce0f04960a045af4e138b120dc2707c28115ed37de7ae8e0e9bdb161c68d4b6d99fe263a349c6990d262db26f5c6c1214d378e4c791e10d322db2497c92f0d723e6c5454ddd92160cba19bc4990e720cda279ce670d62187439284f29a63161c7034a4b86fe0df452544f59a6230ca19bc5f708fa0fec31a833709e913ce88084f29b97399c08d86169b93163c8508a609b730dfc1bb8a5694870dfc1be8a429b4f2d845428ca10d32477a6d2c6a516ad01b608f81f303261c9403642b98a360ae26c4c79d0e01339606d8ce498eb1a4c63a4b4d81b22d32002c0d100091346268802696ef196c5bb4a398ca228e22a1c5b70a8535e632e8d889adb1cac6b6435f86be15726bbc72d0d0d35ce02b919a84871b14121433b8b0a0cea69ac64f1cf1206616e881897db035c78a400d83ca003233dc01f0cf5157e2c0855e969b07948c8485b8b16216a550ce6703b907ce73381f29533161c5f6495992b2146c28a8aa094df29bc1bd8a9894df29bc1bc8a4a927f24fc1c0837914f525361bd8a42927f2d5c1bd8a50926324c449f8d0a8e171df47ec870b12992ce659c8b5f06f2308259cc37d06ee2d32544ca5907022ce2236c46d151134c65b0838115090da62f8836897432e841bd8a589a332a241bd8c269a1724c461144d19cbe13421b4c49906d245b267fccfd16d60de46164cfd86fa0ddc5ab4ce996be0e045414ce799ce2dac1c08a8e99cf0df41bf8a5099c30a044a24cd799ae30b41bd8a8e99b70e345d24cd98eae237c453897299af0dfc1bb8a7a88eb10fc22480c11b9a11d21fac84100a20fd2265c7291082132c8394c5f944e1a8c4f346279c96381c86943df87be38b225dc72b0be2385425d862698872f9c1c18c4a9557346c2c48aaa97bb2f742c6857f14c12f765ee858314b930ee5458589197130e6532858317f130de5458583195d30d62c38c02923f1adc48f4c33991e3e6c5424bef94920e3454a4ab999fa323a536c58f0b022ae2448c58f14d90f7e1f383df02320fcc4484a358e561a1c4c787fd0e121cdc39c861117dd26ae4d58a3507022b32526ca4d14ee0e045a94a4d86f20dec5264c13982629dc1bf8c2894fb328c4e58c9494a730cc53e837914a530ce1bd838116b1307e561837f197d2af655e837f1971304e1bb837b15152fc62968bf0835f06bc22f4c098f42497a5f8c4ad17c716bc76b4b5597c62d545ef4be38a3614545ed4bd79812146c5f349498b1e25224e9c58b13a52f3e2c7858b155525262c589489707162c5c140a59a6202925e1cbe10a222fba5d1d0d1173317f47968a389707163c5564b7787ca43d25bac12b065d2d562888bec9553185c5538a79822e0cba480c90106fa0ddc5aa4a019402392a4cfcf651eaa3d8c7eb4951933e2542504ccb90b0a325239ac58b14f1168e39a8a0884d709ac2d18d34954f1c941908323093e369a53cc58f154d274e2c78aa8925f24bc4e98a8a949f29e4527837b16a929e61c0837914f12da65b38a4f06fa2a325b3c37f07022da2416cc050a362f8a24dc49b10592d2e6e6832a966f0de46134b1d8b162ee258ac5870b162f7a589cc070b0a2f92096c329066204b41e1405580aa0cba584c05507860caa54eca9d06fa0ddc59b4a9d97420de459c4a718b1e29c254ac58b1ebd257e095895e8d731ae47d78cc294e3161c5314a6d8b0e2b02524c58b0b1e29724c6c58b131928e63a68e529467163c5324a3197aa1a6459d4a098e6e1ce45f84a018d4a1a5c5cc49fb8062155a075c5af01d527ce664869916d127be2cb81ec93d31a9434b8b7481771d5405d49d387022d9a4e1c9c306ee0df45ac49c396da0de461747658b3e1d924dec38106fe2b3a2b2c31b0ac926ae1bd83791465268e28b851d1a15267e1bb837d16a526763cf83af0762084c181499b82ca05ac1d84703894a17f44ce4147828e1c0a4c8c5870b1634624c6c58f1471261e35882c292372c7448d49798a5a10ba3afc6230c3a1d7c3928051065d25d67c58ff30352403a12fce3904bd25c61f2903092d7310c28a8c4680b7016c65085111925259e5c6851b21d5256678d8aa481f303e4197492f86fa0dfc5264431925e20dc218495196ce0de4614490196d20de461544b1896224041bd83811691253e113903a88eb243c23b843f894e164c07dc43f01f611d24a4c5811545250e05691549283013c0ed493f86fe29c249dc777094e1ca214cc3f3053124d61e68a0c92372c4c28a8b14922b0df45a8490599d2144466d490186fe12c2456cfa709a915f689585ea856315f4158484b87122bca089c5a5022519c60a486708cfb))) (q (ReplayFast.packedGroup 6 0x13d419b8651152a10c44c78ce90a22272c0da8f8c866f1a4c19b8f9b101626f48b38b6688fb1ac44fb83370b1a17041e7cca91cf62be21d3ce671cd60ca41f083e907850dd65428a83152228dc25f85110ca246b4523830f05de42321b4c53d1b9e165c095806d125239cc467892109650cde64d8c9722ce2bda0c0c739079e06cc0d6830d1f021d5c46f8113066e3f8c1e68375030221dc6ec8351872229aa19bc7391f021d5c47287ab11be06bc1a8833716c21a6427a43378e721d5c46e887f11ca1eac1b4858d074e392c1e9833716d10e9e34c89f3066e2d721a8c7391f021d5c46f887706920d442368c8f194a1634260847d021a0e9a236c8e50f56237c43b873906d216346ec839f93960f34086896303250c36356879d0a8e196c4c88e41073e3e741868e29054220e476843cf835a1ab40d9853d025624a438f8dd0873f1ab43ce85470cb639047ce907b208e39d48958f2312950bd62cb853d05aa36bc2f541af946e0aac54641ad88da328c0d78c9502262a2c2c687390a221d5c46f8877139606cc395892f15fe06b46628c951946163443b89cb021e376402291650a2227544eb83cf073e1adc3668399072e16ac17a91870bf619da0d6ca8b069232bc44691f1035a43a2236c7390be21a543ac88df035e044c395846d065e0c64970849709e111b639c86950eb2237c0d7811308da13c66858c3288db1ce40d7810d02261d6446f8877152a272c2364497893211b634a8a95128a263a1a8d189157106be0d981130a7a04ac2cb84d509b6373c39c83cd092e1cac3ac8e1511be2a2c61b8caf111a1fec8f88697087606bc87042d58a7a24a40bf817b095608540a541b38366435408987390e561d5c46f88e511ba239c3d5887f05aa0d444d784f11b4e11b44c786990d26291c5af8b5d06aa0cdc1e68fe313e511b6674846d0f9e0f4a278c1130e7206cc86a875705aa0d444d788e50f5613c4498863523c232a231ad0f9194a0aac57c4627879a07ca278c2d502261ce40d98351135e273c4d790d50eae237c43b84f1065e1c944a28935032513c64d790d50eae237c43b810d139625121b4cc7f192e18d457b435182563f7434b8627096201b65508e6700da0cbc73983eb07850b5639c81b321aa0da43ab88df114e0b546408ca31326323a16ac11306d226bc39c81b321aa1d5c46e887f11be21dc1a886270d2a0b5464384f119290d4639c90d50eae0d4446f43698e7206cc0898219825625cc86a821906d125ce7f68da9079a385461d43698d2e189a10cc2191972121464342198eae237c453897306b906ce0d981130e721cac3ac88df11ca1eac1b4805b043229f46548da70d622be44fb8e7a94fb26bc39c875911ca1eac46f88770b82378c43b89af0b82202c245846c8b83399c2e0832f0e4a0c8c73e45c1821a049c08b89cb0b8108664d7873913221a5c10c49919cce2aa21b4c1b302261ce44af83e516ee3fb434982198962263a0d9c1130e721cac3ac88df0c7a016c4d7899123e21ce431e805b0eb2237c10c87390c7a016c4d789910eb2237c43b8369197229f40d985a51c190da64d7805b0e721d6446f88dd0e560da44a249918eb2237446f872b150a2a2c1b48a828c7b1d6446f888d0e5604ac2a0895f0c7a06161d38184897f28dc5489167151906162f888a725c2260424b818483030e4461141138e72044c0c084bf13221a5c2c5898e927b1ddc2cc80250d620cbc3c6809305c213cc71887270bae0f048dc433b8246166410e81db0a8e2cda0c0c73906761d6446e88df0b1606023d4ce7f192912fe0898599043a1ce43aa877d0eb2237c43b87a90e16264449e8f81004a048c0ed81d51bde26b40bb84bf190a32a45b0904b15f1321646f8877211602f225fc59902360cbc04981f30e4e1c8419083cd07423a4425f85d72372462259bc1771d0220da4c8c70b06e924f62cc8927843a151c09181db03aa37bc83b81771d0201cc04c470b8b320874092853d103a07546db8def07d641dc6cb43519f0221dc1a8870a8f531df439c875911be0cec0c088dc873f424c66241818226229c44681810e721cac1cf851123ba328a1cfc21906d2289a19dc1130e721d6446f88a7111a060464a8e7f0e721d6446f88a713020f342f88c8f1cb2166410e872b0a8e048c0ea8def02ee01cc197872706321c941e192e1094232441e5856d0bd106062cc821d0f52049429e893d092e07546db8181079a26048708cae8433249c65141138432016c19d81131926328439c875711be21dc8458c848227044c19d875511990cee089821900b60cec6498ca1073e1ce43ab88df10ee1df44e5810d1d02185e59b8b6486771ce410c8617067640e4647461782261ce410c805b0eae23943d581230c2e3a046be8e810efa1d5c46f8877141a12641e6832f05b60c64328847d13213a06733811b065e1c9473ec321093e064a30bcb3902361704049807307d2014a2e0c6b1138e156430b85c119362bdc3289167192d044e10c81131cf91c2e64a8ca32116321a1a8c877114e39fc38583509cff25cc63f4e7d8e72016c6498281197135f6611837916c1044e10c805b0e72044c6be8c9506771a5c19d4d7d8eae237c34a9021124d044e10c805b034a1df46be8c950226328a6bec7390eae237c39588dd124e0da41ba49278f2a323a10cc7390432) (q (ReplayFast.packedGroup 6 0x32642c582810a22329c1508ce707971d644708d768733014c0ab87390a7a373c4f78337030a0e621e3c739197a161c5b6439999ce263a184c51d035d055e1c6815700a61ce4547858f07321ac4184843119320f1c65385310a0232cc1e5869d199e264487c8c89199214747c187b9035d0f2e66b898e878f1ce41dfc51106eb36141ba43098732055c0298a8f0b1e1ce465e84311932146c3ab88df10ee09041978cd70e4a0c841e381930d3a333c1848add10c90e660ab8053151e163c66186a1151e1ce439583990eb10e6e45388770c221c34262439991be398c6164311870631b20abc38d02ae0c443aa81f300a60c4489b8c9902ae14c466183db0dc232240918cf71e9e33241df832f110e1c9c6da415780a6055c667848b19790c460298ca7062232f41cc870b193214442c5875d11be21dc1ba439980a6329c1888cbd0e72330c1b48c99072f1444140431180a6055c2458cce82af014c39c8755062244dc64c839702ae256c6618c890a3a0a021cbc73900a61d541889137193232f428d828119862644012431180a61d54653839702ae256c1888cc319323434430439780a632f44ed89d9034a161c39c85150eae239c3e988dd11fa169439e85d307320e5c234848d230509060868127022e189c26341af8fae08e408683cd0735044e2c683ce817b25b45a540538226014c12080bd054206bc5cd8739131e044c02980bd09620a86298821d0b32048c0bbc9b703aa20dc0bb88870a6223ba120c38d0226014c12082a113de2a5423e42a180a6044c05e84b104831e74298821d0b32048c4ad85e50b5e21420d7c9ef17dd02f61c680bc82af256c01240bd8226014c0d7875503e602f454a815708f907ce298812307a613cc8a98e810cca21443938be2835f055c05e847d04822a520abc0bd0226014c298873903e6055c0d78501128a0d7428e875711be21dc24382ba835f0f2c0f980530e720d243ac90f90ef6237c47291650f5606bc1bd8c25185610ec7bc4157879607cc3bd811300a6264486f8739074e1d6446e88fd0a621adc88b90130b3e0b9c15089870bc622c40ab8f05065d0f2e0f980bd0e72285c453894523ba304a0f9c11300a614c410e8e59024626dc049824102363a0417081f310a20f0447d42418226014c29883d3017a38fc46f88a70482326c8ee8cc4877f16bc74742bb9936322c3c28cb48483237447e8765222d06162c78581150d02f602989ef0225014e08980bd00a60614258824112ce3da470342418482147c5c68e070af607b2120c12b03da15ec7038f77113627a20c2c053017a044c89b83bf05760f2c0c282408577014c05e8113226e0efc39c82ba877f2ce428d861706ee2452029c38d077e014c7ee847d8e72273a1dfc053017a044c39c847d06fe1d6446f88e5114e1eac1df8497154a14748ee8a9b157a28f44c88ba3183e459c55f44978a36251223ec7550e720efc3b3875911be239445387ab08fa146c8ee8afd175e26445d18c1f22ce32ea23ec739128a0efe285812b1b3a0f342188e151825014e1c680bd022644dc09187550ece3a045d78739077e044c89b8739138e38541e6805287971a5c69842bb8eb20aec46f8697078d09061c18c46817b0e3405e41858d2e162c70340bd8e720f2c34b80bd1fba12c472540bd8d2e044c39c91370eae237c05e8e4b078e161c64940bd8e720f2c08991370d2e0614567875711ca1eac3aa847d1386459c4808241090e02f223ec0250d5a14d4120865b1202096c6d5906a87970f2c39c872b0eae237c23e83911c5911f61e58fdd030a044c3bd847d1a3212141ae447d8e721d5c47287ab13222e8c25f82fd15ce30ac8b38e128797044c0c287390eaa44dc091832f1d021c943ab819311be0f342368877079608e46568485190511b6091832f0e423a0435885950f1a00943d143cb9926121463f43c78e56162c34642bb99261a5c2c3898e830b044c39c81850d720aec65c858712a2392a15dc73905763f74258846c85771ce489b8e0f1309061639c82bb1fba11b415d811318261ce43ab88df19c214ac0c242bb82261ce489b82bb078e282423643c785761a54089913702461ce43ab8e4b23da237c2bd83cd114e23c402982810f510aee08987390576289a029c535024634ec8a980530e4e1c6c39283c705c10aee3ab88df114e1dec09185f10c220f3469d91530e4e1c6c3928cd9121214d41e3805305c2021c04180a9016a22a415d4053812601cc02943c78a0a13fc1e58157078e4c3a236c6971c950cee10e8123136e07546f7833b23890cde10e8599024626dc19b81d4886304ac03643d38692048c4ad8850830b1cac0958184873f009408d832f012624f427985590e360c846fc8665017e2de47db4375873e28321b4c53d1bf50cde41b919285eb39cc0cd83eb0965044e1c6811285ab1a5c71e41b981aa01aa0d9cec7121a06e20d6c9a3120906062cb853d05aa136c21182f482271ce408981b3035a06041b4875911be21dc19b83750d2613d4218846d1f36422c1e9446d99362d7c8258af688632a445cc8a36879f15fc5434375866e3e0439c87590d620dd41e785fd0c420f34218858d06aa32a449891e08863326c2438c7e879f23943d5846d079d0dd639c875911be21dc5428a8321162a0219bc7390eb223943d588df10ee151c1ba847d0d26) (ReplayFast.packedGroup 6 0x31cc3e1428186c60cc43cd899a83e71cbc34487a507b218443868e4c8303334466781f30a1606041b386d319921b0475d8281197a0a84653850d0b4a3264855895f0b750a8665e8c3119862c042e487da85030d9c3cc85da84830f6c1cd418183e632241b38181197a146464c812b066106061b3850b0f3234e40de911d194e143c64c812b030107ce0f983670a961b4c12041f383e61e641b385490ede1d1c120cebb1bd507ce6448ccf091e32f20d9c7770b2a3a420d7c5870b02163c55a41578b1e160453941258b1e29da036ca830b063242029c05300da0474533858f02ae014c092806d178a0474533837f0e66492c4c788df0d221a9434e887716863064218834913222f945fe830917a9055e029806d181a2f1408e8a6706fe163c33a412580a601b45e2811d14ce301c2c48125035e2d0c0ab8be50a361a9471e4157825606cc0ab8bf28367226c2428bd4835f10c45f2851b0eba10c45f2898b11be21dc120848b090a0cbc60c8aa717a9055e1018515056213f45fe88df11ce164c25387f10fa606cc242810d103a2f52092c05300da2f1408e8c0d180e1a84533858906fe3a2a08ec11d00da014c09285810b162ff47c78be4824b01b4029811d0eaa04940d78157181906be0368053178a1a84399898f06ee2ec2092c06d00a604742cc8bf3024a06bc5f285110eba237c43b908b124e2f52092c06d00a62fcc08e8733181a0e5c1b48be4823b014c036811d1832122c603411d80a601b4603811d226e2f943aa82b9181a0094029806d023a44dc5f28c070572303458981231d020f1c5a186a51d150476029806d180e161c036805317e604745ea8485180d0476029806d023a38045f2411d80a601b460385150e6e1d5c46f8877141a0f3415c8c0d02231ab432d862280db07cc029806d0222049408e875502ae29220f9c0530d2e07cc399837483e701b4088811d0eaa055e0f982a08223055c0928053149204420abc1110b1604442bd811d00da0cec285821d0a8e048c0ed81d50eaa39641cf8157024a014c5dc8be705e22cf20abc111024a047403680530eaa0c340128a4882230f3c092811d00a6055c1888111168a3a2a088c05300da047409283cf02ae0c34188869705aa04445dd8a5f179a147471e41578d621a5c1408157077e297c1bf8e3d131e14742d189f721950efe39b83be82af41c40ab428197b60a043f543758432263a0abc15706ea2eea16acbb917b629745e5851705a90f3e08e806d00a61d5410e859902460cec0ea81db1cb2142c2a38025073e2d1454e837085e30bc43664125823a01b402981af024a373c34b8e8b0797163c2c08a60835f44dc385411d80a601b408e81af1492014c036811d035e0f2c2c58be08797048c0368053023a06bc58e87330eb22374197831909760e245d241af8af61de43be872b0a7a373c09584db079a0da461c89810ffa37220cdc58f14b1055e5dc8511177504760ab806d00a606bc0cd86970a6204745e0837f06fa29945a083d3181e2b8435b82f3202506be0ab80530d2e06bc1b8898f146a2f0c39b83db17b506be02981af17820ddc5d641af82ae014c08ec7331c2a0f6c08e415780da014c29e85970256136c1e689ef0d2e28d41b48218823b2ee41bb8ba480db014c0ab806d162a1344538406d833601b40ab80530eaa06bc5aa811d078e0c44358899117462f5c4168df718e90f1e54e81231d0106be3ae8053035e2efc1bb8baa835f014c0d7821885032ee41bf8a5c835f237c43b806d02ae014c3aa8a9d0d620a041bb8ba5035e11b45d4428182ae014c54e81230eaa3a04466406d8336055c029806d024b10c4188406d80a604940368a9c82af014c0ab8b1514e244dc0928a990e6e0a046d98da90a160f348f68c348503161c80542199b722e820abc6971d16055c029821905010c465218a8885030a041bf8a6314ca0ae452e4281977e2f0415c8bb88433055c029812b043214ac6ce8db9079a2f043998e148433014c6dc90710c7a08620abc15703371a5c745415780a6055c1bb819b174a2eac15c8bac8337048c2cd819b079a014c3998e011c2a300c2428bd282af2f045df82b9177244dc5dd90710a2a32fc8f683d7176d014e18881570502014c1e38bcf1b9e29b21e3c12307220f1c2c58c48878f2884385415780a60f1c448815687332aac2c2858d1581055e0ab8053078e339c1cc83c700a6055c5b586a5079d0f1e0298281062213441e3431182ae014c67f83110733381c1c18da48623055c0298cff0e722dac352898e8503055c02983110732339c1408ac7079616342c18d211b9e35421e5cf771c0d0a060ab805307320c4439c82810eb2237c4538f7708fa15ec1e584971cee163441f4497825614f426d83cd0aee39e223ec05302ae0e641e7cce71c0d0f2e528858d0b062df46e78b848733014c1c88c6d05021ce43ac88df02460c4410e8391136e022c3f9815700a60f3a188c73905021d6447487d902ae014c1888399158e2e4c6af820324de2cba1ccc3cb07320e0c53d858918cd0f2e351838316ad0e66673873907950c4614080530622055c029839905010f3e5ab895515e10e6667e87391eee0e644c783c78b1637b21cccf7719fa1ce43ac88df0fe61bd47038d49094e214c0458e79072225545ab428180a6330c0ab86b900a6055c39c83c70732))))) (q (q (q (ReplayFast.packedGroup 6 0xbfe36080610d0619fc05a82fe8aaf182c1d844b5804200cc04489b1096a47da1c3c3870722344c611451f881e106c792451786fe295228ac9ff0a3a0efe35083be89fb1a843528b7289eb2fbc0e484bb046e12fc3998ea689e3479415e43bf8d4a2dea089c3bf1a2a160c557406d822601b20bac1c9068642a40ba44bf8392147425dd1bf0712336a24bc9bf12c90bc624382f0889f169c35483a11b79112e5258ce88873154c21a878b1f5a11221e9c38106fa2a4a1e7c0610d9e37f21dac72d0c250ec6353886b087908be1d0886b045d0c160f78fe885ff182c19c910f0dc5093e34e86a10d4a2e5211ecc7d0722307207dc363092e03ea0e6c73f04b6090a07dcc5713060d8c11e80fa81ff371c2278a7e81f703fc6c980fa81ff03ec89880fe828b12ec28440ff876a03fc1d8876b0cca0d8c27a82ff03460f3c21c40ff9b460d8c1948647076a03ec1b183b10ed61d341e983290e4e112c09391e3064217f407f864b097e13f48398619074200b40e6829d060a2ecc36c81450a1214142cf850b09e22b6c1278ea908aa3c2a0e6c2df20da073445144fda02e39821e9c76b0762199c13f83ed07a513d61948731064215ca1dac363076a0cc221ccf69160e2c44585851b087113c61c982f0876b0ec4278866506c603ec19487270e36289483e82ff123a1e1c25f83b485ff0bfc13f44f186c60ca439380fb0e9a0eb425fc165029a141225dc15309fd0ec607d91311cba12fc27e879f06c60ec43b580fb09e216e425d44f189e20cac393871b131113c60a681650a0d12fe27e8363060e01e44ce44bb8b3a19b46bd827f07da1bdc492448f865e1c948d4447da0e60cba225c2dd13750c0e2db85b506050ac61588916875f1d0c12d83ae878f0f1c599443996222c3458789ab10f50ebe21d8242873f105c208908085eb077417a42ff890a121c59540fb98ae03ea178cd05091633ea07dc76b01f508ee367823b1b1d095636782548313062440842b193fa09dc4cf428d8e4e12a408c832e8447421c26189ec84270ebc77641819c920ac20a1c5a70742221207dc39f01f61e7c1b1814303020ec20a1c363028603ec3cf82fb0d4e39749238da30e4a0c8c190812723ae155c1468223044e084c17b843d088a1672146c79f0d4e38941da86f3039a0ce207dc36305aa123c16a8da3024e491c19083230286199c33291eb0d52169c1d08d8b13721b5c07d82230426031207dc1430eea491c38d872705aa199c354872506c60c846d181270646169c1d08dbd0cca362c36b91eb19ea478c17f82f102fa260c71d81fd0a2603ec146856b12050a3684d84111e19093e06883af0a2a10e4146824e875f104482843719e2e102479043398aba112c044806083770d948f981ba84f709ec7448eeb04f2408a13dd04904f640620a1c363092e050a0c0c36306520dc438d87cb097d050e0c0814306720dc61b1879f06561c6c3e584f086730d8c0a184f50446059410989570975050e1b1849706c606043cf83af06c6060472e91d70662049c19483210aae0c8c390847d060e1bdc37985731af638ec1b8817d1306386419c8513046a0f040a1437186c60dc419845158822409a27ec363126d13c68a089830762153410984f08673053411381650a260ce41a5892317b22cec52d8bd1179a28c41c0860889eb3fd40c044b38196460223ec36303021e7c198899b0ac50e661b1823e86eb116c7b6437183021e7c4cd433b9b420cc2186c47d1d69060619d84b30302260c1cc830d067624fc6d1810d17360dc45658d411a4e12641ba44f1a0d205ea0c0c33b073a1d540c044b386c60bc42b189830966199c6cd44b3a48e0c8438d872106c612cc73543d386c60f4a259c6b10965136e46f887711c2131c537868689672ecc0278add23c623ac057890a86770cec1cfc363092d0cee19d839f096512fe11381650ee512ce1b18755091f260c6cd439f86761d5424782270a2643bc1b18331021a3da4427839f04e2261c7308b9b079a1ccc72587571d3a29ba1cfc48f06761d54877866506c60cc4111812706520c84392871b11b615cc1cf88c10c95123e1b1833b09660d8c3aa854d075a0ec43c3848e8977089c3b944b38f420ec224bc3310092058403b80e519e9123e198812706520c8446d894b091e02b404b8bb2891f05f446c894a88fb105c208905c800f00e401b800688db3bfc2048f00881b034410543d39e22105c84b4309861227c21e7cf110822427a1e3c43b16510ac615890948677260c19d439fa3c60d8c73586b1073e439c7d082c0850b0a145bf43bf8b1a15fc55d439f86c639ac358830507de0f0456e90e71b3d0cee1b182d50a261534188833b19de33ec35b85a5214e428c5bc847b0b850cee24383119a0a12146b243099d323b020c0c18106120c4419d83bf073d0c463b5833b077e349c6a0850d06210efe285856286770cec021839f9b260d2219dc0431a821dac0218d2709322b2c1b1833b074e2f245ce838106ea043419843758ed6349c2c687c28677010c1b18d6906ea0cec5654375821a45041a4c8d118f50cee3b58d27093231ec2c6837b0f850c2618481808623260c6b1430d861a33b466f850d19f10c361868ea10a1e34da186ce851a350c2616a89831a0635c42478d6285e30b544c1854c85ab0a042b142b19e1a103484d42a18932) (q (ReplayFast.packedGroup 6 0x3b5c4e941258e662934092898f02ea0e443528b40828726ac0a1876b1319061e2c78a44824b04941c88a3282eb1a945a941438e66263c350824e8187016c07f80c302ea050c6e28e8b072229220a1c0fb030e050c5cd41758e661d6447287ab11be016c07f80c303ba05d43958187035a06fc3468683127e0aac52741dd81f611d492341bf81f63da4622852d0a0106b634b8da4830f03ec2d383e107d20f0c9234175931a26ac07d8e8b0c4e050e553924681ff12c44f3883f0d4a3812061c12b03ba07b205cc6a704a9016e061805b0172072407f8d6d13fe16c434787c90286368c4c1810d0a2a0e445fa8be909ee302a0a1c5b118e2313462a83db0932227c26240f58b22154a05cc76b01e9016e06180ff00b60c8c1908725017216c407a80fb1b460d8c4c18475093e2a9c08685a70c42164c1a986c7047a06fc3c38679123e09f207ac0c3039102e602d87250e4e16ac310878b0171030e0ba83b1030e368c02d810d035a1ccc38d814301ea091c061418793063da20a1c0fb0e66050c061857b1ed21cd44a781868187492c46f80c31d15050e92588df10ee1de41df81431f821c3435284c507b62e021d8c1ad02ea317c2588bef1d150a4e35386cf0caa008a127c6a515a505d60d6805b0e4e1dac095901102e9091e3488255049d05d62588c5f02ea3a2a0d6c05b06460c8439281ad048e03ec1b18475093e2a9c2d386211736136c3c38dd2848f016c0d680530b4e0f341aa41ad8a221dac02941878eb223943d58187131e274c4c68a490ee22e0a0c3c6831356293c3b88a5282eb29c41c88a7480b729e402d41438eb23f0446f86a5114e0b3c5c0405b80b6491c0e4405b96ea0cbc02d9247024e16845f7924700a604340938143030e05d40c4c655047505d63998175077e13f433b41878962093c745417589623a2a0a1c7750b4e1aa44fa89f70446439c2658143074218ec4dc824681eb1d6446f8f77131e030e5378241149901864f68d8b0526030c50a405ba48e0cbc3a980f500c2016c258817480b7491c02d4163a082407413b8efa80b718d43a980f5065e01843bb85ff0b4e1ca426583290146169c4fa841f0d5217fc0b1805b11f217a4221818680c31ddc099893b00c210fa0c3c5690c7d03d6923847f065e1d4c5ba80f5024e062402985171eee061c8ce41898eea01841d840f5865e1d4c330830f0c6a1dd41fa812700c21ca407a826f0652093c258815102c605ac0b38949031210b40e4860b035911fe923832f0ea604ac31a877508fd061e6ac8565030e160a1d8c729096e03d44d883b08e131a74344435f85220d7a23fc6a90bfe11fa1e4c78907911c1e21d8c60885f058421746f78d5a196c72046e3815a4212284c15f0a111b362408ef104ea3c0235cc6050c951ad608b812700691a66668843b196d02562ca819901291a5619091528cf34594346872f0e0e349c1428678804f38d401346938916346a0d1c3a70cca068a17ec6891ed2392c17e8589155a0ae4564468998d231bc15c8c4a8d0736ec1bc894c8cff3084613882b1851191612d8c5a8b03163c2c08aba8be319448d6458998d20dec561449b98a20dec55844758ca2191a1dac24b07690c6e18386af01f60c2c32d898715ba188a0c3c31b176a29a4600818721c6477218dc58909360c6c23a449b87b617c463b8c5518c2096c324885b108a229426f8d6e86370c6c39785f7100e223c1c68cb709362a4a30bd1b304dd11d623a8ccc8b470f6c6f345898b122fd43a08c168b131d0c3a28d3e89b73da42d18da3021a136a288d1eb0b56169a1a9c645164109f66a08d630a1a349a0dfc593037e350413e8d26837f164c2c48353037e185c69244db8e56136c288895911261d6226dc72b0eae237c8b2898f14a6293c49f84db0bee36b233bc75711be21dc4e586a50f2a2e02322c63d04fa2c62313c69d0d4a2b522c1c0531836189c668435389162e420dfc2ef0d6a1bb446488cb22ca1ffc0df91671769016e31a81c913ea1994111830f0b461d6446f88e10b060d4c02d89588b071cac7b484b10c7a160c3228e4a8acb03fc2b246458d3a2cac3398ad48acb159456b463d92362cb4590850d163118d602981c88b0728fc2458a3c86a7169c1a9842304f5016e3958f6900b6330434e87128acb2ca4520858316522ccc5208b2115ca159457a4627870631ea2c9c6a50d3a2e7a236d1a70b26448a1cfc39f08d911fe23f86208c333ef426246178d3e1cbc345879104fa34fc62a81bf1a81184e6888d2507f6338a28acd3d1a46376c6b0447598ee0e0c60b443f88ea26c421f43e3852213c2052c2bb014a310a128c03b04a104661f1811888ff210423f44fd8a2a13f219cc339010e018432280348c2311ec31f460b8e561a1c4c787fd0e12435c1ed86108a37146c34d86a316b1146e5a9869f18dd14464b585110a3631422c9c04f0b2518266138585184114ee29d89068b8328b46c4451780a617021e9c3d30a2e2dba2fdcd030d8a340228bc3d30a2d0926681843b19e5050e2ff82490285174e0e388b086ab20fc25d838706aa07222e0ccc7071a30422abc0330aad05d65138c5f17de05d217fc60d05fd16e62ef894a8b570fac50042ff80c20bfc04383388b27469c04c80ad22911626694827d1a8515fe69386c51a490a166938285189915ae34e86a11ad5) (ReplayFast.packedGroup 6 0x1cb46ea42178d5640c43f7897f07ce1c8c1af83f2842b1dd4713412f812604ba0ecc77503b22262107c0bf01821b920f6c6110879060e0c18bde83d71654773808483bb07741828fb883bb079c0f58fc683671a8c1da419b87222bca075c3d901d506261c683ca828b0b9c0d940178552005c02d8055144d04d60a28e1c80d316a4034410f87b6131200bc2a90336016c00b837f107d005e02d819b021e066c02d80530432077400b894509621ce43ac88e50f6e1eac3bd8055133206246178771185604d4148828d03da0f7c2458c2683db121c05d418980b6066c029821903ba005c4a284b10d561dd46e88c27090a0d740f68189185507b639c875911ca12141ae899909621eac7a78715079a1acc64e828d1f69005e39c875911be229c3be877b00a60f6c370839705720b3c1a6861507360d7468c85f30bea093400b810f86f626d200bc70f09621aac39c875911ba20d446f87fb0efa1dec5358997185606d4087829308be005c61785ed04ea1e9a0eeca3706f62b9a0cdc6750b1e066c1c6838914ad066e02d819b0cea163c1a8419b8d42016c0cd8e8a83b71dac58b408d811a10ec7c441bf821a0e6a0d1cd790a7d055e9178e2e815703644184085810a02aa093c1e71b29045e39d824280d312842af405b98ae068c034805502ae24ac92588df00b61dac1b18da3248e043419089831ed23a2c08b827105ce049c89c82410d25049e7b4872b0d12162473182b91559045e0a28bb280d3068c62b81170d66260c02d81571cba1ccc02a876b0d4201a417387a70d120bf41c88bd680d3368c1b18069109e0eb208bcc570eaa015402d815703b6327472e8573193a1aac07d8da3248e06fc08b81270e361c946cf83a10c96198421381690855076e02d8c9d0d56055c72e80550eaa01a415e9087037f03ec92388bd0e361c94191843d0016192c330842a83670d8c10d415780b6055c74d820f067a0b8c131884f1bb9055e02d81bf0eea1e7c40d8157067a0a4415f828d06c203ec107828f036613a42bd83070d5e492c46e88fd11ca1eac46f84070e661cac3508e8b11fe1acc367822b04c6213c19784d70632149c13585ef069a18c431992e107a211c4272849b07fe377c8e8848d140a388a0dfc3070f3e1abc380820f067a0a3c0d984e90d661b44342822b0b3e098c06f884f0e220cbc39381cf1a1d06ce74d86d104c6085c22c41ad860e351a0d1ce5d0ed6260c02d8c57035a01540d981a3037e36c41c88a64837f01542458c6283671c2434e8391181d06b6183833d041e421c45e805503660e440d68ae08367015457781ad86c608420d1cac91b6231ba0c9c7750d56317202dce5d00b501d603a8cd4810b0214044849080b701e43aa8da30246016a0c3c84908e62b720bfc149069d04860908940828b01340a2417b89021b34774412f8b36007409791a682af1e7c183820f10920eca0a8c65121f5050e3d088ff0bd6178411482f6823b0e1c11b83fb0685046e10a822505ed02963ce836d0af901860bf817b03ea052a02ac06101fe030c6f280611cce030c02a81930eaa046c2688695093e05d4061875500c2399c02a814322a613cc08d81930d2a127c332871b023a088c26887330eba237c46e887711fa02943d181b30c961acc11b848723920aea052c75d11be21dc1e680a5021a39c425d40a58b321d7446f88770eaa047408d8e670d2a127c3908727079a1ac410e8157012237046c586d9046e121c1a085430149046636c83388187046418f80611cce1c940c985ab01862a9c07d83cd02a204343aa84f482a3018408c87210186399c55387252352064c2d5831f01f6014c0c38e910eaa0f34393871b066205442ce81a3035a13fc1aa41ad82be0fe20d1c59f0ace068a0c3c6b10de21be46c58dc10585054603080c302320c7c7338aa70e4a064c07d80530b561c9c38d839502a2061c27f859f13ba068e11586b31b15061e1e6875506a905461e687550a620d5208cc06101860cbc0d18329030e0184061832f0652399c3aa87750bfe169c0518119099611bc028911f0e32362c154815102d61acc1e791c70a0d068e07d820f061622c20c3c35900a5051627888b1015e0a6a08cc5a700a21ac473383e30231030e0308e670186064c39286010c061ad419740c380c2030c07fc0fb06c60e9a061c0610552014c4fa85ff01861944218875502ea03fc03091a9018610c43aa83cd00a6088c0c387270e360e4c2cf814506a9061e3ba811700a246a473389f90d6a0e84420863b1b1503fe03091a901861944218875512f603fc0bac4bf046d03fe4bd80612352014c1118331065e1c6c39380c308620f343aa839306aa167c28484fe818701848d486b11cce1d5433281a307d20f841ac82e109e21ad4148805280c31d5407f8de5024634ec1b180c3065e014c34a80550e4e1c8438d83230b4e27d4354849f0286113c6de8665009e055c2ca80610dae28520abc78d03b608743d14143918e009202ac7250c02180c02a40ff855203fa092c79d1f3d047e08f855881ff030c3aa805a81d7147411c40c3a3d601e4029405b80b6030c07f814301f604940758dc52496237c453876b14de055c15c898316a1055e1ed857681d7049492588df114e1ccc350898f02ae0e441e58a4914e21e84075415782ae29d40c384ad0b5e1e8429680eb1b06))) (q (ReplayFast.packedGroup 6 0x413c22a9053078243fc09f854f1fc206a40ef8209052e063c7d580f107c50826232805d0ba21fe43fb80f70efe3054400882905d608221f8c4e307c7053c7df439b81ba0dd2066c3e31eda0334189c45b209d0336066842106264142066c0a901620024057905107c606447fd849d019a481c12840cd80120f8c7b6845520a6116c82783c1027e3f8485e8d91015202c4057905103223fec24e904308ca01747158e4509f213ec3948fbf0d02079c066905a83233db477683b507360fac3fa880511861eec22d904f03220e1642184551fc208168969052832301ec232805d018e171c371854f08aa414c2b68fe10352077c1028191070a1fa21f1d05101ba038412883e30f750fae26e84fb07cf00147df43e38012037c1e8904f1ff60384821905108ca01741da9059083e0f7e1d18bed075a27121e8c0df1ff6038482180dd1dda4144232805d076a031c05880af007a26cc03586250f761f14903877f07a21b9c375905b0dbe078c77a8451207e1a1482943d1a3161e0426e80df1ff60384821846500ba0ed40638451092a414c2e382671fc201f45f643a18b8e250a004c009015a02bc05890570b9a3fec22c8f6d01c63bb401b80e720860ed41e8905309160e8482d82cd07be084441743dfa0860abe157901487a317347fd80ad015e02c422c826188aa3db2004d05720a200247b682611ff60f3c055c0ab0743039c82180e31dda0ed4058845b0796413c81f83c1089219a41d0834f869e208a1d5c14d1f7d0986055807b00ba119c06380b103ca09848ed928f073647a4776845508b60394829904f0756410a1e7c45520a50f2e22d88b50782413a130c0ab08aa116c829904f078222d416840aba0b602ac82180e51dda039c7fd805d076a0984361882110de0e6e1da834e84c33bb47fd807b076a00340cfc7bb118502ae03d805d076a0b343758ce5015621bc7fd920701c60e6a004d05100ba415c1da80e101be410c7fd800920a602040cf905b059a1bac055419fa0ae414c07080dd1dda067c128ceed0422094480a419f88ce0ed406387bb0f8a462c3bf91e7092a18943738e108013037c7fd81e501c2410c02e8467076a031c00487bb0f8a481c8c5877f143e0f2c672903f076e22d482d400981be3fec0f280e12086017423383b5018e02c40cf849519ca1b9c82c905b04c240fc50f800923a20f2a130c9a7116a098431d84b48013037c7fd80dd1dda0ed400487ec87970ed4070904319ca416c23380c7092a1b9c06e8eed101e1894708419f81be3fec06e8eed076a031c1e580e1208602c416682c720b640fc34284490066067a1e5c05710de21b4903800d000601aa1dac3b5079341541dfc40f20a10ed6203821320a21024827831381ca410c02e846501c63fec06e8f6d00f60c4c5f687c6876305747df43ab878222d4224903f0cd20e866f890148627012c22a905307820c4c1f784cf1f550c4e18990148737230c77643938ada221a1b8cfe721f90db6396869b0d150d86436880101a6174410582f312250d7e3cb843686bb0d7402d87ad0fa23da2110c365044203ea1aec35d1bca3da21aecb1507220e34304435598ee0d541c48ccc863703ec6e5831a86ab31dc72e8391182d0d4e068885e846f03ec11b435186b207221a7d20711850d0668a83d519e50cf626f840b1156215c374852280ff01fc45b43399006463440291b101e220cc0c784dd0a9e16ea193c7991a390c963a3866284d31d1c134430b81f6322c1c48c3e825304a418543118b320e52185c0fb19010c16208800685fb2e1c1768b2685e31a5c7bc425d991a0e24620411f8d5a3b2408f89f50899047e356811f12ba1bfa003c00700d5047e35680890c5e188c12e83eb023d0976356862f134e1bec3cf8ec913ea112430187250c460bc42b7825d10aa11f44fa80b10c460fa46ba8add1c3a39d2178c6ad0c3a1ab476487230bfe44141e4843884bb1ab43ce86fb08f2269c12e812514290b9e356812480df034403742bf8d5a188449c870085770174040846b23b50ace2828507095a446205cc0b91bca076214cc59b1b66332c6db84ab08d908ee37886ee83b3016c02940b98476076405c86050e9e1dd427640b98e9e181444086cf094e02e43028775193a04bc14c423b8476183c30288990d9e363c84386550566166c09882fb0dea05c435c80150e320fc426c42b38b36192c38c88ad09a6219c25142ab9aae300412d8b288433126410c429b8e5a1a9445387f30d1a15dc22e82b28527092c572428da33e462c27584710ec6062a140c9b1088e39a4224427d9ace130c3804275815a25b2138c485090e2e3a136d05108e2415a135c497145d04ce8a08751063e12944d08133228e05fa134c64f0ed909365988b330bee0932115cb0507122bd2112c22b228105261f483e10292127a0bfc6010ea20c940bf803482930524112860704d9098e1b88411082e42ca112c7510449095683d8e750b89093e51c82690ca2109c7958671093d09365908b2900d22cca123c6ad10323ec433d826c845f17fc3568fa310b21884018822e848717dc2af41ed8d3e1af40f642418cba0be20f6ce4f228507ae355844503da07aa11ec72d104d050e35387750b2e14e46cc83ab028508ae3a587970ede054c66e4229850244f2112c32712ed088e396858b0b45086e17883108433) (q (ReplayFast.packedGroup 6 0x1dfc104882120ad0276026904f00ce04ac0b48eed007a05947fd80d102a63efc2a684dd0a160d7408680c700d61eec3de919f0d92238c409801301e6027430783dd09821f24473875b0435031e02682ac813b199c82c40678256019c82a851301f60a9c2644067809a413c0018067013a3684055c45120a611dc76c85df0b850276026904f09ba02ac0cf40678eaa000c82b80670e9202746d08eec813b415c82a85c920aa415c26e804d209e00f420c80c71ff6148c0a688831f7e140c8cf809c818f172c70187ec80cf1d5482a804d209e031c0338ffa818f05840a68eed1f7e1064270812880cf013482785cb067a4142026c00300a2414402680c720aa037482b84df00cd0376063812b009a41542899051081e04a41f884e31dda3efc06a814d03fa3fec2dc85c30ba21d2c23b847b13d61dbc829905b0f2e0eec18586bd0d86078c69540c782d23bb4095804d02ca3fec06881531f7e1534285905100ba01441e6835d021a391483983ed076e0f04829808108d6084c00284eb09de139c82b80c70282131c43a888b20b21d8480a88eb007645a418c87bb0f7a19bc8c587e50466203c2bc85f701e2158422040c78d5a19647bf81950f2e11ec1348eae809b414426e804d02d23bb40b2815307ce3fea057c1651ff5013626e9055015e3bb482884130256000c83983c120a6013450d8f6d10ae213c56e81c70d963fec0d28fe103be21ca057c051000601da033c1290826019a055c0031b41002e3d9800b22263fec04ec833033a3f82047c41702d23bb2037c84f1ed9019e03b8eec809b104c020cd811185003e0b08ffa801305647df400380823db406e8eed00ae0384821800320ae01347fd81e50b9a003c2338009076a031c056821100de1eec3e087c50d961dfc6fc820b10423f84175883c8083116c827800f01621154020404d815a02bc05884591eda003c22d8455209e010650a9052801f00242a7800f00823f840268f6d03563eac0d48ffb01ce038c00187270aa61e2407a890f0e3605340b2821120aa3c143b7863c809b000c00487270a9e01042a9878b086a3f8400781a50152037c7fd81a71f56013404e83c30642111409a40418012003c0d28274801f000c82b8467076a031c0208f6d00ce3fec07180e71dda410c05585c920aa03f40ac8fbf011e44ec0078fe0811f00dc02b807b0fea1fdc90387cd182a22bc174808e801f039c82180e31dda0ed4007881481fb000c0f890568157019c7fd80411eda000c82b845520a202ac82940678006415c0f285cd00823db406382070006415c0f2807b08ce0ed4063880110121dfc41087930dce115482d8df320a61a1416887e900cb017482840418006415c23383b5018e037407080df1dda410c7fd80570b9a0eb41d182cb169a20041ef80670bd22742001c003209e116c1e88f6c800703f47fd83b5018e000c77680e501ba410c7b6804120aa1084828805d08ca019408381691f56074c01f800f011e0f7c3e3410781fa3fec0018eed01ba3db4020905500ca108407283b520863fec1d6925c80cb002405680648083000c77680dd1eda002407e8ffb015a0104032c1a5035225b47f0404180063bb4020806482070f041e7406581fa3fec0f185d100063bb406e8f6d01ca410c1578888808303747b680412029000e07e80650206000c0be400b89c60012001c0fd1ff6040c7df81e100ca015c00480c720a211940c880e1208609449038a1f207e0914001808100fa414c7f081070015094603282508007019407e8ffb20a20644070904308ca040c7df81e100ae000c1d18bed10020e8420641038012000c0568103063e052a07ec28b209e02a405880af093a410c05684591eda038c7768009076a230c3dd881f08aa414c1e0813f220a3f8433482af102a06ac7d580fd00a200d412290151be240fa145c0b1015e02b422c8374801f002438d8727015e0a74151800e833f3bb450987bb02af462c3c09050827b06742b6807588a2414a007c157207d000e06684dd076a02c405780a900063db40078ffb01c612747769043059601d40f48fe120a2230c3dd918b1c6e286c1db813f20a501d6776805700f60ed406387e9033d003e26e83b5018e08040f1813d1dda039482183ad059601d482a84fb20a2003c7df4075827a3bb4072904307460b2c0f180031eda0ed42e8807b0966273403a89c0827b078c0018f6d00f613741da80c700ae00dc10490550ba204143f687bb0f82467c3f486cb0716210c72b813d1fc20694143c9a91f7d000e1da80c701ba038406f8eed20863fec1d181e3041241541438003020908261f59050820b17441de87ec819b11948284009a0a211940048f6d019a41541048eed01be3fec0709043076a04143f6806f0007000c02b81e317da0d82082c0091eda033482a80df1ff617440709043018e1f043658104840b0e8c2064009815202c400480af040a3fec24e904304123bb403d8057076a031c22a845b20a6413c1e0813f1fc20a2c82d8469059a230c3dd81e90fd10a2e004845520a6116c82783c1027e3f8485e8669015202c405782051ff6127482182091dda0ed41e5903f058e0a8c1b9834f051508161048eed006e033482a8009076a17443f687c10d96210c7f0845b209e11541024209a0a203747b6807b01c63fec0729043019a415400480c70736) (ReplayFast.packedGroup 6 0x3bc7f0808b102a106c82a8159145226a201bc0051f5600fc0669055077e00dc77692891185032e14e808b0006032c8cb8282806f0c4c0669055079e0efc0028fab007e414401b81150fba1f8c07b878301ba415c26f85c90a4103761e080051f5604fc87f8fe10a9e07a44f040378626012c1e783c1097200dc1f740cd819a3bb406780051f5600fc045905125120c12066c313019e00147d5804b084205bc7fd815d1f7e115482983c1019a00fc3da9060819b02bc242848b061502be18980cd20aa1b9c06780051f5600fc045905108aa414c1e080dd1ff6039c4ee813f1b2243fc7f084d50a9e03c477680af060903c61e0804b15d20fbc32d811e81cf41442329055081e1b9c82b85c9101a1254776886d051a05547df40dd88aa414c06785d1105221c436582071086079406e40cd8626033406fc0030842278a066c6e7019e3bb422d904f0426230c3dd87c508aa1dfc829801320a2119424a85c7019a415c13390ff1fc2153c05740cd90420a340048ffa81973bb480a904304222272026c00315ba02241e0812c8027023c0098eed0a56032a009c0cf019a414423280051f5600fc1e084dd00d61eec8c583ff0026037c7df84fb20ae01340738ffa809b00147d581b10b9a0132073c4dd0782414406680cf000a3eac01f806b08ca1eec8c583ff0026002406fc7b3222620cc0c580dd9fc204fc82b40cb8782032a066c3c120a2101c207821320aa012c50840cb80960fba057c0051f5606ac07787bb01ee07a40c740ab851a0a1a04ec2df208601ee06b8a0e80df22ac899885c80cf3efc076818a8083137c27583b120a900f60028fab03fa07dc0fd8fbf1ff63f840d384cc801b05bc776400b807a1fb2002c005001a413a002c04120aa002c00285c70006019c56e85911eda4144037807b20a627741a390570bc609b482d80cf09be06740a68fe103ba3efc08580f101ba35fc43686bf092901be8288041081e4152033d05100824154005800308ca103c033886f10da481c4588f6d11863bb40a781611f7e3fec27181e101b9019e828806f00824154207800b000a171c04e8eed00ce01ec7b6905311861f0436586e9002e148c26f84e320ae3efc09f814d1fc2210c7fd409da0a2010482a840f08ca00142e3814f02c23efc6048ffb0bd6138c12981e101b220a43ce82c501ba200475b82eb01bd01be005800300dd01ee033826080df0f048298add04c1019e001800b11610106020800d209e133c006904f0016000c56e907302063db2020c5470009003604e800b80163db40e58ffb038e3f840ef81a5000a171c06c8207100a481c0068eed0426039a006d05108ca002c7b681cb1ff600142e381a501b205a482a840f0019002e00281a50b8e116c827800b1dda01047fd8213009b032446180670f82415c36589e48083002c0d281c11fc20eac77680c900ae01ec02080cd001d010677687bb0426230a007c1e7233e03dc3f48575071e0632005c00f000a002c0b49055034a171c828840f08ca00361f181e1099a138c06e88008017032c10e8ffa800b001482a80af0ba23fec0a68fbf000a415405785d11ff6003482b80ab209e0134203905109c603d42118eed00161ecc88988331fc215b4829804100dd03d60029055009a02bc2e8842f1ff502be057814d1f7e0334002905501ea138c82840f5815e414407a81e711ee3f8207ac00520aa0134203800101ba1eec07a81b91dd903d60b080af8156413c0268037015d037e48c904281bb462c8cf83ff002604ea057cffb001a415c055904f009a101c776812301be3db4033c8c30f821b2c1c2400d800a415400681a500ce3efc0a78eed01ba3fec05784df20a1037603383aa815f281c36587b320a1019e0029055009a019c06e8eec80cf00340d2804d080e4144033800e801b001482a804d001a3fec0a68fbf015e0376203905101aa07bc000828d1349003600280ab209e0134006820102fa00de2119058801b079406c800520aa02ac827804d080e000c0a78eed00ae03cc41086e715ba3db403d8037118604143dd839d01ba0032079c0d910de481c073d169202902ae00290550156415c0738ffb01e63efc0a78eed01ea1012079c0d901e63f84078886301eb069404e40f3813a071c1ba40e78156415c233800520aa17240a68fbf09c2039c0f78fe1033a153c2d68161112e3bb49038a1281cf02ac82b800520aa05347df8b9722261f0450980af82c23bb2055c0af1ff6058400280af1ff605347df8eed14261eec8cf813d1fc220cc26e80aa815f0f34002804d015e3efc0a78428815f02bc04e40df800622c2063ca1d20a102be0f0800520aa0694439845b1eda071c19c8fe0800b41440268005011f107c82c400582a63efc0b28ffb02d23bb423280d90006390c827803d14260ee44d987bb0f7a481c8cf845b1eda00142e98fe0800b001427384ef03c2015c06c807d01e215d42bc831d0bf21f54315406781b2173414688010999013603380af011e0134827809d800622c41ba408f80ce0274026904f06ea023c0d28201000639140e381d11fc2031c03e81df061605a406c80031dda015c01e8a13128e1eec3e0839d0d96081c24187e901bb0b1417583152085031e0eb83f6813b019c026904f025615340b281691ff63bb404e86e701ba019c0b480c681bb00f4068806b0f8a)))) (q (q (ReplayFast.packedGroup 6 0xa40188b08801f00148a0400380163fec0aa80019f7e00147d580ed000e414c82883bb00ba002c7fd8081000611542288f6d209e013c4248e35066a06947f081e7001e035406d8eed208605bc15a9055207e40542718001046221a2007c1e7000a3eac076905100163fec0039053001e1f9c8d8918d0576063c162855b20ae07dc22c847b20b60b341699043056a40fa007c1e7000a3eac003905320a211ac02e800b1ff6020438e84e320aa05bc7768213007201ac00787ba801700147d580030016079406e80d90b9a3db4009904f15ba069410388052362414403390510032084c20780108033001c82983bb240e474406c80051f5638dc00c83171dd90066020800a8023057482a400b800e414c005846b20a1002e01583c90016416c0f1802b20aa415c0039053010200147d58003006e3bb401c80d10fda00443e082d10d9600642e8803c806f002c82d802b20ae0804002800301b2019401b82d1003207f40bc40378056415400180dd1eda011c41d81e3000e414c04087e9100221ca008c0570021002e00580dd1ed900468cc87ec8017002c82782d900564154828805d03c6001c8298081000603642e8885f034a2b72005c0650056415406c800720a602040f182d900163bb40028fab23b64a3c5a787e123d2200422b8f6d008e22f441b81a5053a01ec42e90430022387c3d8903e8017015c20c80d12332002a015c0370056037410989ad1ed900ae0028fab20ae0114776803901a201ac3dd80f7233e481c015800720a64144235805d010203747b6804f00de3efc07681e102721fa402681fb1fc20e3c152406fa0ae00ac06e8f6d009e41440028fab008a3bb401c80d100d61eec90381fd03c60136041800720a611ac02e808100061fa416282cb018a410c23d905b00fe387c81f404581be00aa01bc08f0057413c009c00700e90026329835e800f001c7b6800901ba3fea003c0091ff6001c82780d90026118423b847920a2415c015905b081207942e68207034a22f477689b301e61092009c0091ff6001c8278045000a3eac01b801309ba13ec8288fbf08ca102445091152191004e82880370012011400280131dda22f441b804d0bae17540ea82150ada4c3a026c0131dda20dc14e88bd034a011c232805d006e00247fd80d9000a3eac1338fe103aa01f407781df0b2a47d4476903f0d0a387c82d904305b21bac8e54013802600dc0048ffb000a3eac02685c704ce205c7f0404d800e413c50987c10d96119402e803700123fec06c8089000a3eac001803d018a0b1402681091fc1013603e81df034e0d4a01bc0091ff60364003904f000a3eac82b81e50b9a00ac10381a5034e22f47f08eed082e284c3dd80ab20a100ae8288007209e20149038a131dda474482b80410f01004e003904f08124142006c8bd0db620da004d051008a00242328045001a00ac003904f00263bb450987bb233e481c06a80570006062c82b85d904ce09cc7f082c500fa079c8ed402b800a3eac0768008802705bc022400d800e413c02280130f76284c006401389ba001c0ab904e800f01140028fab009a3db40099051006e033c0d881ab1ff63f840b78eed0426001c3dd81591f7e0a340159056808b02bc7b6808b008e000c04b804520ae415482880051f5602747f080ef015e3db40d2806f009a413a045c04520ae10cc045404588ee00147d5809d1fc203bc0578f6d20aa000c050904f008a026c04c8837034a0084776885d078a111c3ee809f0a9e21f2022c0051f560284827804508ee02747f080ef00fa02bc7b6905500060a740638021008e111c8828eed202a153c334805708320c047fd8273058a0a3c81f82310512208c2df83b920a1031e050904f08ee00147d5809d1fc203bc0578f6d20aa000c04b81a510ba1f7407b80c91ff6073c06391f50a9e063c04f81e70fbe3efc0aa8eec819300147d59055013a3f8407781df0801031e33481a51fc2001400181d504e60a3c459903e814302bc0268f6c813b027482b856d03f602840d2917c8143415404e905708ee15b450a904f000a3eac0508fbf01da21743ee918b018d028604e839320ad02760578f6d20aa10cc0028fab0b92022c06480cd03863fec0f280a101b2081c4028801101246c43bf8a231f7e07e408083bf1042032c0448003018a027422440cd815e3db421988bd011503260578f6d086628ac045ceed01aa022a04ec669058a011c41b8035053a0a3c1168c9d207e0a248d1809c8143172c0028fab076e0f048279051097a102c26f80a0815f00147d580af019a3fea057c0051f5602bc7f081ab006d02be21980e7015e415c2b68eed20aa41442098477019200147d58037034a06d40db8a03222203c47df40e7a0aa4144207905120aa00147d58037019e06940d581b5036e3f840aa8fbf01e203d482b85c901cd03d62b68477222103c62e380e720ae15b424480311e11039e2718465051a21b444184951bd2148a06ec0051f5603360d88036815f3bb4064808ba0aa414c0028fab1dda00e420d85c908ce01ac40687bb2316032c057808a8197462c829847920a2416c26f86bd080502be50a854f1dda415420d80051f5600e403587bb112a1724233905109be07c42d6408ba09e22ac828403f9b0201aa01bd059006e0c4c0018910806f02bc0658eed000a3eac01b80ed1f7e) (q (ReplayFast.packedGroup 6 0x171c3808051007a011c0258049013e07c485f8ffd005242ca025d05f01aa00a47fe905c8093012c0248ffd205e401c13b803b01a2254c6b940498b8e012480280d50051012e16b901f2181012606885c70052407c8574047807a1ab400d8005203e3c7201ec79d0d5a1c0401c800712fa006c01e845508a23ab478980e115b900f600280210cb201541e380250c9a1e74356870100a2001c01e906304ee40ca01ec03900420094326879d0d5a1c0402880050cb201541e38047000e178c298803d06a9011e8338277206d00f632c8c4f0b5200f2022ce3920ea23543658204807b1b146ad402d805a3b8406b8f00805b034c0688ffe8053284c20b88d2804b001c01c85970bcd008e565843b1575008600680210a7a1ab43af40218d5a1e7400380390bca165c006875e8037001c01c85e302d205cc198400d800e00e42f44007800a4c3c3ce8025014e001c2ea8e90800f001c01480050c9a083c356879d0e02001c016802900721934002820f03fa07ec05f800d0cb6008c987859f0f3a01541aa85e1049a00842cb82471ab2006c1fd900d20ce3fbc7e78cf101b2096412d812680530034003864d0cb600b4011859f000a3b44675805506aa008401e85970baa356400d83fb218e00a420a89e3216d00f6012879d000a4c3c0538e9080370d54681824319e5001e00680070d5a1e7400d8025000a1ab43ce80c1235a3aba016c659001a001c00286ad0f3a006c87c820f1efd00960028025001a1ab43ce8255005a193401e820f0e0100f66758700805b00340128255009900963ce80392469006e76883fc801b001c006830300b1003600d8005000e00343ce8023007a16d435690f91d5e386c4628055004a1604002879d0072015c7d18295118a00f481e85b50d5a3abc70d83d306aa01442cf822b02c60a1439d8fd4804b196c3ce80e5057e009403b401b8d5a1e7400290f90b6a3abc32d85c10036278c03b8621004b14c402487251cb6056c196401b8f3a1ab43808005261e43e42da86e505ca029c01e8eaf0cb60154115805d0036175411d401b84f6103c0bd400d8b6a16dc00286ad0f3a124c00681c50b8100362da85b709261ab43ce80c5057a0b8c38040079cce00149878047007a001c07d80250d5a1e74823801b001a1c0200dc083005a006c3268fe3014e01141f7870300a5001e32d800712f1011e05b80b30b89008e02386b30d5a1e7438086b3004603ec7ca40478d661ab43ce804700961bec027806100ca1934356827d05ba04cc1234065808e01842da85b709261acc02a8f7f00460094027879d0d5a1bec3268355000a4c3c000862d21321da422a8f7c80c31acc3ce86ad0df61934011804f00aa012c7bf8355000a167c2fd802107f619b42cb85d50afe143c84d404f8d6601540278f7f06a1015e2cb85250bd5014616e8246809f1acc01180fa8097001498780a680471ab432d8022808f1acc3568d88804300846a0404592ca24cc517808d143100e601c86390cb21e74020c7170db900e602a822705520722014c51f218d00862fb873b189e1a5c36288b8803b334465b80691955003605a80b70dc90016022879d23d61ab4380811b0082011437b879d125a17fc0068dbf00aa007c356825f06aa1884025861d1c3600a40278051004200748f580e9007200142f38591034100e615880391c1500360228775008e003402b86ad0585015e02380450dee01dc071879d212208ba023c0450dee015c32c804700bb03ec02a825c808f015c32c80450f3a24b402085ff0d5a011c1ca85970bba01547d1835504be0ecc02e817b045501761fd8cab07123152014ca41005205ea023c79d05f6015c32c80450dee1e7449685ff07521dd435685910b2e017402389ed1b1638e46838065063e0a040308345030101960ba827b04ad01861ac834a808f165c2c88599008a1bdc0208235068e061c023405d808a016637b80fa80af0114026c6ad1c81011e1f789870aad01163ba86ad1b1a011c32c865b01f6011406185a700a22e9c1974045808e196c07d86ad0eea01142ff879d0c420f041f785971d2214f40524047808a17fc356861b00460b9c1a340459b161bcc4fa4041855217fc46380fb007a00fe02a81c8807b1964297403986aa2c841fd8b10806f09dc4ca40318e5a1a3c33587c912c100ae12d800080532acc1fd8a9e80231e5c723400f801e00440c140198c2e0002007c0291a2e347c00c805b0d422f7c649835d001e381a014c0551a3d006668f8e5d19260064007835d0ce9006602a8d16802300441148c92802717bc0d940118712311a007c377188d002e861800792de01540058007010e020c7328083010e394402c8964800f001c00783e907c2059c170400f800e059c16d400792de01540078a3906aa000400589f50d82001a007c535001e093c3238328801f01cc00791bb029209ba007c61f02a2180c0bf826e8017044446383e908421c9472d800b01f21562005c1110842231c72d86ad00aa25bc0438083058225940ad8f72800f38cc856400583f604fc17b8d8a80072ef4659916719690006001800120a2002c7fd800720a600147d581551dda084c01c80d5007d000e001800b1ff6001c8298451209e11544248f6c8007002c7fd800102b2000c26e8005002200740078060802313740058ffb000207d4007814b005e) (ReplayFast.packedGroup 6 0xe4401883571801012600b80051aa62ca45c4824b0e5a19f455d4011802e0e246304009802e01ec0438005009e00941b380490a16012c28785190022002469681bd1a89004658d81bd164500261b382a900c20024008808500d6096c5f54061810e0f641b3806106ba352c34d80308097009407d80828093009407d808301f60aa40248a87071a2982024c58d010e012402786a103e5012607d82a9000a00f65fc802d871a32ba005c07700f900160028431000a399c3588017001600b401e8d5c805b0aa40058005004200b401dc0491aaa01cc5ff400b81361a7400580171a2a19740dd8082801700142f883a7013e005c027872f0d1a2324005865d16520d5435e86ed05e6022a005c6b10075001600b804f000a02740328a1917122ca46ae804b0d3e044c68a872f0d0e07b443c83550ca20adc0058151079a0f8430c83c322a1019604e800500860194120808c80cb02740d1809f009e02845b18afb01061cbc0f680651961028604e8389071a09045d4409f8b16163c551409d81f60aa4002808d0137121c04340998552025e1c692c2800b005c010800500f70aa407d8ff8800b005c0108b29000a2b1455d8b89009e012c68a872f06de025c3cf8cb705da01ea04bc01700422aec0258d150e5e00146a68b890ce6196c3568f85001634ca04acafb011f0e3456f408d996a0e345ff408b86c632da027c29f01160dec5758c25002e3184114804f044219145d4408b853e2a1c04580171575022e51d8229009e0884530825b156d02260b4816f135a2a5a043c2a9046d00f601f803c8083166410a403da1a2123c30e86010d69008601086590375008601e808700821e5c32c86ad004246f46df88c506ce2b641a140878cb21e5c356870480831e5c01f8041235200fe154831b0cb200fa00fc2bd1f42007c04b82c2810b0214652838918a5021616a805b06a9020e15484ba81033884729407f895e3afa03ec2fd196901ee6a69001196d01de8a58ad116c501d63a3857080e7096c035c3670031013e1b282210031012e1f28971009618dc4b2893323d628641358f56809704ac17a40138702004a022c7990a920112019c6ab0332013c0cb8033023207aa007c60f0eaa012c13f848500b6076403a800f002e397c0358a0b0d420f341a6803900e632ec1c18c0480e71d5402d81d900ea003c00b859b00e6085203ac6a1004e005c007804b00ea2dc41eb834d171602e413840758096183c24280ba80d712ac25384a900d604bc01a407381721e8a025c07300ee012c02d8075237d01de0ec8077002d012e02d804b00e6076400b802716c2272410b8ca10572323a039c01700e6076403bc07b00ee005a03dce5f042d01d639b839680e70d7433a805b06ee12ec15c80388097005c89b800f80b601cc025800e80e7016c15c853a804f009c3b58072804f009c2948072804f01d400b8073053a183c0ec807b1fe2129c2cd81310dea01dc77180951b52219c89b817110a604840138943010901ee03a801700e61a8c03d83791d1501ee39986a3053a183c098807715ce0a6405d824b0a160cfa03bc1310a820a6203ac3890e661a8c1be898f0b0e00e2039c05b00e60df430783790e6619fa039c73306ba1a8c4c7406f810e022405a80b71ca901ae01986ab0c1a0a442ae89df0aa1015e167870d00ad01a628690a280cf088432791ae80cb0d9c36940619bc20c9419340239f0e008a02fc72d10990176350858b07b606fc197404b8976492c46f823d1bca2512024c04b00910136286805e8097013459a82290095013602580612496237c43b805d163e01345958e6d021a376c0ed406195c6016c1c68b0280bb017402d8b0280bb0e346c98ae280b3130c1b840578b16043a013c027013501466f28336809f181417f404d9306012e4258b028093066c57140478a924222022c3670bb500f61ad8224807300e4613803d00b631aa01ec039184e0884632836515da08a45d5802b8c2e00aa01dd0d1091e27d409a403985520daa016c64f235900a61b38d3a804b04ac68440238f2e194c35386cf0c8616f437e40218d5a34d200ec0fb0a75006e35e9012801b1aec3ec83a504024222003c7151bae1922002c6ad024a015401280210c9a19640068007007200141aa8e1b00362b2c54f8aaf1576008c1ea82f1117621e4014401b80421964002800d0c9a00941aa801d005a006c68183fb1a82001c01c85310bc500b634b802d1a2a2c641d78be8805b1a5c8bb802d06820f5421d8b11039a2f62016c697005a0aac6008117071a03ec34c402d8d2e1b142fb843b05e2087c01688bf03561efa00ec0210cb2193400d8025001a001c00280fb003900b621d81ff1c120bc200ec355003a340c1fd81471a8100761aa85f70d8a00b40a3801c805b0dfc1aa802d028e184a016c6971b861ebc1c4870705e100a611c850b0bc5006e0038005003611848fa846311e9006e01086590c9a01541aa8025003600340038039000a00a4379802d0bc600ec0408249078e00f41cf804504c60c2418681f102be05ac13c82c904b63b3c4128ebc808b19347d1820c807b439c106817a807700e400d802100521bcc016879d0d5a001461e80550c9a196400385c721063c7480390bf03e2011482f8279059240bc4a9803b1ae500a602a80250042193432c800700720014356879d0dce))) (q (ReplayFast.packedGroup 6 0x95c00786570cbe0d0c00883870032096c4b480130b3e01fc04040138fb6114c5e34011800a289c0078657068617bc003853b004a013425d400f800a3f7c1c380070a7600942a584bb001b1434852400b85de0bb42aa4007808a0012001c007000a00a419d8005004a000c29b8005015a02f40de874901c626b407d82a90566053c00584bb107e013c20e400b85520072001c00501c602c4056800b128623cc00180468017001400580e3015a00944d682a901f6178c0068dcd0a760aa407d84bb107e013c4ba85cd20050036071800b00e202b405482a902f2052c01789fa801702b40b4832b12da03ec1548089107d001e1b38005802e1dac00b8e5d000a001c00a800a800f00540028391000d002e245801e800f122c01c4005802e00443cf80070046005401a8331021a001400680270c7a006c0074005802e03ec1cc8e5d00f20ca4553800b063200d48bf8031000e012c002802b0066004c0248218806b005c07d85351b46491c031814d11ad00c632a864680470d8c00b40159306005a008c017002a0e4472e8010802f0aa401d4007800e010c01e80350d4a005c01180a301f5001e003803f00620e24028403f81fe0102003c6a10d2e002c003803f13e9008e1c4802280631a7401840518d3a0052027c519010d000e2c88002805b0084033401b8b0a0a82004c485010d001e00d8007071200b2002c0050011002e002800a809700141aa4049800a0a4a021c0050b250106002856a807b00144ff403b800a072201ac005207900ce0028bf480630014669402d800a3342015c00517d1009e0028b2c804700145b7401f800a302a00dc00518f5005e0028b5a802b001463e4013800a2d1a008c0051839003e0028b20801b001458c4007800a39741a4400580b60154002800d144d001600b80051bea001a002c0070c1e003c002897f002d003e2948007801a016c25d800d002e001c0ec800f0c1e001492581230082087400a80930b32075404887750db61aac03788df00ba0c84191801304ca3a3a003c05b000e00440134007800e006c925823d11bd006e00d801116c9006e1c4801b000e183c5ac851b16922b349258e8b11d21f6473785cf002200e200dc0171bca0764188800e8023005c006860f000a16642a3821d024605dc0284007800e0044925831f11be379402e844a8023004454e4007800e380425840118666183c008800480270664019803480231ce4199805b002e003c3ac88df10ee229c70091530e4e0c8c25d8795026e015c2d9850b070e04341a18ed717e2099467b400d9bca005a005c00d00163042006cea51cba331a005c39118e10026199802b06a9001e1548055000b00140078017000e3e3c043800501f61b840414007810e001407d8003000e020c28e8d8701d5001e002800f06d2005a002c0fb144d000e0018099000a4a52001c0fb0552000c00385330ac6026494a40078006001c8a280990a8a158c6588799227e2bec0398bbc800f026400185bb000e327c65685a5004a0d9c2a580690105001e02180038012000c003805518b100261c48009000a0e445de40038016001c004800500a61a9c3ba80031b1a003a005c0070016002400280528017001c02a800500120234004800b000a4a54179808e8017001c002800b0e661a6c3d386b3001a006c04b8003000a001c3998009196218148e190871e0e192c64f816d072e12ea006c007001e1ccc3ac88df114e0024001800d22b22bec5b18e1722ea0f341ed8087010604c4697400d800e1ccc3ac88df071a2cfc56f837d04960a6a005c00517f200b4004c05b000f000c63083911bca3002002cde5000700240038043000e009402780030022007c003800900264514002800d06ba008c396838d16c6456403a800b0cf9008e56f8b3f177a2fdc1768fcb0406211a006c00d17f1004e00f8005007a008c0088003006200ec658806d00262d8a01dc0310046007c0088003071a2cfc5fd8bdd002500c600f809480470094003401f8c52001a008ca87071a0aa45304003800e00140018b2505522fe400680731a9d0036110802c8007001c314800300460044006801f012e00440118003001a06bc027836d0f1e001c0048043177a1dc4658400d8076001a001c0230022001c00485450f32158c89f800d0b2e08540468049000a24ac00380090a8a1e6489f8563009e00c40c280028093001c00485450f3244fc2b18094806300144958007001215143cc913f009e0624001400d800e00242a28799227e158c008804f012e12ec1118cb08007158c396836d0f1e00340018cb0801b0bcc0064023800e002432f802306ce37fa011c0070f2e008c01882fa8047001c0048023006300942ce40238d5e197c1fb80a71ffa3ac2008c00700121d1c32b9145002231e435780230b3a0fdc05386d523e9007e2458b228023002400391450022195c00f82f922d5007e00480070022122c00380090cae0e3417c8bfe802345141108cad091632d2003c005002e013c6a98011196e001c56286a10ed600c2003c017003e1604003401f802e00143508d52800f005c0088cb7028a005c0088cb7000a354c004804f0092012c35781ad060e3a6c32a80070b82007a003c1ad0caa0d5474d86b3165228640a1823f1a2a0d5c1ed80071801012e6ae805f11921bb435b8d5b032600c66308d1507b6) (q (ReplayFast.packedGroup 2 0x14003853b004a12ec12b800f0006002c02780090c2e00140008ed504f214dc08e90788017001401083a70cba1b4c187861720f9000e00280250976003c003853b000630c432e854b001a0e1a004c00f00160e9c004400b800a003c0108257061e279c0058efc801f003c004c007001214ea007c005144e) (ReplayFast.packedGroup 1 0x141b3800505aa0aa40028257001e000c000874704d200b432785fd0f0e41f402c8640800300140018009001e008412b8343000241fc01b806a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40927 : (runProg 6 (evenMask 217) (s40927,get4 s40927 0) p40927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h99 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R (R Z7446 u28 28) u99 99),(R u1 Z3 1)⟩,⟨Z758,Z4582,Z758,Z758⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨(R u121 Z2541 121),(R Z6256 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R Z7705 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,Z4979,Z1027,Z1027⟩,⟨(R u40 Z2036 40),Z5589,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2757,Z6616,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5123 u84 84),Z1212,Z1212⟩,⟨(R Z2237 u99 99),Z5700,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2928 u104 104),(R Z6832 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨(R u62 Z1520 62),Z5279,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5926 u99 99),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u126 Z3195 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3519,(R (R Z7515 u82 82) u99 99),(R u65 Z23 65)⟩,⟨Z800,Z4660,Z800,Z800⟩,⟨Z1859,(R Z5511 u93 93),Z1859,Z1859⟩,⟨(R (R Z2611 u82 82) u122 122),Z6328,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3762,(R Z7755 u28 28),(R u7 Z306 7)⟩,⟨Z1078,Z5012,Z1078,Z1078⟩,⟨(R u57 Z2095 57),Z5618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6712 u52 52),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4072,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2264 u12 12),Z5775,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2960 121),(R Z6866 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4384 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1609 31),(R Z5418 u93 93),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2402,Z6016,Z2402,Z2402⟩,⟨(R u126 Z3306 126),Z7069,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,Z7577,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4919 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5530 u93 93),Z1897,Z1897⟩,⟨(R Z2660 u99 99),Z6408,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z331 71),Z3820,(R Z7822 u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5038,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2159,Z5636,Z2159,Z2159⟩,⟨(R u63 Z2833 63),Z6745,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4150 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u76 Z2283 76),Z5812,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u57 Z3032 57),(R Z6894 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,Z4421,Z679,Z679⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),Z6080,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3355,Z7247,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R Z7614 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z4958,Z940,Z940⟩,⟨Z1977,(R Z5564 u93 93),Z1977,Z1977⟩,⟨(R Z2714 u84 84),Z6484,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5096 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z5669,Z2196,Z2196⟩,⟨(R Z2875 u127 127),(R Z6786 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4240,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1430 76),Z5238,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2318 u61 61),Z5841,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3105,(R Z6932 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z710 7),Z4464,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5467,Z1741,Z1741⟩,⟨(R Z2501 u104 104),Z6176,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3415,(R Z7322 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R Z7470 u99 99),(R u1 Z7 1)⟩,⟨Z782,Z4595,Z782,Z782⟩,⟨(R u40 Z1819 40),Z5491,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2548 121),Z6280,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3732,(R Z7717 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z4984,Z1046,Z1046⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5594,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2767,(R Z6640 u99 99),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z431 65),Z3899,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R Z5130 u84 84),Z1224,Z1224⟩,⟨(R Z2241 u99 99),Z5754,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z2939 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,Z4355,Z615,Z615⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5290,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u62 Z2364 62),Z5960,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3202 126),(R Z7025 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R (R Z7528 u28 28) u82 82),(R u65 Z28 65)⟩,⟨Z804,Z4696,Z804,Z804⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5515 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2630,Z6348,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z318 71),Z3778,(R (R Z7766 u28 28) u52 52),(R u71 Z318 71)⟩,⟨Z1083,Z5016,Z1083,Z1083⟩,⟨(R u121 Z2117 121),Z5622,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2803 126),(R Z6721 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4086,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2271,Z5786,Z2271,Z2271⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6879 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z654,(R Z4393 u93 93),Z654,Z654⟩,⟨Z1650,(R Z5423 u93 93),Z1650,Z1650⟩,⟨(R u63 Z2413 63),Z6028,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3319,(R (R Z7088 u82 82) u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,Z7584,(R u65 Z63 65)⟩,⟨(R Z859 u82 82),Z4925,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1920 u102 102),(R Z5547 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2664 u99 99),(R Z6424 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R (R Z7830 u52 52) u99 99),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5044,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,Z5643,Z2164,Z2164⟩,⟨(R u63 Z2839 63),Z6753,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z535,(R Z4170 u84 84),Z535,Z535⟩,⟨Z1387,(R Z5222 u93 93),Z1387,Z1387⟩,⟨(R u76 Z2287 76),Z5819,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3047 121),(R Z6899 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z687,Z4436,Z687,Z687⟩,⟨(R u65 Z1704 65),Z5441,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u40 Z2459 40),Z6104,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3373,(R Z7265 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,Z7627,(R Z162 u12 12)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5569 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2719,(R Z6508 u99 99),Z2719,Z2719⟩⟩,⟨⟨(R Z386 u104 104),Z3864,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1183,(R (R Z5106 u84 84) u93 93),Z1183,Z1183⟩,⟨Z2206,Z5674,Z2206,Z2206⟩,⟨Z2882,(R (R Z6799 u82 82) u99 99),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z587 76),(R Z4316 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1439 76),Z5242,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2332,Z5858,Z2332,Z2332⟩,⟨Z3117,Z6942,Z3117,Z3117⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4486,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨(R Z2505 u104 104),Z6192,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3425,(R Z7359 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z7484 u52 52),(R u1 Z15 1)⟩,⟨Z788,Z4610,Z788,Z788⟩,⟨(R u40 Z1825 40),Z5497,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2581 u52 52),Z6292,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z287,Z3738,(R Z7732 u52 52),Z287⟩,⟨Z1056,Z4988,Z1056,Z1056⟩,⟨(R u40 Z2048 40),Z5609,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2772,Z6660,Z2772,Z2772⟩⟩,⟨⟨Z458,(R Z3918 u93 93),Z458,Z458⟩,⟨(R Z1231 u84 84),(R Z5136 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2245,Z5759,Z2245,Z2245⟩,⟨(R u57 Z2947 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z623,Z4362,Z623,Z623⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5296,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2377 126),(R Z5976 u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7046 u99 99),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,(R (R Z7548 u82 82) u99 99),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4722,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u104 104),(R Z5519 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2634 u52 52),(R (R Z6364 u28 28) u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R Z7799 u99 99),(R u71 Z322 71)⟩,⟨Z1089,Z5022,Z1089,Z1089⟩,⟨(R u121 Z2125 121),Z5627,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2816 126),Z6731,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4114,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5185 u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2275 76),Z5793,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨Z663,(R Z4400 u93 93),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5427 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2429,Z6040,Z2429,Z2429⟩,⟨Z3324,(R (R Z7130 u28 28) u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R (R Z7590 u28 28) u99 99),(R u65 Z70 65)⟩,⟨Z887,Z4933,Z887,Z887⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5552 u93 93),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2695,(R Z6444 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z339 7),Z3833,Z7850,(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5065 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2180,Z5648,Z2180,Z2180⟩,⟨Z2854,Z6760,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z575 76),(R Z4182 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,(R Z5228 u93 93),Z1391,Z1391⟩,⟨Z2297,Z5824,Z2297,Z2297⟩,⟨(R u121 Z3060 121),(R Z6910 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z696,Z4443,Z696,Z696⟩,⟨(R u38 Z1718 38),Z5447,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u40 Z2472 40),Z6120,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3382,(R Z7288 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3692,(R Z7648 u28 28),(R u76 Z178 76)⟩,⟨(R Z968 u84 84),(R Z4970 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5575 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2731,(R Z6528 u52 52),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5111 u84 84) u93 93),Z1197,Z1197⟩,⟨Z2210,Z5680,Z2210,Z2210⟩,⟨Z2909,(R Z6811 u99 99),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z591 76),Z4322,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u31 Z1459 31),Z5251,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨(R Z3121 u122 122),Z6976,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4502,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1761 u102 102),Z5476,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2512 57),Z6224,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z7384,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7497 u82 82),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z4644,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1833,Z5503,Z1833,Z1833⟩,⟨Z2598,Z6308,Z2598,Z2598⟩⟩,⟨⟨(R Z296 u102 102),Z3754,(R (R Z7748 u28 28) u99 99),(R Z296 u102 102)⟩,⟨(R Z1074 u93 93),Z4994,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2086 57),Z5613,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2781 62),Z6692,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z470 76),Z3947,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5155 u84 84),Z1235,Z1235⟩,⟨Z2253,Z5769,Z2253,Z2253⟩,⟨(R u121 Z2956 121),(R Z6861 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,(R Z4372 u93 93),Z632,Z632⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5303,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u126 Z2390 126),(R Z5992 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3302 126),(R Z7061 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7561 u82 82),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R Z4911 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1877 38),(R Z5525 u93 93),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2643,(R Z6392 u82 82),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R Z7813 u52 52),(R u71 Z327 71)⟩,⟨Z1118,Z5032,Z1118,Z1118⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨Z2828,(R Z6738 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4133 u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u31 Z1358 31),Z5209,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2279,Z5799,Z2279,Z2279⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z675,(R Z4408 u93 93),Z675,Z675⟩,⟨(R u1 Z1663 1),Z5433,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6056,Z2438,Z2438⟩,⟨Z3337,(R Z7178 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4953,Z924,Z924⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5560 u93 93),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2703,Z6464,Z2703,Z2703⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3840,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5088 u84 84) u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2187 u122 122),Z5665,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2864,Z6775,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z579 76),(R Z4200 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5232 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2308,Z5832,Z2308,Z2308⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6922 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4453,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5452,Z1726,Z1726⟩,⟨Z2487,Z6148,Z2487,Z2487⟩,⟨Z3388,(R Z7297 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z194,Z3710,(R (R Z7690 u28 28) u99 99),Z194⟩,⟨Z976,(R Z4974 u93 93),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z5581 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2741 u61 61),(R Z6556 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R Z5118 u84 84),Z1205,Z1205⟩,⟨Z2221,Z5689,Z2221,Z2221⟩,⟨Z2922,(R Z6822 u99 99),Z2922,Z2922⟩⟩,⟨⟨(R u76 Z595 76),Z4334,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 Z1509 62),Z5270,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2347,(R Z5898 u82 82),Z2347,Z2347⟩,⟨(R u62 Z3191 62),(R Z6985 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,Z5482,Z1770,Z1770⟩,⟨(R u57 Z2522 57),(R Z6240 u82 82),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3449,(R (R Z7404 u82 82) u99 99),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R Z7449 u28 28),(R u1 Z4 1)⟩,⟨Z774,Z4590,Z774,Z774⟩,⟨Z1790,Z5488,Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z6264,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R Z7712 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z4981,Z1028,Z1028⟩,⟨(R u40 Z2038 40),Z5590,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2758,Z6620,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z5124 u84 84),Z1217,Z1217⟩,⟨Z2238,Z5703,Z2238,Z2238⟩,⟨(R Z2929 u104 104),Z6835,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z603,Z4348,Z603,Z603⟩,⟨(R u31 Z1554 31),Z5285,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u62 Z2358 62),Z5930,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3197 126),(R Z7009 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7518 u82 82),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z4662,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1860,(R Z5512 u93 93),Z1860,Z1860⟩,⟨(R (R Z2612 u82 82) u122 122),Z6336,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3763,(R Z7763 u28 28),(R u7 Z315 7)⟩,⟨Z1079,Z5013,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z5619,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4074,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5165 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2267 u12 12),Z5777,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2961 121),(R (R Z6867 u52 52) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4386 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1614 31),(R Z5419 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u63 Z2404 63),Z6020,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z3315 u127 127),(R Z7072 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R Z7578 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R Z5542 u93 93),Z1911,Z1911⟩,⟨Z2661,(R Z6409 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z332 71),Z3821,(R Z7827 u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5039,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2160,Z5639,Z2160,Z2160⟩,⟨(R u63 Z2834 63),(R Z6746 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4154 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,Z5218,Z1376,Z1376⟩,⟨(R u76 Z2284 76),Z5814,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u57 Z3033 57),Z6895,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4422,Z680,Z680⟩,⟨(R u65 Z1694 65),Z5438,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z6088,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3357,(R (R Z7250 u28 28) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R Z7615 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,Z4959,Z941,Z941⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5566 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2715 u84 84),(R Z6488 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z365 71),Z3861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5099 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z5670,Z2198,Z2198⟩,⟨(R Z2876 u127 127),Z6789,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4244,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5239,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2319 u61 61),Z5848,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3107,Z6933,Z3107,Z3107⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4474,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1746,Z5468,Z1746,Z1746⟩,⟨(R Z2502 u104 104),(R Z6180 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3420,(R Z7333 u28 28),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R (R Z7472 u52 52) u99 99),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z4598,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1820,Z5492,Z1820,Z1820⟩,⟨(R u121 Z2550 121),Z6281,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z247,Z3733,Z7727,Z247⟩,⟨Z1047,Z4985,Z1047,Z1047⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5595,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2769,(R Z6644 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z436,(R Z3903 u84 84),Z436,Z436⟩,⟨Z1228,(R Z5131 u84 84),Z1228,Z1228⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨(R u57 Z2940 57),(R Z6842 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z618,Z4356,Z618,Z618⟩,⟨(R u31 Z1558 31),Z5293,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5964,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u126 Z3207 126),Z7031,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R (R (R Z7529 u28 28) u52 52) u82 82),(R u65 Z29 65)⟩,⟨Z808,Z4698,Z808,Z808⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5516 u93 93),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2631,(R Z6352 u82 82),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z319 71),Z3780,(R Z7767 u28 28),(R u71 Z319 71)⟩,⟨Z1084,Z5017,Z1084,Z1084⟩,⟨(R u121 Z2119 121),Z5623,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2807 126),Z6723,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4094,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5175 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u76 Z2272 76),Z5789,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6880,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z657,(R Z4394 u93 93),Z657,Z657⟩,⟨Z1652,(R Z5424 u93 93),Z1652,Z1652⟩,⟨(R u63 Z2418 63),Z6029,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7586 u52 52),(R u65 Z65 65)⟩,⟨Z877,Z4927,Z877,Z877⟩,⟨(R Z1921 u102 102),(R Z5548 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2665 u99 99),Z6428,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z336 7),Z3828,(R (R Z7832 u52 52) u99 99),(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5052,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2171,Z5644,Z2171,Z2171⟩,⟨(R u63 Z2842 63),(R Z6754 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z545,(R Z4174 u84 84),Z545,Z545⟩,⟨(R Z1388 u95 95),(R Z5223 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u76 Z2288 76),Z5820,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 Z3048 121),Z6900,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,Z4440,Z689,Z689⟩,⟨(R Z1706 u99 99),Z5444,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2461,Z6108,Z2461,Z2461⟩,⟨Z3375,(R Z7274 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,(R Z7628 u52 52),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),(R Z4966 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2722,Z6512,Z2722,Z2722⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1191,(R (R Z5107 u84 84) u93 93),Z1191,Z1191⟩,⟨Z2207,Z5675,Z2207,Z2207⟩,⟨(R u40 Z2888 40),(R Z6802 u82 82),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u76 Z588 76),Z4318,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u31 Z1449 31),Z5243,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2334,Z5860,Z2334,Z2334⟩,⟨(R Z3118 u122 122),(R (R Z6957 u52 52) u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4487,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5473,Z1758,Z1758⟩,⟨(R Z2506 u104 104),(R Z6208 u99 99),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3427,(R (R Z7360 u28 28) u52 52),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R Z7490 u82 82),(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z4614,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1827,Z5499,Z1827,Z1827⟩,⟨(R Z2582 u52 52),(R Z6296 u82 82),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z290,Z3739,(R (R Z7741 u28 28) u99 99),Z290⟩,⟨(R Z1070 u93 93),Z4989,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z2049 40),Z5610,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u62 Z2774 62),Z6664,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3923,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1232,(R Z5148 u84 84),Z1232,Z1232⟩,⟨Z2247,Z5761,Z2247,Z2247⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6856 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z625,Z4364,Z625,Z625⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5299,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u126 Z2380 126),Z5980,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7054 u82 82),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R (R Z7549 u82 82) u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),(R Z4904 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1871,(R Z5522 u93 93),Z1871,Z1871⟩,⟨(R Z2635 u52 52),(R Z6372 u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3787,(R Z7800 u99 99),(R u71 Z324 71)⟩,⟨Z1102,Z5027,Z1102,Z1102⟩,⟨(R u121 Z2126 121),Z5628,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2825,Z6732,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z486 90),Z4116,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1341,(R Z5188 u84 84),Z1341,Z1341⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6886,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z664,(R Z4402 u93 93),Z664,Z664⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5428 u93 93),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2431,Z6044,Z2431,Z2431⟩,⟨Z3326,(R Z7133 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,(R Z7591 u28 28),(R Z87 u82 82)⟩,⟨Z917,Z4934,Z917,Z917⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5554 u93 93),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2697,Z6448,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5067 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),Z5650,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2855,(R Z6762 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z576 76),(R Z4183 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1392 u95 95),(R Z5229 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2299,Z5826,Z2299,Z2299⟩,⟨(R Z3069 u127 127),(R Z6918 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z699 u94 94),Z4444,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,Z5448,Z1720,Z1720⟩,⟨(R Z2477 u64 64),Z6124,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3384,(R Z7292 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3696,(R (R Z7650 u28 28) u52 52),(R u76 Z182 76)⟩,⟨Z969,(R Z4971 u93 93),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5577 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2735,Z6532,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1200,(R (R Z5112 u84 84) u93 93),Z1200,Z1200⟩,⟨Z2212,Z5685,Z2212,Z2212⟩,⟨Z2911,Z6814,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z592 76),Z4324,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u31 Z1461 31),Z5252,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2344,Z5874,Z2344,Z2344⟩,⟨(R Z3123 u122 122),Z6978,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z733 71),Z4506,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z5477,Z1762,Z1762⟩,⟨(R u57 Z2515 57),(R Z6228 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3443,Z7392,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7510 u52 52) u82 82),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),Z4650,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u40 Z1836 40),Z5504,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2607 u122 122),(R Z6312 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z297 u102 102),Z3756,(R (R Z7750 u28 28) u99 99),(R Z297 u102 102)⟩,⟨(R Z1075 u93 93),Z4995,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2089 57),Z5614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2783 62),Z6700,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4050 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u57 Z1248 57),(R Z5157 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z5770,Z2254,Z2254⟩,⟨(R u121 Z2957 121),Z6862,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4374 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u31 Z1574 31),Z5307,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u126 Z2393 126),Z6000,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3303 126),Z7064,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R Z7563 u82 82),(R u1 Z38 1)⟩,⟨(R u1 Z828 1),(R Z4913 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1879 38),(R Z5526 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2644,(R (R Z6396 u52 52) u82 82),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),Z3805,(R Z7815 u52 52),(R u71 Z328 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5034,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2141,Z5633,Z2141,Z2141⟩,⟨Z2829,Z6740,Z2829,Z2829⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4134 u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1359 31),Z5210,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2280,Z5800,Z2280,Z2280⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6890,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z676,(R Z4412 u93 93),Z676,Z676⟩,⟨(R u1 Z1672 1),Z5434,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2448 u127 127),Z6060,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3351,(R Z7195 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R Z7596 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4954,Z926,Z926⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5561 u93 93),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2704,(R Z6468 u99 99),Z2704,Z2704⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3854,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1158 71),(R Z5089 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u122 122),Z5666,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2872 u127 127),(R Z6777 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4204,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u90 Z1424 90),(R Z5233 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,Z5833,Z2310,Z2310⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6925 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4455,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1729 38),Z5464,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2490,Z6160,Z2490,Z2490⟩,⟨Z3390,(R Z7300 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3712,(R Z7693 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R Z4975 u93 93),Z982,Z982⟩,⟨(R u71 Z2023 71),(R Z5582 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2743 u61 61),(R Z6560 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R Z5119 u84 84),Z1206,Z1206⟩,⟨Z2222,Z5691,Z2222,Z2222⟩,⟨(R Z2925 u104 104),Z6828,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z596 76),Z4336,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 Z1510 62),Z5271,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,Z5902,Z2348,Z2348⟩,⟨(R u62 Z3192 62),(R Z6990 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5483,Z1773,Z1773⟩,⟨(R u57 Z2525 57),Z6244,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3452,(R Z7413 u28 28),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7461 u99 99),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z4591,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,Z5489,Z1791,Z1791⟩,⟨(R u121 Z2544 121),(R Z6268 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3727,(R Z7714 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z4982,Z1032,Z1032⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5591,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2761,Z6628,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z3884,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z5125 u84 84),Z1222,Z1222⟩,⟨(R Z2239 u99 99),Z5705,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2930 u104 104),Z6838,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z606,Z4352,Z606,Z606⟩,⟨(R u31 Z1555 31),Z5288,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u62 Z2360 62),Z5942,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3198 126),(R Z7018 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3522,(R (R Z7520 u52 52) u82 82),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z4666,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1864,(R Z5513 u93 93),Z1864,Z1864⟩,⟨Z2613,Z6340,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3775,(R (R Z7764 u28 28) u52 52),(R u7 Z316 7)⟩,⟨Z1080,Z5014,Z1080,Z1080⟩,⟨(R u121 Z2112 121),Z5620,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6715,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4082,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R Z5166 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z5781,Z2269,Z2269⟩,⟨(R u121 Z2962 121),(R Z6868 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R Z4388 u93 93),Z652,Z652⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5421 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),(R Z6021 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3317,(R Z7075 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R Z7581 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z4923 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R Z5543 u93 93),Z1914,Z1914⟩,⟨(R Z2662 u99 99),(R Z6412 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z333 71),Z3823,(R (R Z7828 u52 52) u99 99),(R u71 Z333 71)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨Z2161,Z5640,Z2161,Z2161⟩,⟨(R u63 Z2836 63),(R Z6750 u82 82),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4158 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1377,Z5219,Z1377,Z1377⟩,⟨Z2285,Z5817,Z2285,Z2285⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,Z4423,Z682,Z682⟩,⟨(R u65 Z1695 65),Z5439,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u127 127),Z6092,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3359,(R Z7253 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3671,(R (R Z7616 u52 52) u99 99),Z141⟩,⟨Z942,Z4960,Z942,Z942⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5567 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2717 u84 84),Z6492,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z366 71),Z3862,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5100 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z5672,Z2200,Z2200⟩,⟨(R Z2877 u127 127),(R Z6791 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4248,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u90 Z1433 90),Z5240,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2320 u61 61),Z5850,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3114,(R Z6936 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z714 7),Z4478,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨Z2503,Z6184,Z2503,Z2503⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R Z7473 u99 99),(R u1 Z13 1)⟩,⟨(R u76 Z785 76),Z4602,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1822,Z5495,Z1822,Z1822⟩,⟨(R u121 Z2551 121),Z6284,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u38 Z267 38),Z3735,(R Z7728 u52 52),(R u38 Z267 38)⟩,⟨Z1049,Z4986,Z1049,Z1049⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5596,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2770,(R (R Z6648 u52 52) u99 99),Z2770,Z2770⟩⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,⟨(R Z1229 u84 84),(R Z5133 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,Z5757,Z2243,Z2243⟩,⟨(R u57 Z2945 57),(R Z6844 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,Z4358,Z620,Z620⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5294,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u62 Z2367 62),Z5968,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7032 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R (R Z7530 u28 28) u82 82),(R u65 Z30 65)⟩,⟨Z811,Z4712,Z811,Z811⟩,⟨(R Z1868 u99 99),(R Z5517 u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2632,(R Z6356 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3782,(R (R Z7768 u28 28) u52 52),(R u71 Z320 71)⟩,⟨Z1086,Z5018,Z1086,Z1086⟩,⟨(R u121 Z2121 121),Z5625,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2809 126),(R Z6724 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4096,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5176 u84 84),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2273,Z5790,Z2273,Z2273⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6881 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z658,(R Z4396 u93 93),Z658,Z658⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5425 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2423,Z6032,Z2423,Z2423⟩,⟨Z3322,(R Z7100 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7587,(R u65 Z66 65)⟩,⟨Z880,Z4931,Z880,Z880⟩,⟨(R Z1922 u102 102),(R Z5549 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2693,Z6436,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z337 7),Z3829,Z7837,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,Z5645,Z2173,Z2173⟩,⟨Z2848,Z6756,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z573 76),(R Z4176 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1389 u95 95),(R Z5225 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2289,Z5821,Z2289,Z2289⟩,⟨(R u121 Z3058 121),Z6901,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z691,Z4441,Z691,Z691⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u40 Z2463 40),Z6112,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3376,(R (R Z7276 u52 52) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z164,Z3689,(R Z7633 u28 28),Z164⟩,⟨(R Z966 u84 84),(R Z4967 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5573 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2723,Z6520,Z2723,Z2723⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R (R Z5108 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2208,Z5676,Z2208,Z2208⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6808 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4319,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1450 31),Z5244,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2336,Z5864,Z2336,Z2336⟩,⟨(R Z3119 u122 122),(R Z6961 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4490,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1759 u102 102),Z5474,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3428,(R Z7361 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R (R Z7491 u28 28) u82 82),(R u1 Z17 1)⟩,⟨(R u76 Z791 76),Z4624,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u40 Z1829 40),Z5500,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2586 u52 52),Z6300,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z294,Z3750,(R Z7744 u28 28),Z294⟩,⟨Z1072,Z4992,Z1072,Z1072⟩,⟨(R u40 Z2055 40),Z5611,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u62 Z2777 62),(R Z6668 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z462 u12 12),Z3927,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1233 u84 84),(R Z5150 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2248,Z5766,Z2248,Z2248⟩,⟨(R u121 Z2954 121),Z6859,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z626,(R Z4370 u93 93),Z626,Z626⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5300,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u126 Z2384 126),Z5984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7055,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R (R Z7550 u52 52) u82 82) u99 99),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z4907 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1873 38),(R Z5523 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2637 u52 52),(R (R Z6376 u82 82) u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3789,(R (R Z7801 u52 52) u99 99),(R u71 Z325 71)⟩,⟨Z1105,Z5029,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5629,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2826,Z6733,Z2826,Z2826⟩⟩,⟨⟨Z493,(R Z4130 u84 84),Z493,Z493⟩,⟨(R u31 Z1352 31),(R Z5190 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u76 Z2277 76),Z5797,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3020 57),(R Z6887 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z669,(R Z4404 u93 93),Z669,Z669⟩,⟨(R Z1658 u94 94),(R Z5429 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2432,(R Z6048 u82 82),Z2432,Z2432⟩,⟨Z3328,(R Z7145 u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7593 u28 28),Z88⟩,⟨Z919,Z4935,Z919,Z919⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5557 u93 93),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2698,Z6452,Z2698,Z2698⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3837,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5070 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2185 u122 122),Z5663,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2857,Z6764,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z577 76),Z4196,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1393 u95 95),(R Z5230 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2304,Z5829,Z2304,Z2304⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨(R Z701 u94 94),Z4445,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u38 Z1723 38),Z5450,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2481,Z6128,Z2481,Z2481⟩,⟨Z3385,(R Z7293 u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3707,(R Z7667 u99 99),(R u76 Z185 76)⟩,⟨Z971,(R Z4972 u93 93),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5578 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2738,(R (R Z6544 u28 28) u99 99),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z404 1),Z3876,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1201,(R (R Z5113 u84 84) u93 93),Z1201,Z1201⟩,⟨Z2213,Z5687,Z2213,Z2213⟩,⟨Z2913,(R Z6816 u52 52),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z593 76),Z4330,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1472 u61 61),Z5254,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2345,Z5890,Z2345,Z2345⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6980 u52 52),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4554,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1763 u102 102),Z5479,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2516 57),Z6232,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3445,Z7394,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R Z7511 u82 82),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),Z4654,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1842 u52 52),Z5506,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2608 u82 82) u122 122),Z6320,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨(R Z298 u102 102),Z3759,(R (R Z7751 u28 28) u99 99),(R Z298 u102 102)⟩,⟨Z1076,Z4996,Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z5615,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6704 u52 52),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨Z473,Z4064,Z473,Z473⟩,⟨(R u57 Z1250 57),(R Z5158 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2256,Z5771,Z2256,Z2256⟩,⟨(R u121 Z2958 121),(R Z6863 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z647,(R Z4376 u93 93),Z647,Z647⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R Z2396 u102 102),(R Z6004 u99 99),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3304 126),Z7067,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3608,Z7567,(R u1 Z39 1)⟩,⟨(R u1 Z830 1),(R Z4914 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,(R Z5528 u93 93),Z1885,Z1885⟩,⟨Z2646,(R Z6400 u82 82),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R Z7819 u99 99),(R u71 Z329 71)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5036,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2151,Z5634,Z2151,Z2151⟩,⟨(R u63 Z2830 63),(R Z6741 u99 99),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4136 u84 84) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1365 u28 28),Z5212,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),Z5805,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6891 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z677,(R Z4414 u93 93),Z677,Z677⟩,⟨(R u1 Z1674 1),Z5435,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2449,Z6072,Z2449,Z2449⟩,⟨Z3352,(R (R Z7205 u28 28) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R Z7605 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z4956,Z932,Z932⟩,⟨(R u38 Z1942 38),(R Z5562 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2706,Z6472,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5093 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z5667,Z2189,Z2189⟩,⟨(R Z2873 u127 127),(R Z6783 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4206,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1426 76),Z5235,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z5835,Z2313,Z2313⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6928,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨Z1736,Z5465,Z1736,Z1736⟩,⟨Z2493,Z6168,Z2493,Z2493⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3713,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4976 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5584 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2744 u61 61),(R Z6568 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,(R Z5120 u84 84),Z1207,Z1207⟩,⟨Z2234,Z5693,Z2234,Z2234⟩,⟨Z2926,(R Z6829 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z597 76),Z4340,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u62 Z1515 62),Z5273,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2351 62),Z5906,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3193 62),(R (R Z6994 u28 28) u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4576,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,Z5484,Z1779,Z1779⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,(R Z7416 u99 99),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R Z7468 u99 99),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),Z4594,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,Z5490,Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z6272,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3729,(R (R Z7716 u52 52) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z4983,Z1044,Z1044⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5592,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2766,(R Z6632 u99 99),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,(R Z5128 u84 84),Z1223,Z1223⟩,⟨(R Z2240 u99 99),Z5753,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z2935 57),(R Z6840 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z609,Z4353,Z609,Z609⟩,⟨(R u31 Z1556 31),Z5289,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5956,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u126 Z3201 126),(R (R Z7020 u52 52) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R (R (R Z7524 u28 28) u82 82) u99 99),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4674,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5514 u93 93),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2626,(R Z6344 u52 52),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z317 7),Z3776,(R Z7765 u28 28),(R u7 Z317 7)⟩,⟨Z1082,Z5015,Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z5621,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2800 126),Z6716,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4084,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 Z1277 121),(R Z5169 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,Z5784,Z2270,Z2270⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R Z4392 u93 93),Z653,Z653⟩,⟨Z1649,(R Z5422 u93 93),Z1649,Z1649⟩,⟨Z2408,(R Z6024 u52 52),Z2408,Z2408⟩,⟨Z3318,Z7078,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7582,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4924,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u102 102),(R Z5544 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2663 u99 99),Z6420,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z334,Z3825,(R Z7829 u99 99),Z334⟩,⟨(R u7 Z1132 7),Z5043,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,Z5641,Z2162,Z2162⟩,⟨Z2837,Z6751,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z529 76),(R Z4162 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨(R u76 Z2286 76),Z5818,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4432,Z683,Z683⟩,⟨(R u65 Z1703 65),Z5440,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6100,Z2454,Z2454⟩,⟨Z3372,(R Z7254 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R Z7617 u99 99),Z160⟩,⟨Z943,Z4962,Z943,Z943⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5568 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2718 u84 84),(R Z6496 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z5102 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨Z2878,(R (R Z6796 u28 28) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z586 76),(R Z4314 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5241,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2323,Z5857,Z2323,Z2323⟩,⟨Z3115,(R Z6939 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z716 7),Z4482,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z5470,Z1753,Z1753⟩,⟨(R Z2504 u104 104),Z6188,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3424,(R Z7358 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7483,(R u1 Z14 1)⟩,⟨Z787,Z4603,Z787,Z787⟩,⟨(R u40 Z1823 40),Z5496,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2560,(R Z6288 u52 52),Z2560,Z2560⟩⟩,⟨⟨Z268,Z3737,Z7729,Z268⟩,⟨Z1053,Z4987,Z1053,Z1053⟩,⟨(R u40 Z2047 40),Z5608,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2771,(R Z6652 u99 99),Z2771,Z2771⟩⟩,⟨⟨Z447,Z3915,Z447,Z447⟩,⟨(R Z1230 u84 84),(R Z5135 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2244,Z5758,Z2244,Z2244⟩,⟨(R u57 Z2946 57),(R Z6845 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,Z4360,Z621,Z621⟩,⟨(R u31 Z1564 31),Z5295,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5972,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7033,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7546 u82 82) u99 99),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4716,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5518 u93 93),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2633,(R Z6360 u82 82),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z321 71),Z3784,(R Z7797 u99 99),(R u71 Z321 71)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z5626,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2813 126),Z6727,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z484,Z4108,Z484,Z484⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5179 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2274,Z5791,Z2274,Z2274⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6884,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z660,(R Z4397 u93 93),Z660,Z660⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5426 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2428,Z6036,Z2428,Z2428⟩,⟨Z3323,Z7114,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨(R Z885 u26 26),Z4932,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1923,(R Z5551 u93 93),Z1923,Z1923⟩,⟨Z2694,Z6440,Z2694,Z2694⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3830,Z7839,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1141 7),(R Z5060 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z5647,Z2177,Z2177⟩,⟨Z2852,(R Z6757 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z574 76),(R Z4178 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1390 u95 95),(R Z5227 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R u121 Z3059 121),(R Z6907 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z693,Z4442,Z693,Z693⟩,⟨(R u38 Z1717 38),Z5446,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u40 Z2469 40),(R Z6116 u82 82),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3378,(R Z7277 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3691,(R Z7641 u52 52),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R Z4969 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5574 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2729,Z6524,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R (R Z5109 u84 84) u93 93),Z1195,Z1195⟩,⟨Z2209,Z5678,Z2209,Z2209⟩,⟨Z2905,Z6810,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z590 76),Z4320,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u31 Z1458 31),Z5245,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2339,Z5866,Z2339,Z2339⟩,⟨(R Z3120 u122 122),(R Z6964 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),Z4494,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u102 102),Z5475,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2509 57),Z6220,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,(R Z7382 u99 99),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R (R Z7494 u82 82) u99 99),(R u1 Z18 1)⟩,⟨Z794,Z4636,Z794,Z794⟩,⟨(R u40 Z1831 40),Z5501,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2589,Z6304,Z2589,Z2589⟩⟩,⟨⟨(R Z295 u102 102),Z3753,(R (R Z7746 u28 28) u52 52),(R Z295 u102 102)⟩,⟨(R Z1073 u93 93),Z4993,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2083,Z5612,Z2083,Z2083⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6672,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3939,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1234 u84 84),(R Z5154 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2250,Z5768,Z2250,Z2250⟩,⟨(R u121 Z2955 121),Z6860,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R Z4371 u93 93),Z629,Z629⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5301,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3301 126),(R Z7058 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7551 u82 82) u99 99),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),(R Z4908 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1876 38),(R Z5524 u93 93),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2640,(R Z6380 u82 82),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),Z3801,(R Z7802 u99 99),(R u71 Z326 71)⟩,⟨Z1106,Z5031,Z1106,Z1106⟩,⟨Z2131,Z5630,Z2131,Z2131⟩,⟨(R u63 Z2827 63),Z6735,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z512,(R Z4132 u84 84),Z512,Z512⟩,⟨Z1355,(R Z5208 u93 93),Z1355,Z1355⟩,⟨(R u76 Z2278 76),Z5798,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z670,(R Z4405 u93 93),Z670,Z670⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨Z2434,Z6052,Z2434,Z2434⟩,⟨Z3335,(R Z7154 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,(R Z7594 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z922,(R Z4952 u93 93),Z922,Z922⟩,⟨(R u38 Z1931 38),(R Z5559 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2700,(R Z6456 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z342 7),Z3839,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5071 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),Z5664,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2863,(R Z6772 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z578 76),(R Z4197 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u90 Z1421 90),(R Z5231 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2306,Z5830,Z2306,Z2306⟩,⟨(R (R Z3092 u52 52) u64 64),Z6920,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4447,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1724 38),Z5451,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2486,(R Z6144 u99 99),Z2486,Z2486⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3708,Z7674,(R Z190 u84 84)⟩,⟨Z973,(R Z4973 u93 93),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2740 u61 61),(R Z6548 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z405 1),Z3877,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1203,(R Z5117 u84 84),Z1203,Z1203⟩,⟨Z2219,Z5688,Z2219,Z2219⟩,⟨Z2917,Z6821,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z594 76),Z4332,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 Z1504 62),Z5256,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2346,Z5894,Z2346,Z2346⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4562,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u102 102),Z5481,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2518 57),Z6236,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,(R (R Z7401 u28 28) u82 82),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7512 u28 28) u82 82),(R u65 Z22 65)⟩,⟨Z799,Z4658,Z799,Z799⟩,⟨Z1858,(R Z5509 u93 93),Z1858,Z1858⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6324 u99 99),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3760,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 Z304 7)⟩,⟨Z1077,Z5000,Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z5617,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z2787 62),Z6708,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4068 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5162 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2259,Z5772,Z2259,Z2259⟩,⟨(R u121 Z2959 121),(R Z6865 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4382 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u31 Z1608 31),Z5310,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨(R u126 Z3305 126),(R Z7068 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,(R Z7568 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4918 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5529 u93 93),Z1888,Z1888⟩,⟨Z2648,Z6404,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z330 71),Z3808,(R Z7820 u99 99),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),Z5037,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,Z5635,Z2157,Z2157⟩,⟨Z2832,Z6744,Z2832,Z2832⟩⟩,⟨⟨Z519,(R Z4142 u84 84),Z519,Z519⟩,⟨Z1369,Z5214,Z1369,Z1369⟩,⟨Z2282,Z5809,Z2282,Z2282⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6893,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z678,(R Z4416 u93 93),Z678,Z678⟩,⟨(R u1 Z1675 1),Z5436,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2450 u127 127),(R Z6076 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R Z7612 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,Z4957,Z938,Z938⟩,⟨(R u38 Z1949 38),(R Z5563 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2709,Z6480,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5094 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z5668,Z2194,Z2194⟩,⟨Z2874,Z6785,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z582 76),Z4226,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1427,Z5237,Z1427,Z1427⟩,⟨(R Z2316 u61 61),Z5839,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3102,Z6931,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z707 7),Z4458,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,Z5466,Z1740,Z1740⟩,⟨Z2499,Z6172,Z2499,Z2499⟩,⟨Z3413,Z7306,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,(R Z7696 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4977 u93 93),Z1023,Z1023⟩,⟨(R u40 Z2035 40),Z5588,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2746,(R Z6604 u99 99),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R Z5121 u84 84),Z1210,Z1210⟩,⟨(R Z2236 u99 99),Z5695,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2927 u104 104),Z6831,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u76 Z598 76),Z4342,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 Z1516 62),Z5275,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),Z5910,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6997 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z754 u95 95),Z4578,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1787,Z5485,Z1787,Z1787⟩,⟨(R u121 Z2538 121),Z6252,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3458,(R Z7437 u99 99),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40927 ok40927)
