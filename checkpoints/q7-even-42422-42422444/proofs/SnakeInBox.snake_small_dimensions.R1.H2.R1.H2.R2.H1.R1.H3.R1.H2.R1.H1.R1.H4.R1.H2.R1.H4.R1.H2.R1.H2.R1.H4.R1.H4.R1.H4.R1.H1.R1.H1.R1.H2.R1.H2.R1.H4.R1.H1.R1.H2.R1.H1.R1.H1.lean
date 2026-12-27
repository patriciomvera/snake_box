import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33825 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 7453250299084138692628) (lf 90117)) (node (lf 88521290514576) (lf 1053928081825431576) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027399365) (lf 126458870415456) (lf 14027399365) (lf 14027399365)) (node (lf 7584145481) (lf 8855464086054305038408) (lf 7584145481) (lf 7584145481))) (node (node (lf 900799099506311300) (lf 85770966892568) (lf 6125057710773940551712) (lf 900799099506311300)) (node (lf 26941055131685) (lf 128649974677528) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 981879282807259180) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 1053962166686400598) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288604689) (lf 900814492534374444) (lf 8781560015069509140550) (lf 3288604689)) (node (lf 1466531) (lf 8412616103305648078876) (lf 1466531) (lf 1466531)) (node (lf 16644833480) (lf 8634103147273783115830) (lf 16644833480) (lf 16644833480)) (node (lf 1007675) (lf 7231790284410349322248) (lf 1007675) (lf 1007675))) (node (node (lf 120407194837147) (lf 1117002667811340360) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 12482773050) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401323032608) (lf 123151745450048) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244321) (lf 5903633720499123699724) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3391845) (lf 7305631311597431685142) (lf 1138823)) (node (lf 11476983971) (lf 819749693805658136) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 8264961094718503436332) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288167125515646877738) (lf 981896874993303628) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81000834017453136398098442) (lf 128652189450264) (lf 8191147090228696973344) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1117021358502264856) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 8855464070661142249516) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 8855464095949909688410) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 100064618348598) (lf 1812127763) (lf 1812127763)) (node (lf 1396146124410372118) (lf 1035913683047972892) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245066955) (lf 8043681238323460374586) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 6493974564656153624584) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 119856096297044) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128261) (lf 14630469696) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504023779) (lf 1117012562409111616) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 6272613637970259607564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 828759098526138390) (lf 1409392645)) (node (lf 1026915284114751620) (lf 102258876825624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 1026915279751872556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 9150611993433217990732) (lf 7315742797) (lf 7315742797))) (node (node (lf 385041) (lf 11543863340) (lf 8781587015776552484896) (lf 385041)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 1116992771199598646) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 9150666053121420951658) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 981886982677020730) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 8855464061865049227292) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1080966172667199546) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7305676339897124077576) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 131950724382806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 136352864600136) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 8043699260418551283784) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506491) (lf 7305793435686459179020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3539321) (lf 8191246163922941165590) (lf 1105927)) (node (lf 58827831861283) (lf 109956800512024) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886822541) (lf 918828887755554860) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1026943867054456916) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 15033524320) (lf 936849889374634032) (lf 1695883)) (node (lf 11216124835161333678096) (lf 837755298235498524) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107619411) (lf 1053942375477051446) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 136348502523968) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532079) (lf 128654404042796) (lf 1532079) (lf 1532079)) (node (lf 12913153249393756454942) (lf 1026930672914726976) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293463) (lf 8781541966586139164680) (lf 3293463) (lf 3293463))) (node (node (lf 1302679) (lf 1117018060974129252) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 16107044948) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 1026930672914841672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 7453178241490100633620) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 7674737328758622568468) (lf 155659)) (node (lf 123156108132496) (lf 524312) (lf 123156108132496) (lf 123156108132496)) (node (lf 936859236700815496) (lf 126459138850916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121000009) (lf 9150620998433449492552) (lf 8121000009) (lf 8121000009))) (node (node (lf 221195) (lf 109960223064088) (lf 7305658338692754096160) (lf 221195)) (node (lf 24741897609229) (lf 131948912230424) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1080958476085805100) (lf 14966989007) (lf 14966989007)) (node (lf 16040911023) (lf 1035953265466703958) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 981879286095626284) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150485866255372320796) (lf 12550824099) (lf 12550824099)) (node (lf 16644833480) (lf 8855491097756464660534) (lf 16644833480) (lf 16644833480)) (node (lf 892989) (lf 5903633718300100444168) (lf 892989) (lf 892989))) (node (node (lf 120409073868947) (lf 981896878013235276) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 12482953274) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 131948912214080) (lf 15101321377) (lf 15101321377)) (node (lf 3309861) (lf 828744804203675660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3228009) (lf 6125057705276382412822) (lf 1204363)) (node (lf 15235113123) (lf 94563771711512) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 9150404810258172526636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 8265123241897275113548) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 10470121500) (lf 909828290536620064) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 102265050841116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 8855491092258906521644) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124760752) (lf 9150639022727563657306) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161191059) (lf 981884783385329718) (lf 14161191059) (lf 14161191059)) (node (lf 12416639127) (lf 1008892084881113116) (lf 12416639127) (lf 12416639127)) (node (lf 999920078253867162) (lf 8633977048683239768122) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 7674566185375712411656) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 126452897726548) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571876035) (lf 15704342592) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 1080987063388209216) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 7453205258689818394636) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 7674638250666331865110) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1053944574500093976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301387) (lf 1116987273641459756) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194605) (lf 9150639015030982262860) (lf 7584194605) (lf 7584194605))) (node (node (lf 385031) (lf 1105984) (lf 7674737337554715590692) (lf 385031)) (node (lf 1433771) (lf 7527046286976412385308) (lf 1433771) (lf 1433771)) (node (lf 123709085524113) (lf 8265042165009354391606) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 720658411603361814) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 109955995140103) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178115550791936065562) (lf 9150666010240467468316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 8634103149472806371386) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 882806691161735176) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1026940571136852058) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909249589412) (lf 8855355999663247949896) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408193) (lf 7674737324360576057356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3391869) (lf 6125039693076896153626) (lf 581639)) (node (lf 102816082665643) (lf 1080973869248479256) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 8486421102795223040044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929895) (lf 1117015860944044116) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 15435874315) (lf 891820490707484740) (lf 1433759)) (node (lf 131953275027628) (lf 900805692213428252) (lf 131953275027628) (lf 131953275027628)) (node (lf 46734814781461) (lf 1035927976699150390) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 6051162634893771505672) (lf 2040055) (lf 2040055))) (node (node (lf 1261021641035644936) (lf 109960491597896) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 102266796621982) (lf 12214337590) (lf 102266796621982) (lf 102266796621982)) (node (lf 15101321435) (lf 1117002666804314176) (lf 15101321435) (lf 15101321435)) (node (lf 3490073) (lf 5903624713299868942348) (lf 3490073) (lf 3490073))) (node (node (lf 35736342749213) (lf 1117021359509012586) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453641) (lf 15301640278) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 8412697192288196706376) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 6272613642368306118676) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7453178242589612261398) (lf 548883)) (node (lf 2885984291) (lf 704536) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 128658296356966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361844068073544) (lf 112155958083660) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 1269899) (lf 9328820248) (lf 8781397864592202580000) (lf 1269899)) (node (lf 90673421238059478307651620) (lf 1026943867054456856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 8634058105779951190060) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 1053968763756265558) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456905) (lf 1053936879865249836) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 8265060165114212745244) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961290) (lf 102260219052090) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1933532) (lf 7231799291609604079624) (lf 1933532) (lf 1933532))) (node (node (lf 8043618171440365453450) (lf 1026932874555457612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 126456320278586) (lf 15235375299) (lf 15235375299)) (node (lf 15101206689) (lf 125351037157440) (lf 15101206689) (lf 15101206689)) (node (lf 3260711) (lf 7674521151578461880332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3391851) (lf 828753600967917590) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1053936877918584856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 8486340038001930223660) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 9150566957436944203852) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112711552835717) (lf 85771235786780) (lf 7453367399271520305184) (lf 112711552835717)) (node (lf 1433647) (lf 10469670940) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 8412553067204515938358) (lf 123709085573325) (lf 123709085573325)) (node (lf 958547) (lf 8634112179761805312100) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 1080963973643681803) (lf 12013756563) (lf 12013756563)) (node (lf 12282290327) (lf 8412697168098940895260) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 8486421110491804434490) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 131950455947348) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571875973) (lf 13422461000) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 1080989262411497536) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7453232280287582666764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 936849887629803542) (lf 13221568645)) (node (lf 819750800901554310) (lf 5771886616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 8043681230626878980140) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177963) (lf 131948912230484) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 13691314252) (lf 8191246172719034187814) (lf 81605370723245044590002182)) (node (lf 1958063) (lf 9150359765465805717532) (lf 1958063) (lf 1958063)) (node (lf 8265082710607389065360) (lf 918834385179476022) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 909809595953266710) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 9328820288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816283967642) (lf 109962706092076) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832738461) (lf 8855491099955487916090) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1080983766396960858) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 131955086458956) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913024039) (lf 1008916274136907848) (lf 6913024039) (lf 6913024039)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3506557) (lf 7453205266386399789082) (lf 1630343)) (node (lf 129205167038635) (lf 1026932871938015256) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 94563772039212) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 1117018059967332436) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187857) (lf 16107044871) (lf 1071965575314260038) (lf 1187857)) (node (lf 131953275011216) (lf 1053928081825726492) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726246480931749908) (lf 8265123229802647207990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023607) (lf 7231754255613330292744) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 1026930672914726919) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223011872) (lf 12214517814) (lf 175926223011872) (lf 175926223011872)) (node (lf 14967070927) (lf 1008918473160097856) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 819740897712504856) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512329) (lf 16643981398) (lf 4899512329) (lf 4899512329)) (node (lf 1071983720075411622) (lf 9150566955237920948296) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342673) (lf 7305631310497920057364) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 6272613643467817746454) (lf 1138821)) (node (lf 11208532131) (lf 15435874328) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 136355146301546) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1035940071327039564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 125353386082328) (lf 8191120068630932701216) (lf 42334217805837)) (node (lf 97318390292645) (lf 1080989262411497496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8855446056262632734764) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1117024657037197398) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 1080958476085461003) (lf 14027202705) (lf 14027202705)) (node (lf 11946721428) (lf 9150503880653881835548) (lf 11946721428) (lf 11946721428)) (node (lf 104576584825607806998102042) (lf 1080966172667019322) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1958111) (lf 5903651732698609958920) (lf 1958111) (lf 1958111))) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 13422362688) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1008926169741606976) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3162479) (lf 8191102048734865047574) (lf 872488965)) (node (lf 15369281699) (lf 900819985864507416) (lf 15369281699) (lf 15369281699)) (node (lf 59928820162629) (lf 918828887084367916) (lf 59928820162629) (lf 59928820162629)) (node (lf 1071985919098699946) (lf 9150593979034708475980) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046280383705464964) (lf 1035913685262712860) (lf 7674737335355692335136) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 125354795368476) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1008906378532094006) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 9150639028225121796196) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 918836587893719098) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 8486511165991677591580) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 1035930175722389562) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 7674593206973476683784) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 119855827861590) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 125357748158536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1117021358502264896) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 828759097855049740) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 7453367393773962166294) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 128649974513688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 8633977040986658373676) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 1035947767908483156) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 1106006) (lf 909828291207708714) (lf 1433745)) (node (lf 62126769446957) (lf 8855256896282189807644) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609772716176) (lf 8486421108292781178934) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958549) (lf 882793496149786656) (lf 958549) (lf 958549))) (node (node (lf 100065692762246) (lf 123154362794048) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575917) (lf 119858310889516) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034767) (lf 109956800512064) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 8781532959386884407304) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1035951068658057312) (lf 14966595743) (lf 14966595743)) (node (lf 1035937878814244998) (lf 15033172052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 56631493189671) (lf 1080973869248577608) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 6125012668180596998164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 1105931) (lf 6494019610548032061466) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 5772050456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1035922479140995116) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 1117021358502264916) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 16644137080) (lf 8191246189211708604484) (lf 5435957261)) (node (lf 3691405331) (lf 900805693018800156) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672326) (lf 8855419040162426601526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 5682263782215928414216) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590831888008332066826) (lf 1080973869248479239) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 126456051843126) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1080976068271767616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 7453151215494289850380) (lf 3440925) (lf 3440925))) (node (node (lf 87046200935750735069642768) (lf 918820090991050776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 110514274869385) (lf 128657491050586) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584145509) (lf 8855446071655795523656) (lf 7584145509) (lf 7584145509)) (node (lf 3473749) (lf 6493992585651732906004) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 7305793440084505690132) (lf 155653)) (node (lf 1008894837821505680) (lf 1080949679992307736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455598217) (lf 128657893703776) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121016393) (lf 9150611991234194735176) (lf 8121016393) (lf 8121016393))) (node (node (lf 109960357789828) (lf 85771235328024) (lf 7674584212968361459744) (lf 109960357789828)) (node (lf 33538393350187) (lf 131948912214040) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 1008900880974135340) (lf 7449862223) (lf 7449862223)) (node (lf 16040943823) (lf 1080983764853276758) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436088337) (lf 94567328809004) (lf 8191291226307494019142) (lf 5436088337)) (node (lf 1466515) (lf 8486403079600620503068) (lf 1466515) (lf 1466515)) (node (lf 1835208) (lf 9150611981338590085174) (lf 1835208) (lf 1835208)) (node (lf 1007709) (lf 7305577260705321746440) (lf 1007709) (lf 1007709))) (node (node (lf 102814874558611) (lf 112159246417996) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 109963645616186) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 125351037141056) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 6051207673089068548108) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3424613) (lf 7674566193072293806102) (lf 1204359)) (node (lf 12013854883) (lf 900814488306286616) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 8412535047308448284716) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 1008918473160179788) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 86321394720901) (lf 131950455947288) (lf 8781442900588476366880) (lf 86321394720901)) (node (lf 130304007577765) (lf 1117024657037197336) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 8634112148975479734316) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990160) (lf 9150612001129799385178) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 1053928081825890332) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245066907) (lf 8265042167208377647162) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 828750301493461000) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 123154362794068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042021381) (lf 15033172032) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772459235) (lf 1026943867054456896) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 828750301761896460) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 7231916392896497319958) (lf 2483134469)) (node (lf 56628540203047) (lf 900822184887795736) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 1035922479140831276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 8634112166567665778764) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 12214919222) (lf 7231889378995314442276) (lf 647185)) (node (lf 1450159) (lf 6862963500321660567580) (lf 1450159) (lf 1450159)) (node (lf 123709085556881) (lf 7527172402059630149686) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 666609718516678668) (lf 679987) (lf 679987))) (node (node (lf 85771907383428) (lf 1026922978950807610) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446281258) (lf 9150611967044938924060) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241820701) (lf 8412697184591615311930) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 7453250292487068925960) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489035404) (lf 136348502523990) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 13690896460) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 8265060189303468556360) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 7453367388276404027404) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3187075) (lf 8781541974282720559126) (lf 73735)) (node (lf 90067113590792198824411146) (lf 109956934729752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 8043699245025388494892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 1035951066443415636) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 15301927012) (lf 1071957878195994672) (lf 1302663)) (node (lf 132503030849709) (lf 8412553052910864777244) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1080963973643927606) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 5534653800828964536328) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768329) (lf 136348770959424) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532063) (lf 131952938975276) (lf 1532063) (lf 1532063)) (node (lf 12913153249393488019486) (lf 1035937872303685696) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326231) (lf 7674755336560062316552) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1117018061242564708) (lf 14966579351) (lf 14966579351)) (node (lf 4899528773) (lf 16643981396) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 1053952271081717832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342667) (lf 7674539170375017906196) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 8191246162823429537812) (lf 286731)) (node (lf 123156108116112) (lf 13422362648) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 128658162139236) (lf 1663051) (lf 1663051)) (node (lf 8121098313) (lf 8855491107652069310536) (lf 8121098313) (lf 8121098313))) (node (node (lf 352267) (lf 112159246352408) (lf 7453232291282698944544) (lf 352267)) (node (lf 33538124898317) (lf 1035947767908483096) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040730831) (lf 1116987273641639980) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 1053967664244621398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879456909) (lf 1026915282100977708) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 918820091528314908) (lf 12550824083) (lf 12550824083)) (node (lf 16644833480) (lf 9150666024534118629430) (lf 16644833480) (lf 16644833480)) (node (lf 761917) (lf 6124994647185017716744) (lf 761917) (lf 761917))) (node (node (lf 6862900449933387776138) (lf 981896878281670732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 119859250413626) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 136347495596096) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7231799293808627335180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3309929) (lf 6272631657866327261206) (lf 1335435)) (node (lf 8338730055520019054755) (lf 981879282806915096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 837764092986343468) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 8412697194487219961932) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552868493) (lf 774704907143184412) (lf 936849888300892192) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 10469507100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 9150638997438796218412) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506990543024) (lf 9150666044325327929434) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1026906483659030556) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 8855337977568157040698) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 8191075019440519381000) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 126453166162004) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 16107044928) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1117015860944044096) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 7674566187574735667212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 8781442895090918227990) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 109955995140120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 7527172396562072010796) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 9150666036628746534988) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 1138752) (lf 8191246171619522560036) (lf 385055)) (node (lf 16040452267) (lf 8412490002516081475612) (lf 16040452267) (lf 16040452267)) (node (lf 132505178546321) (lf 8412616117599299239990) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023603) (lf 720658412006014998) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 109960223064128) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824107) (lf 100067101294636) (lf 12550824107) (lf 12550824107)) (node (lf 14832853149) (lf 8855464078357723643962) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 891813890416492552) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 1035947770391609434) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 125358016593996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062975421309026468) (lf 9150503904843137646664) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440961) (lf 7674755338759085572108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 3416479) (lf 6272613645666841002010) (lf 1122439)) (node (lf 129204361732267) (lf 1117002666804314136) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854107422429315212) (lf 8633995055385167888428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 1035953265466703956) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1695903) (lf 15436177510) (lf 936856486981271620) (lf 1695903)) (node (lf 1080961229026328720) (lf 918820090991345692) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308438262509879364) (lf 1053942375477067830) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130791) (lf 6124949611188743929864) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685128) (lf 109960223178824) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738221944865) (lf 109963377180726) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025195679) (lf 112155823800384) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 6051198665889813790732) (lf 3522841) (lf 3522841))) (node (node (lf 35736342749209) (lf 1117021359777448042) (lf 35736342749209) (lf 35736342749209)) (node (lf 4899528713) (lf 15435874390) (lf 4899528713) (lf 4899528713)) (node (lf 135805189808295) (lf 8486484168583169130568) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 6493974571253223391252) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 7674539171474529533974) (lf 548899)) (node (lf 2886000675) (lf 14630469656) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 131956831289446) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1621361844068057160) (lf 981896874993287244) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1400971) (lf 9060401176) (lf 7231889376796291186720) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 1053965465221333016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972615) (lf 8855419034664868462636) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 1080990361923141718) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 1053936880133685292) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 8486421093999130017820) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608357357961242) (lf 102260353269818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577847519) (lf 7305586267904576503816) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043618172539877081226) (lf 1035940073541779532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 128655343566906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 128649974693952) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309863) (lf 6125012663782550487052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3441003) (lf 7231871356900223533078) (lf 1597603)) (node (lf 1315106069256880132) (lf 1080958476085461016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921869) (lf 8855274919476792344620) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 8486511192379956658252) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552966797) (lf 981870490002604060) (lf 7674728328156437577760) (lf 112711552966797)) (node (lf 3288719403) (lf 10469687324) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 900819985864589366) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007735) (lf 8855473108646722584676) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 16577388711) (lf 8855419025868775440412) (lf 16577388711) (lf 16577388711)) (node (lf 6510321755) (lf 8855355991966666555450) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 131950724382804) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 13422477384) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 1117018059967332416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 8191102043237306908684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 999900282413105174) (lf 10000375941)) (node (lf 1035923583015338118) (lf 119852807749656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 8265042159511796252716) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 136347495612500) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187979) (lf 13691347020) (lf 8191264187117543702566) (lf 1187979)) (node (lf 1450033) (lf 7379517370382741323804) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 918834385313693750) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 135255098540210) (lf 747685507328426016) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517546408279781031942) (lf 9060401216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 112161729380396) (lf 4362575931) (lf 4362575931)) (node (lf 1008927827197264028) (lf 9150639005135377612858) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 1080983766665396314) (lf 10805829787) (lf 10805829787)) (node (lf 127007486173379) (lf 136353133035596) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927751) (lf 1026930672914825288) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 6493929535256949604372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3539325) (lf 7674566195271317061658) (lf 1122313)) (node (lf 129205167022243) (lf 1053954470104891416) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 981879282807242796) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 1053968763756265556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 16107233392) (lf 936859785516154954) (lf 1140957193)) (node (lf 1466419) (lf 1080949679992602652) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 8412697182392592056374) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 7305541231908302716936) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1026930675263766600) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187618913386528) (lf 119858981978166) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967070879) (lf 1026932871938015296) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 828743704692031500) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 837755296490422296) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416009) (lf 123159932829786) (lf 5436416009) (lf 5436416009)) (node (lf 1108012517094375590) (lf 8412724213885960978504) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375445) (lf 7453205263087864905748) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 6493974572352735019030) (lf 1204357)) (node (lf 11476967587) (lf 15704342552) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 136355548954736) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176133265261609034) (lf 1053954470104957004) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 80999653353768227677749252) (lf 125353654517784) (lf 7231916398394055458848) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1117018059967332376) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 9150593961442522431532) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107217) (lf 8634085152666482901082) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252833928) (lf 1080958477897957420) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349374612) (lf 981870486714220572) (lf 12349374612) (lf 12349374612)) (node (lf 122610379350227) (lf 1116994970222854202) (lf 122610379350227) (lf 122610379350227)) (node (lf 16510730462) (lf 7305604282303086018568) (lf 16510730462) (lf 16510730462))) (node (node (lf 33537319477275) (lf 1117004867103031372) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505183301) (lf 13690830912) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1026940568519524416) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 7453178237092054122508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 6494019608349008805910) (lf 1409359877)) (node (lf 11611185285) (lf 918834384642424856) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 94563637657644) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 8486529206778466173004) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 7674755349754201849888) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 126454307012636) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 1026920777310011446) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007699) (lf 9150666049822886068324) (lf 1007699) (lf 1007699))) (node (node (lf 46730922074117) (lf 102263910203450) (lf 46730922074117) (lf 46730922074117)) (node (lf 16644513974) (lf 8634085118581622439964) (lf 16644513974) (lf 16644513974)) (node (lf 6510321749) (lf 1053944574500307002) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 8191102041038283653128) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 123154362794070) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 126457259802696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 1117024657037197376) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7453277316283856453644) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 7674728322658879438870) (lf 13221666949)) (node (lf 1400875) (lf 131948912050200) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 8855337969871575646252) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177933) (lf 1053962166686400596) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 14630838362) (lf 7453367404769078444074) (lf 1695889)) (node (lf 62125695672337) (lf 837755296893321244) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 8855355989767643299894) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 891800695404544032) (lf 2023543) (lf 2023543))) (node (node (lf 100066162565254) (lf 125353386082368) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362575901) (lf 123156845821996) (lf 4362575901) (lf 4362575901)) (node (lf 53332690001999) (lf 109956934729792) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 7453376393276635529224) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1080987065200279648) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278150) (lf 15301640276) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029808136231) (lf 1117002666804412488) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 6272586620770541846548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205143287027277830) (lf 9060384779) (lf 909828290133966874) (lf 9740205143287027277830)) (node (lf 8633913990596238000266) (lf 119852807913496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 1053936877918912556) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 1117024657037197396) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731785) (lf 819749699241558060) (lf 8191291225207982391364) (lf 2214731785)) (node (lf 11289668611578869858322) (lf 900805693153017884) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104422856248672278) (lf 9150566945342316298294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712122552) (lf 5903624711100845686792) (lf 16712122552) (lf 16712122552))) (node (node (lf 85232590957989897410068490) (lf 1080973870792310856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 128655075131446) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 1117004865827602496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 7674512144379207122956) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919787536) (lf 85767544340504) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027399367) (lf 131956025983066) (lf 14027399367) (lf 14027399367)) (node (lf 8121016421) (lf 9150593976835685220424) (lf 8121016421) (lf 8121016421)) (node (lf 3490133) (lf 7305658332095684329492) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 7453367392674450538516) (lf 286725)) (node (lf 123156108132508) (lf 11543085080) (lf 123156108132508) (lf 123156108132508)) (node (lf 13490495625) (lf 131956428636256) (lf 13490495625) (lf 13490495625)) (node (lf 8121098341) (lf 8634112164368642523208) (lf 8121098341) (lf 8121098341))) (node (node (lf 109960827576454) (lf 1105944) (lf 6494001599448057430048) (lf 109960827576454)) (node (lf 26941055131661) (lf 136347495596056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1026915279752052780) (lf 14027448523) (lf 14027448523)) (node (lf 16040943791) (lf 1117012562409111638) (lf 16040943791) (lf 16040943791))) (node (node (lf 5436219409) (lf 94567060389932) (lf 8191291228506517274698) (lf 5436219409)) (node (lf 12282388643) (lf 8633977032190565351452) (lf 12282388643) (lf 12282388643)) (node (lf 2031840) (lf 8634112154473037873206) (lf 2031840) (lf 2031840)) (node (lf 1007677) (lf 7674512142180183867400) (lf 1007677) (lf 1007677))) (node (node (lf 120407060603027) (lf 112159514853452) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 126450682986560) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3457381) (lf 8191075027137100775446) (lf 1335431)) (node (lf 15235080355) (lf 918828887084204056) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8633895976193365557292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245291) (lf 1026932871938097228) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 95117487743109) (lf 136348502523928) (lf 882806692772347936) (lf 95117487743109)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 8855473077860397006892) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 9150621008329054142554) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403094675) (lf 100064618512438) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362191382) (lf 1080949679992766492) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610245001371) (lf 8412616119798322495546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7231844327605877866504) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 123154631229524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 15301640256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 1035951066443415616) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7231844329804901122060) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 7305703369191469744150) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 981886979388424216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114897932) (lf 1053936877918748716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 8855473095452583051340) (lf 7584194661) (lf 7584194661))) (node (node (lf 253963) (lf 12483354682) (lf 7305793448880598712356) (lf 253963)) (node (lf 16040468655) (lf 774704902110019612) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 900819986669961270) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 666609718919331852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 1053944576715079738) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446281242) (lf 8855491083462813499420) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241755165) (lf 8634058113476532584506) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 7231916385199915925512) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1008926172358901850) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 13690912844) (lf 56630687948871) (lf 56630687948871)) (node (lf 129757741859012) (lf 8412634141893413404744) (lf 129757741859012) (lf 129757741859012)) (node (lf 3350935) (lf 8781532961585907662860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3219847) (lf 7674755344256643710998) (lf 188423)) (node (lf 90068884478223274941366282) (lf 981894675969933336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 8265060173910305767468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 1053965465221333076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433735) (lf 15301959780) (lf 7674737344151785357360) (lf 1433735)) (node (lf 132503030833297) (lf 8855274910680699322396) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1116992771199762486) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 5682227753418909384712) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 918844284206678088) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499311) (lf 136350985551916) (lf 1499311) (lf 1499311)) (node (lf 12913148743045081579550) (lf 1053952271081603136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408153) (lf 5534689831825006821388) (lf 3408153) (lf 3408153))) (node (node (lf 1826975) (lf 1117019160485757030) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 14630469718) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1080973869248593992) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 6051252713483388846100) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 7674755343157132083220) (lf 548875)) (node (lf 1335331) (lf 13690830872) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 131956697071716) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605658701896) (lf 9150639012831959007304) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 614411) (lf 112159514787864) (lf 7674593220167616217120) (lf 614411)) (node (lf 26941055082509) (lf 1053962166686400536) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8265123224305089069100) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1080989262411497558) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 1026915282369413164) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 918820091662532636) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 900822184887844922) (lf 1794139) (lf 1794139)) (node (lf 14020074998952721350716) (lf 6493929528659879837704) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 8043492070650799079562) (lf 1008918475777507404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 123157785346106) (lf 15235342531) (lf 15235342531)) (node (lf 15101305041) (lf 119852807929920) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 7305586270103599759372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3342697) (lf 6493992586751244533782) (lf 1597579)) (node (lf 1351717) (lf 1008900880973791256) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 7379535393577343860780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 8634058123372137234508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 837755301926486044) (lf 999900283084193824) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 109961632350236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298454544) (lf 9150666019036560490540) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 8855491120846208843872) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 12282388647) (lf 1080949679992782876) (lf 12282388647) (lf 12282388647)) (node (lf 990912328639266970) (lf 9150485882748046737466) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 128651921014868) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840344261) (lf 16643981376) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 1035953265466703936) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 8191075021639542636556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 882806692101259286) (lf 10000343173)) (node (lf 127005875298467) (lf 112155286831128) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 900814489111822380) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 125351037157460) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 13422878792) (lf 7453376409769309945894) (lf 647199)) (node (lf 1433767) (lf 8633850931400998748188) (lf 1433767) (lf 1433767)) (node (lf 132506252353681) (lf 8486403093894271664182) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 101165137092630) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 109960491499584) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824091) (lf 102266124582956) (lf 12550824091) (lf 12550824091)) (node (lf 15101305037) (lf 9150611983537613340730) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1053962168632688730) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 126457528238156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757741613220) (lf 109956934828104) (lf 129757741613220) (lf 129757741613220)) (node (lf 3506497) (lf 5682272796012252938260) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1237127) (lf 3441021) (lf 7231844337501482516506) (lf 1237127)) (node (lf 102815948431523) (lf 112155823800344) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 8855355984270085161004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 1053967664244621396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 15704580202) (lf 1071964475802632260) (lf 1695919)) (node (lf 1080961229026328720) (lf 85767544635420) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308438262509879316) (lf 1080963973643943990) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527668744) (lf 981894678989979720) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1441187618913386528) (lf 112162400469046) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321423) (lf 112155958018112) (lf 15101321423) (lf 15101321423)) (node (lf 3162395) (lf 6124985642184786214924) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 1117024658043895920) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436416069) (lf 15704342614) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846534) (lf 8634058121173113978952) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 828750302298767380) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 6051252714582900473878) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 15033171992) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 136354877866086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1008918473160163404) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 119855827861528) (lf 7305676353091263610912) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 1080987063388209176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 9150566939844758159404) (lf 16040714439) (lf 16040714439)) (node (lf 7584194641) (lf 1117019159478976598) (lf 7584194641) (lf 7584194641))) (node (node (lf 11879587985) (lf 1080958476085460999) (lf 11879587985) (lf 11879587985)) (node (lf 12349489316) (lf 8633995046589074866204) (lf 12349489316) (lf 12349489316)) (node (lf 104576584825608357357895706) (lf 1026922976333267002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 7674521149379438624776) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1053954472319729740) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 131953878499386) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 131948912230464) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 6272586616372495335436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 1116987273641295896) (lf 11611185315) (lf 11611185315)) (node (lf 59928551710789) (lf 9150422824656682041388) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469458493610) (lf 8634085144969901506636) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6346382602072256233604) (lf 1008892087498440732) (lf 8191237162221244547104) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 119857237147676) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 918834384642506806) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 9150621013826612281444) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 102263910039610) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388695) (lf 9150566931048665137180) (lf 16577388695) (lf 16577388695)) (node (lf 6241869909) (lf 9150503897146556252218) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 136348502523988) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878649893058) (lf 119860189937736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1117019159478976576) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7231889365801174908940) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 1071957876451164182) (lf 11074117765)) (node (lf 1035927981061849222) (lf 123151745286168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 8412616112101741101100) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 1008926169741606996) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187975) (lf 1106004) (lf 8191291208715307974694) (lf 1187975)) (node (lf 35737416622125) (lf 8264961085922410414108) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906966672) (lf 8043699250522946633782) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 991349) (lf 792721503199559712) (lf 991349) (lf 991349))) (node (node (lf 819742003734659206) (lf 119855827861568) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124077) (lf 11543412780) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 9150666026733141884986) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7674728314962298044424) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 1117012563415990362) (lf 10805829783) (lf 10805829783)) (node (lf 927851487757353094) (lf 704596) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449927719) (lf 1035937872303784008) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 828744804740546580) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 7305658335394219212826) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 1080976068271767576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1008900880974118956) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 1117019159478976596) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 16107266160) (lf 1071967774337515594) (lf 2214731789)) (node (lf 3959873587) (lf 1116978477548437532) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 8486484158687564480566) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1026930672914726923) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 123157516910646) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 1035940071326974016) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326235) (lf 7231790286609372577804) (lf 3326235) (lf 3326235))) (node (node (lf 35736342700049) (lf 85766202163224) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912455614661) (lf 125358956118106) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 8486511190180933402696) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 7674566191972782178324) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 828750302432985110) (lf 1335429)) (node (lf 12013838499) (lf 16107044888) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 7379517379178834346028) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609002) (lf 1080976068271833164) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000833945388945089052676) (lf 126452897726488) (lf 7305703374689027883040) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1053968763756265496) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 8486529189186280128556) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107185) (lf 9150593986731289870426) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 1116987274648551468) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1008892084881096732) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 7527172404258653405242) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 6051252706886319079432) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521691) (lf 9060401236) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042054213) (lf 688192) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 1053962166686400576) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 7674539165976971395084) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 828755799991205910) (lf 2483101701)) (node (lf 15369347237) (lf 1026920777309929496) (lf 15369347237) (lf 15369347237)) (node (lf 59928551661581) (lf 94563771875372) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 8634103159368411021388) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046286980775231620) (lf 1080949681804935196) (lf 8191264183819008819232) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 128653330300956) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579145) (lf 1053942375476887606) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007667) (lf 8855491124144743727206) (lf 1007667) (lf 1007667))) (node (node (lf 10182728842672787832836) (lf 102263641784378) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1080966172667183162) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 8781397851398063046664) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 126452897726550) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026932878448541828) (lf 128656283091016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497681093) (lf 918844280784126024) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440955) (lf 936849886958714892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 8191237156723686408214) (lf 13221798021)) (node (lf 58827831877675) (lf 136347495432216) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 9150485875051465343020) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 1080983764853276756) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 14630871130) (lf 7674737340853250474026) (lf 1302667)) (node (lf 11215908654132681342992) (lf 7379535384781250838556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1026920777310175286) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 936836691678330912) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 125353654517824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 125355869110316) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001951) (lf 981894675969933376) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 7674737322161552801800) (lf 3227927) (lf 3227927))) (node (node (lf 1302683) (lf 1117015861950873696) (lf 1302683) (lf 1302683)) (node (lf 1035941177349128326) (lf 15435874388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65427854647335) (lf 981894675970048072) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 7231817312605183361044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79174032212100) (lf 123154362793995) (lf 7305793443383040573466) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 123151745450008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 1080958476085788716) (lf 7449731147) (lf 7449731147)) (node (lf 16175194319) (lf 1008926169741606998) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 7674755370644922777670) (lf 3288473609)) (node (lf 1499315) (lf 8043681221830785957916) (lf 1499315) (lf 1499315)) (node (lf 12618104419007622332438) (lf 8855446061760190873654) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007723) (lf 6493920521460625080328) (lf 1007723) (lf 1007723))) (node (node (lf 87421711769747) (lf 1080973869248479243) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 131953610063926) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348640) (lf 5772050496) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522845) (lf 8191020978444014092300) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954589) (lf 85767678558232) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912455614601) (lf 136354072559706) (lf 114912455614601) (lf 114912455614601)) (node (lf 6913040457) (lf 8486529204579442917448) (lf 6913040457) (lf 6913040457)) (node (lf 3539285) (lf 8191102047635353419796) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 7674728321559367811092) (lf 548869)) (node (lf 1008894837821505680) (lf 12482723864) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027399305) (lf 136354475212896) (lf 14027399305) (lf 14027399305)) (node (lf 7584129097) (lf 8855473093253559795784) (lf 7584129097) (lf 7584129097))) (node (node (lf 106507) (lf 1138712) (lf 828753601639006240) (lf 106507)) (node (lf 33538124898341) (lf 128649974693912) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 1053936877918928940) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 1053965465221333078) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 981879285827190828) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 8855337961075482624028) (lf 12282388627) (lf 12282388627)) (node (lf 2031816) (lf 9150620988537844842550) (lf 2031816) (lf 2031816)) (node (lf 893021) (lf 8191020976244990836744) (lf 893021) (lf 893021))) (node (node (lf 120409073885339) (lf 112159246434380) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 12482936890) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 128649974677568) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 6493929530858903093260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3506533) (lf 8781370837496880168982) (lf 1597575)) (node (lf 12013887651) (lf 94563637493784) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 8855256905078282829868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900137643) (lf 1080976068271849548) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95118293082253) (lf 10470088732) (lf 891813892027105312) (lf 95118293082253)) (node (lf 792728653582860428) (lf 100066027552796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 9150620983040286703660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919390896) (lf 8855491117547673960538) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 100064618528822) (lf 12013707411) (lf 12013707411)) (node (lf 12416639143) (lf 1116978477548601372) (lf 12416639143) (lf 12416639143)) (node (lf 999920078253867210) (lf 8486403096093294919738) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 7305631303900850290696) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 125353654517844) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342723) (lf 15435874368) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1053965465221333056) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7305631306099873546252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7453277321781414592534) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1026922976333217816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 1080958476085624876) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 8855491109851092566092) (lf 7584194637) (lf 7584194637))) (node (node (lf 385035) (lf 12483387450) (lf 7674728330355460833316) (lf 385035)) (node (lf 11745452199) (lf 7379472334386467536924) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353737) (lf 900819986804178998) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 720657312494387220) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1116994971498381370) (lf 47830433718291) (lf 47830433718291)) (node (lf 11585104750433446215706) (lf 9150638988642703196188) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101305051) (lf 9150566947541339553850) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7305703361494888349704) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 119860458373196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757741858980) (lf 8633995070778330677320) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375425) (lf 7453376395475658784780) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3375485) (lf 8781587010278994346006) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1026930672914726936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 8412634126500250615852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1080987063388209236) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 15436144742) (lf 7674755358550294872112) (lf 1695879)) (node (lf 97318457409680) (lf 9150422815860589019164) (lf 97318457409680) (lf 97318457409680)) (node (lf 119860928987282) (lf 1026920777310191670) (lf 119860928987282) (lf 119860928987282)) (node (lf 7986667575) (lf 5903588682303826657288) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685140) (lf 109960223162440) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499295) (lf 102266795671606) (lf 1499295) (lf 1499295)) (node (lf 123710025195727) (lf 1080973869248479296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424537) (lf 5682263784414951669772) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 1080992562758418538) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 15033172054) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941351) (lf 8265123239698251857992) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 6125039689778361270292) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 7305604289999667413014) (lf 286739)) (node (lf 2617548835) (lf 688152) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 136354743648356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621357445350457416) (lf 9150666034429723279432) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1155211) (lf 9060384792) (lf 8191102054232423186464) (lf 1155211)) (node (lf 33538393350157) (lf 1117012562409111576) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 8412697176895033917484) (lf 14966972619) (lf 14966972619)) (node (lf 7584211025) (lf 1117018059967332438) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805715081) (lf 1035922481624170540) (lf 10805715081) (lf 10805715081)) (node (lf 12416606357) (lf 8043699236229295472668) (lf 12416606357) (lf 12416606357)) (node (lf 52232909840411) (lf 918836583665762362) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 828744803935240200) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539944263818) (lf 1026932874287022156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 125356808634426) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 123151745466432) (lf 15101304993) (lf 15101304993)) (node (lf 3227943) (lf 7453160222693544607756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7305649325995941199894) (lf 1335443)) (node (lf 1315075282931302404) (lf 1026915279751708696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1679437) (lf 8412553061706957799468) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 8855419052257054507084) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479093893) (lf 918820095219302428) (lf 7305793446681575456800) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 112160655638556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 7379535399074901999670) (lf 114912858317001) (lf 114912858317001)) (node (lf 958563) (lf 9150666047623862812768) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8265123215508996046876) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 8412634134196832010298) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 128652189450324) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 112163608428616) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442819) (lf 1053967664244621376) (lf 15772442819) (lf 15772442819)) (node (lf 3195187) (lf 7305658327697637818380) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 891813891356016662) (lf 11074084997)) (node (lf 127005875364007) (lf 5637668888) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 900814489246040108) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 128649974693972) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 13422911560) (lf 7674737338654227218470) (lf 647215)) (node (lf 16040452263) (lf 8855211860285916020764) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906966728) (lf 8855337975369133785142) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859763) (lf 882787998591647766) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 9060384832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550758555) (lf 11543248940) (lf 12550758555) (lf 12550758555)) (node (lf 15101304989) (lf 8634112156672061128762) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 999900281473581064) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1053962168901124186) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 128656551526476) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 981894675970031688) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 5903633724897170210836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3473789) (lf 7305631313796454940698) (lf 1368199)) (node (lf 129204227498147) (lf 112155958018072) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 9150503889449974857772) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 1080989262411497556) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7600842271574581133446) (lf 15704612970) (lf 999907981276201030) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 1026906483658850332) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308434414017740820) (lf 1116992771199778870) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 6493884492663606050824) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 175926223011888) (lf 12214501430) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321375) (lf 981896874993221696) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 6272559594774731063308) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 10469212184) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120437257) (lf 16107044950) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 8855419050058031251528) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293521) (lf 7231844334202947633172) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 6125039690877872898070) (lf 1106053)) (node (lf 6644097059) (lf 15301640216) (lf 6644097059) (lf 6644097059)) (node (lf 113813212455107) (lf 131957099724906) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930564976683) (lf 1026932871938080844) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 119856096296984) (lf 7453250305681208459296) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 1053967664244621336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 8634085127377715462188) (lf 16040845519) (lf 16040845519)) (node (lf 7583965233) (lf 1080992560946430038) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027071633) (lf 1080958477629521964) (lf 14027071633) (lf 14027071633)) (node (lf 12349489300) (lf 8855355975473992138780) (lf 12349489300) (lf 12349489300)) (node (lf 104576584816600607743361050) (lf 1035930175722225722) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023647) (lf 8191029983444245594120) (lf 2023647) (lf 2023647))) (node (node (lf 18143888236565) (lf 1080976069815566412) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 136351925076026) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 136347495612480) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 7231817308207136849932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3539307) (lf 7674593214670058078230) (lf 1089541)) (node (lf 125905692565667) (lf 100059853537304) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 900814488306450476) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 8855446073854818779212) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 7453376406470775062560) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 123155772080156) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 100061195796534) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 8855491123045232099428) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 900822189384204346) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8412724189696705167388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 1026922976333430842) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 136348770959444) (lf 121506840682645) (lf 121506840682645)) (node (lf 918844288368394372) (lf 123158724870216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 1080992560946430016) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 7453250294686092181516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 7305793441184017317910) (lf 13221601413)) (node (lf 1035927981531652230) (lf 125351036977176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 8486403088396713525292) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 1026940568519524436) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302673) (lf 1138772) (lf 7305703380186586021930) (lf 1302673)) (node (lf 35737416605713) (lf 8412535038512355262492) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 8412634131997808754742) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958565) (lf 792721503602212896) (lf 958565) (lf 958565))) (node (node (lf 86871553228934) (lf 119856096297024) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094124061) (lf 11543429164) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 918844280247222336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 1319071) (lf 1117012563684425818) (lf 1319071) (lf 1319071)) (node (lf 8486430125394151096454) (lf 14630469716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 1053952271081701448) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 7305586274501646270484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 9059893259) (lf 8191102050933888303130) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 1117004865827602456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1026915279752036396) (lf 7449747535) (lf 7449747535)) (node (lf 16175194347) (lf 1080992560946430036) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288473613) (lf 16644104312) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 3691405347) (lf 7527172387765978988572) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 8634058111277509328950) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 7674476113383164837896) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85231410240267290920763402) (lf 1026930675532202056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 125356540198966) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843297) (lf 1053954470104891456) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7305577262904345001996) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293657) (lf 900805692213133336) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512069) (lf 126458467762266) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 8634085142770878251080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 6272631656766815633428) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 7231844335302459260950) (lf 1597573)) (node (lf 15235063971) (lf 16643981336) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 819749695819005996) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261412394) (lf 1117004865827668044) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81000834017446539126980612) (lf 126453166161944) (lf 7674638256163890004000) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1080992560946429976) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 8634103141776224976940) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 8634103167064992415834) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1026906483659014172) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350171) (lf 900822185693216826) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 6125039683181291503624) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 119855827861588) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 704576) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459523) (lf 1080983764853276736) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 6125039685380314759180) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 7305676347593705472022) (lf 4630585349)) (node (lf 15369281669) (lf 1080963973643681816) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947140) (lf 1008900880973955116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742821) (lf 8855464088253328293964) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 1116978478823964700) (lf 8191291205416773091360) (lf 253969)) (node (lf 11879702699) (lf 131951865233436) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1080963973643763766) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 9150666050922397696102) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 102263910219834) (lf 10537312403) (lf 10537312403)) (node (lf 33539064422427) (lf 9150593952646429409308) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321693) (lf 1116994970223018042) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 6494019600652427411464) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 131950455947350) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026932878649892996) (lf 131954818023496) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307497681061) (lf 918844280918343752) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473723) (lf 1071957875780075532) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7674737329858134196246) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 918844280247222296) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 918828887621337132) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 1117012562409111636) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 15033491552) (lf 882806693846089776) (lf 1433739)) (node (lf 11216124826914795126800) (lf 7527109337371195686940) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 1035927976699134006) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 909823889604427824) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 131950724382784) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532087) (lf 126455380754476) (lf 1532087) (lf 1532087)) (node (lf 52232909938767) (lf 1008916274136809536) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 8191246156226359771144) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1117015862219309152) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 15704342612) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 1008916274136924232) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900799099506311300) (lf 136348502523915) (lf 7674737332057157451802) (lf 900799099506311300)) (node (lf 1417261) (lf 125351037141016) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1116987273641623596) (lf 6375989319) (lf 6375989319)) (node (lf 16175194287) (lf 1035947767908483158) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957257) (lf 94567328645164) (lf 8191264204709729747014) (lf 5435957257)) (node (lf 1532083) (lf 8265042150715703230492) (lf 1532083) (lf 1532083)) (node (lf 16711950537) (lf 8486529194683838267446) (lf 16711950537) (lf 16711950537)) (node (lf 1007707) (lf 828743704423596040) (lf 1007707) (lf 1007707))) (node (node (lf 102815008792731) (lf 1080973871060746312) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 136351656640566) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 119852807913536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211553) (lf 8781316788803793485836) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938193) (lf 1026906483658555416) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512009) (lf 125359358771296) (lf 13490512009) (lf 13490512009)) (node (lf 8121098343) (lf 8634103157169387765832) (lf 8121098343) (lf 8121098343)) (node (lf 3359063) (lf 6494019607249497178132) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p33825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaaa3f1c7c50fc545be027916e8edb218c3b6524d83aa03ba899c219048133d6049913299e701ac02780808e9f33d467c85f919e503463a780d0a2a7013c8a9524b8232121c077524989c244e2923c4dd2269491608c9243891203ba8ecd1d9013d490634984a8a47f10345da523d8faa1cca91dc76f0fad47768ee80d0a37b0ae48de52398a8a44d291bc11924691f8643287e0a46b024c15f80ee88530254214474980c603443a488630e6601e400291c0a4670b9407751df81a2477c0a8442d812a10b2918c06f058203ba917c3ef094d48b606d82eea45716d4120479b8e6e1e6a90fc0fd08f2487a913c47100c60dfc913522980c6489e1f483c8a44b03f423f85d7243d1d363a680d0a4471fa4254474d8e9a1cdc03c47538ea60342910c06302c6054290fc3eb0e4b018c392521d8e9203428e0d1c1048d212e435884b0d89486e1c083b6a433018c01e8074a42f1cdc3d551e382c603ec15a800ea397018c01f83f100ed1e4e2bc84ac801f018c8f188110f26091400780052395478e031873b0ec2478a8eed1dd0491485613f82e6a39b005406891cd0e411e76408879c83c701b40f18156a427048c8fd47df8f8a1f7a8ecd1d901a11d2e3a580d0a4230b1435147578eae04f2907d20306ed483608582e6a4170ea489f51d584324752904c53309c2155c28951b380de46ca131c08b04c51eee43587baa40f1fc43e28746a40b042c15082e6a3e3023c08582a123e1480e42c87ca8e4f1c9c3f85201845a0c628ffc2c104a146d6386885710d621a203ec0d701c601f237bc6d509be14d437b472d8e5a1fea8d9c2c12369201e43588068f731ee443a91b290b3216c42c47518ea203423fac86b0fe935262fd8d488e630dbc39887b88eaf1d5c4328734a3fb122c077478b820e1e2a8fdc06d03c20ca40aa479790c61e5a3c7c8530f1d47e63c0873790a61cda8f9c06723e547de03280d123be054a8fac8750f711ea608b859104111e663cc87a905bd47ce01d80748e8321943a051bba3760b7a89ac6c50e1a44d442451f180aa02d28f4c08b00ce084c8f482650f1a47be4328798a3bb47743c751ed80ce47a28ecc74910c61cfa3c5c08f009602d2394c7df0e4f034439487528e3f1e2c3c9871f0e4e1ccc3ee91d88fb31d34068472581a21d243a6871f0e4a1ccc3ec91d9a3b201e28f5c8530fb147a61098246a3cf0dfc27b83cca3cb305c12e8b94a3c701d4001814e8f5321943d4407d809a01f28f0c095090a03ba8edd1db01a11d76429875ca3bf1d748eec8530e99476e3a79167029d1eb639387aca3b3001c1e4475990c61d628ebc065007a03ec0b191b980ea03448dc8732a3ab0b34037832704a11dce41e8772a3a70c9c18a51c7a38e1e2a8e8c1cd029d473e431878a8edf21943b747d590c61f528e6c8650e95063e048818e8f23035c173475f8ebe20f43c851cb829e01d48e4c759238f218c39951c590ca1d5a8dfc093237d457604a915ca3871c9c3c9483190d620c28e0c79301a21c9c3a851bf859209e20c9c091032546f61098244832704ac0c942dd85ba46ee06887a72373218c3a451b780de0b348dac21904a1020e0358082908b0ce437d472b8e562112201c05108051ede04881928e5f1cbc3db42258446089436946f789da1fec37b872d8e5a217a8d9c7c706e146c60b881a2a31f463c3dc51af83ee0dc28d6c2d306dd46ae17e8316a353206c39691a78f9a0dc28d2c70b06e1468e8b080348e631cc43e351a18f8e1ec643a87b0a33f1fd44358816a33b1b5437b519b8a921c428ccc14d0645213642686c4898b131435351978ef21fde42d87f6a32b05340b347698e5a1da28c9c80d103a1f028c8c7f3100b21d4402518f90ea21528c6c11505cd462e2a781bea31313e48c3c7f30fff21d43ff51858da6460e01780310b6546062a880a903fe06fa8bfc229059609da8bec6e722f7053427d5179859209d226cc2c704ed133e26780db09b145de36c84dd09d545d600d8031076d087610e821b06a145ce1a8809304360b2413b5171892645528b7c06b022201f28a3c389228d45b604a848d071210b28b5c2df0f16218c3d351698fb6459e41e875ea2cb0bfc18a516381c2039c01a5161843a087c369515f80e212341ea515d891e10b28adc49701dd456609484e6a2af1534234515583b215d28a9c10f22a301ac03e407f821e01ac202807ea29f048c0a1420b8a9a11b2102c20b01ae08128a6c6630e21452e0358111010145263ea88630fd1451e04a848d0849451604a83832289100e0358113080601fa8a2c447090a10928a1c48707fa0f528a0c70d06de21a443587c8a27f08fc11c8034a27b198c89dc5510e2144e629b86ff081a190489bc5110e1a201489ac87510cd18963129133859609e2898c22104e920864358820a25f1bfc29b864f052244b638687a3108e21ba895c6632253153438851278dfe14dc2068516a24b17a488651238a66144a25ac4b5099203ba890c6d50dbe1bda88fc1330319447636686c90be617b41678250a2371b5488cc6e10ded2b9688c835306b62b9288ccaf306ae346288bcd8906b231f288ac35b06ba311a567caf306b22b3a888d1112227190c60b5111847a2d8a887c70105ea0d4c1a1510d84420b1c12c510b8a661bfc2ab84e10a214426323853d087d441e16c86490521) (ReplayFast.packedGroup 6 0x1f640058246a60f023423e881ca60b023c08480eea6071524296530187020fdc1ea52ff80ae02da97ec429085a0e0c10552fb86fe0fac97cc3c9247b48f403c52f78926074c96f852303fe15d297ac1d9022e490a979c06509ee21ac8b48152a5e300fc07e83f100f14bbe2d48630a5db03dc21b8045013d4bae21b8045220d4ba62a781c2a5cf00fc1f283c925cb48f403b50b19f5210ec85852e38a8e15340c6801b016d05560958154a5c3076c095818aa5bf148c88f52dd8d1e174c33652db82620bfc0c552d9824a074c0d4818aa5af09041808316a50b0e0494252d581f2011421d809ea50f194c94352d38316063c09985268f330a041088798a5a3075c10451058b1a1c4287fc5b123e543f687f847508fe43f287fd10508e643fa967c031024e04a41ee92cd8bbe179436952cb8b661b4a964c69d05d94b1e04781c0a58b101c04252c38de21c6a8e3c38d07161b4a407d1c7048d158e4078562a5830e1c1db52bf87f60f5295ec83d1012144295dc67d0e354ae62ab81f8a56f0bf418a52b589260f72959c06d03c203ba2c5c58b04114ac632a8636a55f286c956c65522754aae341871aa3af04448eb52a980364542953c5a30b894a9632892a38cee18d2950c45b0e214936036924ca53f14340bd529d83721c4294dc1e506d14a6632d8710a52f197415652458586079492252958cb644ea8adc1e522b54a4e0a1812706294a462d48636a51f0dec1e3525b83c201b492d477f83f202743a0877ea51b0e1c1dd528b848e004c1e45289856a1754348866ca2b70b448ad52878b4618da8fcd1f903f14a1624983d4a50710140415281890e0f5293fc30d0da549f61528710a4f704340dc845b016d49e6023813ca4eb20743a987330fbe49d293bd161048149d603c9273800e0f1a8b5c2b50baa1a448b58246a4e313dc0a95223903a488a937c7c30d8949b69328368a4d70e041ee526985fe0d42933c73700f142de23990b6a4cb0b4438d526386f60f22930c7cf0e19497e26386aaa4bb0b44925c49501dd48be25e86aa8f330acc3cc826487fb0ff467952298caa1c42912c65f2275488616880eea3a31d648e841778242071c3a1873f0eba1db40a78177063a487e19e8368a43b043422c80b8a3d31e6c03a51e78e1a478e3e78370870f0e1c1c286d2a3bb01d48e491d0a3b3043c8ebc04d22a14706434881b0af5448e21f91158fce21a2884c16323a1441e04391d8959f019c8e0487580ce4772439c08d243d21c615a92248e3f01a438f486f8392475a436c0ff245d1e4e23a879290d711ec8f3486780e2492a432c1c92441218e0e491e290b711cc9144853857247a203cc06300f101d6031807480ef018c03b407b80c601ea30fc6fd0c3d188637e86208c3b1bf430e461b8dfa186a28cc6ff0a31145637f85148a231bfc28845bb8dae16ea0bbc08902ed09160338244813f021c04f4265811609920bcc08902f105ee044817a879301a41e4409b810e026a208c08d08210f1e03483c6879b01a41e643cb80d20f2a125c0670495091e03382468493019c124415380ca054a0a8c06502a1053e032814e881f02342074413811a104a04ec0870139028604380a0909b128c88444ef8db213ba279c6d909e513c636c84f089db1b6427642678116099a20ac08d08290d0e38083428a2f1bfc28b45138dfe144a423c6ff22450d263808348868f1c041a343458e020d12275c6d909d5210688a8ace907f0d64883483d90b62132401c85b10051ed642d87b48ecf216c3b3482390b6208a41cc86b10cd1e8643587a0802b214c00a482990a620a23c3c8530f0d2076431921c8e3b218c38e47d190c620e23e7c7d10f9d1f0e3e887c28f4b1f443d2477d8fa21df23b5c7d10ed5206e40e881a901b207440647fb903a1fea3f3c81d0fcd1dee40e877a906b211c41a47e5908e1f92412c84710491c8e43a8722905f21d441747c58f8a2102416c7c51059204e3e288128fe31f143f84811902220fa415c81110551e264088788901f20f44074783907a1e0a17dc86505f51c8643287208fa721943e9478590ca1e12386c8730e1921a6438870c90cf21a4386485190ce1c32427c86f0e192126436870c8d8b214436247af909e1b12391c8490d890bee3d782fa802b1c8c00a47218e42005238ec71d002946f603391bca3a3048403291d0a3ff01bc8ff52098dfe48228bfc09322fd136604984d8a2f3024c8bc51718b1245c28a1c0712285109604a8424817b023c05e40b9811e02e2892c06f224909460378250884f0254213442b812a10aa12cc06f04b10956037825484a701bc129425780de095a13ec09304f909d6049827484ef024c13b4279812609e2898c093226109ee049827a8c4b024c31243d780e20f5a0adc06d02b50576036815c810b01ac04240b7811e02da05ac08f016902ee04780ba82b301b40ac415780da055a040c06b0101447e048911e831b02440c6418b8122062a0c8c09103210f6603883d887b701c41ed43d580e20f528afc38922bd452e027914a80ff014403f510d80de443292dc2d123f9496632f8710a1b30c4c86c51f38b5e00d23abc03b01fa1d5c8f947a3908e1e8a92bc0fd23e5055603681d502a9495633182a8a4a7494c0cc81971ef1494e7d4819f1fe5012e025810722a149462c7871087bb01c41ee524f8cae)) (q (ReplayFast.packedGroup 6 0x1ad62a386df0d721acc37a86d52782322435a863b0c7e19047468e27098602ac23683ad0a0d1ad635c86b30d6a1c3442887c3105e0d1430d816f081614aa28cc6dd0dbe3a4c3708ced0d721adc35986d51b2a0d941b3835f1a820d4ca1d85550ada1c6428c85a92886511431d870d10a21f0c40283430a22096c2058638a88b16a435c86b725de18cc205825b0a22464c1a154438a6214dc9148e268a3327044df80ef1a823a5c28c91391c4e198c64493d90a6a3942a1dc9c1137e1b6c38d86670d0e1a04077943b0a6e14e4a20ce27165a130ca1fc1ff285d50ee74b86b90d661ad49e08c89287e389c331943aa87f1acc35a840d0c8250e642788350c35146674b91391c4e130ca1c83450f82203428985190a72102c59680a922ad50f641a880aa877130c74b850d28721efc64480ab25fa455aa1cc16f02e24604596543782de0d12510ca21013227c2a11c09906ba508aa1ac67b28671bbc38d5431809a020aa17c54f0b2513a635f84e90b7550b638781bf037a014c05c446b883e11aaa15c5a10b894d862e385c500ba4d8288ac53d222a2132a14c6690b36186aa13c66301660aaaa12c3a9076200d2a11c1a7232e13c2a10c05701794a4604a8093252123ae2ff88ea93c74f744f1480f901e01e2a0fc6fd25462512a0ec6d50a7e4faaa0dc7f328331ffc27d54178a86505609c936ca8271b942cd9134a823171c3678314a81f04dc27653e18c824f82a06c68b0e35502ea058f9108623e2aa05c433086e416aa04c2b91039501e37486faa383128c8e05405a71215f2997c54d265d11a604a8093250e023c01680190caa11a2951c65125451ebe3d787fb09d5500e2a093eaa8031fec3d753ff8cb21c429fec39f09d526463278990a7f717ec4e553f98b521a0431c53f78daa4faa9fac0950122136c26f852d12114cbe32d932e88d311ac23484bb0775243604a80930c96190448692871225446636a9118a7e7151429c898aa7bb023c049866127b94fc638782aa9fb7151c7ed53ef88fa19c44088750a7db23942fd88eaa7d74c4c424532f812a023c26084689fd309747d04fdb812a02442b4852a9f43024c7ed8fa10332067c7f44fa19fb6023c0498f6f032e3e828dac53b0daa21a442487fb265d44668da91189323025404986430c9a26429f4c40d0a213f367e68f6503323f3a8ccc6e723314f9e2a186e7029a04e427d918709d94f96014801902854f8e26f84eca7c3166412e840d0c4141ae38781be8f7f190c12e83490c3a20d43df4fdb811e024c0488f9520d606847ed53df8d9e17ca97dc47925f54f7611e82aca7b74c9c30e53d98e020d549e053d7909e1cac34c4991932a4a1c4c852a3812a024c95153d58d9e0c624f3d3d513ce192448953d58c7a190c48d53d38c0a23d29e8c70127810c8e3708322a79f1eec3d9472f8c8e21a2191c323233a1cbc4304f9d8342065c7ce53cd89be4cd699a8848a7974d7427553c9858e088412953c785824eda9e2c05701714f0e5ed8bc307362ec29e0c64304ba21448fa8342844f089c11486d2a77f1b4c1148350a77b442c2ab88072777205c2be53b981160acc3a853b78432094a9dac12123bd4ece046847b103908be107822ea76307741a7818aa75f04549d6c1d701dd11462a684510e214eae08a81d901dd4ea624a83daa74f0afc9d3522b84fe48aa9d3c299274b086c13a53a38062050a703c6090c0a381a9d0c5ff0c0617ec700539f8a6a45029cec35906e14e6e2cc85ba931f01749464973a70e03bc048835092cb25cc4b2839d131d25ce1cf839912e54e6621984311ee94e5e36a9395a2360d648da539386b20b648a053918fee20ca972d2e5078d48f608b81091ef50c9623983e9247a0f2a190c3210d720c923ccc6190f314e3e2f48258a71b0b0c1b4538b85860b9a9c4c81b10d14e1e04982c901dd4e161668250a707047c0908f66a70302e433083bca3bf01948ef479b8f36098a9bfc28526fb084c131537b80ba00d29bcc5ab26ef1bcc3694265856608441408264a6eb12042e983c8a6e703b406d8253003a0202170c69305c1076e0ed812b02b94dc624983daa6cf12349b3536f83ba0d3c164836885e30d3c8bc42e985e203641744d118aa202cc0e14ae195c20d6c688536d89ba13b29b5c12503154da63288710a6cf0e241eb43bf8cb21aaa1dac3b5003e0efa9b2c7a5107d4d8e08680b8a6c30e0c1db535f8d9e172a9aec7fb10d14d6e299857ca6b308f418c535785fe0c629aac18703814d4e3218851105e187a9a8c84f106a18829a7c6cd0b8e171402e8385076d4d361388350a6974ce427653498fee1ef29a3c5a30c614d162a4841f0a4d4d0e2a5933ca6831dec434533f902e15ea99ec1870a514cee2d38034a6731fec42f919ca66f202499ac7f709d94cce3e987eaa663205c40c87f5265f216427686b723394cb60fb8580a657128c3238440a653169c2d28034a64f20bc428532589da13ac09b8395038611b40f384990b014c8e2a38710a4670b8c919530b8a6a4c2a990c67f0cfa03bc0ff84cd0b254c7e33f80eea407480c1b841ff83fe07f40774777a3ea1dda98ec2710c654c6e38686b323394c662d185c6a62f086c13b531586b606960f981a4a62721648ce531189121334077530f8b321882986c4910d154c2e26f8516a613019c3ee91eb2386) (ReplayFast.packedGroup 6 0x1c9c1f5900300da415c1ef900928de22140b181b7215d4026038872707d601b482b8591215e058c44247db8cb250aa0dbc1b70e211c9e39383df004e005c1db472787be417439345638ac61f6a393c72720120f7c1f5806b233e3c12393c3e7201112ae39384aaa01301c403590fb201640241f98f028467083c119500b87be009c00b900aa3db097488750fb87be47b42c690faa3db0f7c07380d509a2467e22a90fb88ae1c420dbc0e301aa06dc10150f981fa0ad440e91df0e66000c03a50ef89ee2362874c213159d432e15c91ec88af039c06a84571e56134a863c9ed05b22582862c54d076d3d8e00b93631e93197438849d9937e254c16c8904842f409c10b83df00e201ac013801713b23d242c38f5f07c6402c7ab4f49842e27648628f489def3d8c21b8ef6a18b0f7c0358027002e0f9c1f1900b1ea9417685a941a9e93276410b83df00e201ac01380171eba0fb48058f5093bb14d49f149d987e2409ca3582171e92161c1ef8071004e005c4ec900b21d243aa4ecc217204e51ac7a485870b1241742c189d901f60f7c038806d0046005c0a18313032a1c4485a90c707d2415c4ee90c4a18f03ec036905b218e27760e489dca16b009c00b83bb0cbe0eda82ec3df00e2009c00b900b215e0fa48594f4987be009c00b8f4920ba0fa480590fb0b2242d282ec071004e005c87c900b87760edc32f941a9e932764038806d0046005c07d83eb21de41840e48143062606544ee90ca9e0f009c00b83bb24b20eda4eed1f9243127661ef80270046005c4ec83bb076e48940a149d980e201b44ec83e921f2415c2c4919e93b3276487d905b0b12058c85949d98b0e164482e816321691c7e1f18f48842f01c403582171e061c7c1f990088e3f085ca35807120160f7c07380d50b0e0c7c4ee84d70c063c644ec421787d601ac78383df204a01ac38f4215842e0854391471f8b0e1c7c782546b8aee409a2fac66700e201bc2e985f49eb30f8c7ac5469902219c2a33c5a10b8d514e2eb88e6a837008c00b913b02854ed61f18f548beb239c2f8c5f50d8e17c297cc0e301aa0822837c1c91ec93e667cc906f033e3e9a7ccc1a1032e3e628cfc163215d461e038806d204205847f8502787be409618f850a9fdb198c059846c9e57009c00b865b0cb20ee278cc6ef28cd3bfe073802712553be61bf840e9dcb07349da49bb92d63bec77081991df125ae4b58ee7033e3c624b5c1a1032e3b92495c65b0ca2109a461c07100d60f9c7a5471f80e201ac1f38f02863f1c7c442896b029a0c7c0b0816311861264038806b0a0610241ca892b13763fb449249bb89ba13bc3fa8817134524ae7f6892a934714ec2be496b863e221438f816102c651e4461849900e201ac4b589bb081226741ca853b0afa22268cf84f28e3f0c7ca3c80e301aa221410488c3093201c40358eff0e3e22240b2840913460e54a34892d8dce1374a0d84ee8e3f03fc038806f00da4094810901708e6175c38f8f17125a091a78bc013000a4be277fc8c3063e03fca3c80e301aa2214104807100de01b4a3590252042405c23985d70e3e0924496c2bd0e32409a18fd47901c60354442820911861264038806d00d60c7c78486e9111251a4204839528d601b403580711e2601bc78585d71e2e0c743738f2a863f51e407180d5110a0824461849900e201bc035892d063a05344b58953137651a42048eff1e3e3c9c1ca86e90bae0c7c795d453230d24b607180d5041201aca3e8f2b0dd201ac0388f2700de3c7c2eb94531fda24b2a3ec88528d73fb4a355479910a51e4461547b80e201b403583e71e2551e607180d5041251b41f9807100d60f9c79354778cb21712a3ac07128ea0fa41f79002a8eb01c40358f0307c23c023afc06d00d61d7a874c3e907de43a28c3c92d135227644de853b09ba05348c354738cc21c42973d46d1109485e90c8733048620727f6c6ed067251627eac37b25cd3c8e90b82de9dff038c06a806b03ee0824795475f8ebe3c8c77f806d00d6057c7874f2380da1d7c0358f228ebf1d7c0b181651fa91d7e7f681612039092e125875f02a522e689d88b8a8e3058482850ad82c642b2a37c0e701aa135c32d84d0a8db237c0fb88c8a8d724ac0fb8920a8a71c642fa496fa8a645f2444c96f111207dc4a55469937607dc4a9546780e201bc33d85f4a8cb515c1dd546388aa1c42a30c89d28ae2262461d407110a236446f88d509ba23240fb857f1032200c8be83391185517e2a587109347223c4d181f7129d461e27d918709d5429e038806d00d6413c7a58163214d517644e88890786224aa2dc88511b20534461535f8cc208f49af8314a8b301bc03682fd066d515e038806f28ab16842f954538ffe2052a28c7390fb60fa41e3800700ed513e316862f0bd9513615a8acea8971c7c12351a1a3420dc2a24c20f288f0af41235445894e499e93387eca50701449415443892a0f5aa20c0eb01b60822a1dc38308494f0629187b69d2f08941284e938a1e05ea741c06503a21d426a0c3910da533b6292914690a7016c1de42db811a18641098acf048e214c3ca82db0f8a19b24e0c1bf25d204943db46b5892218a41c884268a331b7436f86e10db633b44df89c11d26146474185690e360d941b3835f0cce1a1c3408d951a8203bc74b83530d6a39442a185412881))) (q (q (ReplayFast.packedGroup 6 0x5dc101811e83f30a340fc87430f0e08ba0fcc28d0135047e0fc80e501c60354038806f00c2126c0b0811f10ee4be41008589032a0fcc86790e522060ad407e925703a21ccc00787590eda207418e81510abe0da40bc8895030e41fa24dc07100da126a175c2d906b20dda101c0e701c603548058591040644ec26841f983f20f7c038900b05d611361f8900885d7039406a8027002e3cac17686630cc20ee20fcd25125f105de02381b700e205dc0fc909d093a113403883df01ce03541f990b905d61342226c07108991276038803b1f4e03cc2ad849d0e86026c13f80e501aa0b9a24ec0711f4e03cc09b9187007612722adc0711f4e04dc8c3803b032a3e6401180e303160cf407280d500e24ec484a921500de01c48448213057203cc8f48262893b1cdc03a41f9836e01c40bb806f211204dc023918701c6008c92b82b50e661e5c0fc8195093a3e9c7cc93b10316425419e937e893b06dc023817700e207e40ca80d5002e02dc226c3f307e242e422c90ae83f301c40369021023e04dc8c3806f0eae42220bbc177089a12740fc449b87e6417a0fcc047036e05941ef807100de01b424d90cf20be439492b82b510f207e224ec49b093a05dc02381b7026e01c41ef80e501aa009c00b82e71a220fc41db90f6893b113402381b702ca22020fcc1c9023e059407d80610e661ce43ac881d0f0621940fc85770ab64092226c177008e06dc0b280fb01c60354038806f0046005c0ca81a1032e126c8678fc920fe02d40c5827f067a11348f8829b2192437490c820f05721e6a226c02301c6062c19e807100de433c872844d24ae1ccc3cb93b126fa437224dc3f3008d11360388023056a0ae49d890d6842f126c45a4177808e06dc0b2803b07be039c07180d500e2008c10b84d128de10bc22687110aa2152422a818d1f320fc407280e300e201b47e0905720fa05dc2fa444d81ce03541ef946f2542134210bc21707be0bae2c682ea842f011c0db8165026e4ba444080e3032a008c03881b7008e085c7cc818d0a8e06841ef871108ae0fc47e04217832a035400b80b70a9a0f7c175404780e201ac0db83df00da3c4c08f82170b1e3c9c0af81c902a21d743c08047089a3d742c6849d01ea3d8a24ec58d0aee01ac038806d1e2607240af81f903423d8a226c57700d601c40368f130392047c0af81510eba1e0407180d5002e040c0fc81950342065c7798f1b016e02d4971914c808f01ac038806d1e2606dc10b858f1e4e072408f815f02a21d743c087610f5a1d6c1ef80471eba040c24d81f9032a06842268ef2893715e4813444d820601ac038806d1e26072408f815f02a21d843d6916700de3cd406a8061002e02d413f844d1e82222c14d84a5093a3d1c43e82b501a11136081806b00e201b478981c9023e057c0a8875d0f021d6c8f7806f1e6a038c011808b0572084c8ef826309360cf40fc818b032e3c6a023c06b00e23c9c07380d509a2135c3468627089a01040238ef308b23d42226c42f0e8201ac038806d1e26047c0378f3500c217d477984591ea211344458f5b1e820df43bf488b81aa005c05a827f00de01c40358f3505363d1c15a810105bd17d60d085f48c4f10bc8e2874100d601c40368f131e4e057c08f81950c4e3bcc22c92791ea11dfe04582130e41189e02085f581ea02722c7d2f90b22163c2a783df0efd163e07180d504010b6e01380172189085e035807105b63d7410b81b700da3c4c08f83df004e005c2fa814d02be052c793858f0b123d7c38886270cc619841dc91f88c4f11d4037807100d63cd407280d51116189c15a82bd1e8e4b247b04627911e01bc038806b1e6a0394030802501a21f643b9878f237a3d0413a8277067a189c7ad8e93069e3c6a447c0e500e201ac012808b011a3d047ad862704ed222e07280d500e201ac00b80f9020a3bcc7a380b90cb60bb239fd4090e7d17d616d821707be17d42a6877f9e0e47e2393c1a10efd0b6e10b806b00e201b478981b70b223c9c0af806b00e23d2c16d88a50df217d426088a30c02181ca3045f5911e0f7c038806b004e005c44583b707323d4216dc6030c16227478c88a2842f0f7c28141b787be039c06a807100d6085c393900305b651d4268946f036e506c78141b787be51bc07380d509ae01bc036806b08fe0f8c7808f331e2206dc0e884f71e4a51e47a2869f0bea3d62a3cc5d7056a040498483cd001a004ca26471f80e201ac38f54758e4e400c8fcc07100d641769da91f91ea10b6e801872700e201ac16d905d1ea23c9c2c891f987da3d7282ec06b07c63c942c893b48e3f1c7c7a542dba0ba400c393821700e201ac8fc94751ea201c403583df07da3d7416d8f639de60bae7b1871085b701ac03883ed1eba072c1ef80f5008a1c44072807100d6009417586a10ca2197434d8eff1e8e09dc7b08f5b056a3d0424185d505b50bae07380e501aa01c40358061004a134c21786630caa112c13b8f5b1e8211ec15c9107050a0bac7a34f6381ce035422e8f6309a551d68018727042e01b403583e321de3c428fcc023002e16342a7814323f151ae036806b1e220f8478a53b587ce4ed28fcc06b28ea3c128cfc06d00d643ee1f18f10a0bb400c393807100de01ac79a83e31e65400e1f89002a0171644a37500387d61c9c038900320130fcc87b500380e2) (ReplayFast.packedGroup 6 0x522627b8f7c9ebb131c3544f518e1e3d447b084911eb9521e12d930ea88f20ac3ee541da88e209a99dc64328390ece2e685c707664cea908d2110d5552160fb875ca9071b3c8b953cb8db24f2aa40c097052d51fe2608592a8fb1ff43b58166a8f713043514373897a1a8a0d2c1f3034a0a141b954798dd21c6aa1cc667287151d602a80bc9e9b152c7a64d41871e3502a31c63f28c551c626386a2a8df208c779546b85a612643555465a8ca19343258c6aa8cb327c3278e3ca8c7190c3208c66a8c3136c2764295a25a0a52221c09910d21f9c221545da8ba5184585853d1639518629f85451c2951762a0853b0a862c42a29c055016d51460f991e6a8971df43e781f306b60d440b781a506e6025c16982aaa88f1fec279544589ca06242945429890a109aa11c097055d4c663209318a6bb4d74279541f87121234213541b82de1452a04c6fd0b3218fca1c53e78dd617da9e0c60318112a460f981ef152147a68f48aee940307cc50053b5808e252a1a4d19306914ebe36f93eaa7430afc13e539b8ab60dda99fc807267d4e4641a930ea71f12fc077520fa41e4672987c63f261d4e261c8842ca64b154442b885f0fea206c9924f59a4661a9a358c7fb104d1abe7ac86af0d621884a1e85169eb3214492888051eb14dfe37785f6a6fb0eb4a155351872a17129a3c6ef0bd94cf69c884eca5e7168497941a783e6069a98cc59b24a14be608c82eea5e71bac2f652e3a2b21b4a8c8c4df2616464427552df8ffa4b763e7836ea59f454420452c98c7e368a961c80510294a8609c86f6a4f749841b95279907a20cc3105257a406446a928c6fd26a148be0f9875ca42b18f475d51f9857e0bba8f4c1f114ad471616586a892cf011c4b351b183e6068a8cfc6df2625461e16586a4a2ff0884163827ca2630fec2f8420783a6081a881c6fd0c7e16649a850fb9d82191475c50f78a86508a4e0c0ff288903d62a789c0808303d402050e581fe51423dfc3550f7d0b8608282e0864b03fc19250dd83a24bca86bc48125b9432624a92ce9de718fc7794d118dbe344243bc35710ed06de32b81b69d27073c749446b8a9211aa117c03d045d381e2fd8e06a18b0b0c9d750b589ba4f9a83fc65b245d1e4e081879290d701a44354f578a963d5a3adc4710eb53fb62a88fec88d31534234507d8c7e4e6a82bc63d28514136167938ea04f14ec9b650258cb24c62805c653268d222e0ef888a921b193c48650098e02507a801c1df25bd3f26029927a9f8318ac8bf4f63858e44c27afcf4b1ebe02e27b0c429084e00cc1c7933d04f53d7e00e801f04ee03b42134f5d8e1e1c6c364834f0a513d6e2ed8f029eb31afc28b4f57830e14aa7a8c70f1e9b061c29486d106a13d2e06c80db04ee00cc2134f4789264c027a2c4a30af53d0639691209e571bec2f785ed059a0c9c24993010b923c9e10c825080e701cc1ca84089e370b0412b4f178b46194c2e34f158da20cda05dc10d01753c1e24882cb0c5a1a2a781cf1728952b86570835306ae2bb2780c7f509d92c3e29a8b0e9de70e7c9cd4ee39dc63bcc32386451c793bce7718eb70c96391a771c63d0c8218fc71f4eb598f6192473b4d1189ba13f2587c5430a822c3a44ec607113926a630386010c163ad2461c6f30b4217b245ccbc10bfe2eea45ac11105dd22961a8829922e5228e5dc889d8c16303a44ac39f073a2eba449c5f90c0e1814704488f9c064e846fe488b82664f02440c21b048121f60ef936a90ef14e48d8479b8da60e1c3c3c5ad00691d6e1be8431081d136611084d8874b01241f685b9074913469618368893704ac8fd44578caa16bc20e863085b70b9c32e82ee842f0454100820905ce0bbc101c54f1e9106de13882a8823f176ca23404780da01ac08f804707be06dc1f58f0904061d6a0dbc04707d6115c08f804707be039c06a8027002e06dc26883b7093506de0db811f00da01ac16d8ee30342079c22b8047026e0f7c24e82171e2a51bc388845521f512762a881c285b701ac08f806d008e0b6c1f38f1485b701ac03683df05b643ea22bc04707d6127408f8047220a0f7c22b919e893b01b4035811f093a1d6ea3d8f14893701b4a3583e507d2416a08fc49d036e011c08f849b02be1d6a3c0c1ab016d1d6e1ef806b276a080c3ad449b808e0f7c3c0849b0a111e0608f804700d64ed4449858709ee0f8c7ab47278cbe44a22c7c53509be13aa08fc58f023e011c0db87810e4e05841ef8027002e0eec1db90b50f0e515c37c85068f0f01bc03587870bae3ce41018f1e8f0f26a409c88b88937126c18f4781836e057c393c11f008e0f7c01380170e4e1be4a32945c8e4f0f7c283404180821c9a3bfc20f28991d769c485808eb70f8c792475784c61e749dc4743863a4dba38fc7c50ce1189e41d86708beb139c369455f8fa219c22adc81b0f99047e0db81370ab61d7c035804707be01b42af8f0f07ca0fa4826811f28e1157e0db855b02c21c7c035855b036e05841ef81370ebe157c08fc0e701aa047a2c7c3e7008d156e035849d0ab6157e4618f4c8ab701ac24e806f1e62011c1ef80e701aa156c26b8f1928a5156e035806d093a3c3c023889309ee161c7a742db88ae039c06a845909a20b6c388449d87d6011a24dc4f7112505de27b8150823f115c2c8946309a1011e1ef81b7008e)) (q (ReplayFast.packedGroup 6 0xd64428880522162f5226ac98112b238a426a8b53081a128c1af94cb187a103425194cb05fe28a437a81f70676160418b8137266113564ac94b709aa1bf45cd86d51c524e541af8b6c89ab25644c08e29296e28ac5048e29296e10fc4ac86fd0daa13549ca835f16d528ae36a952e93032fec37e89590daa52dc7148981222e20e442b835f2236338a4c0c6fd12b21b54a5b8e29130231b46bc939506be336a4c0ce29081a26045198c4703ee4ef464449819302296c71494b712b21bf436a939506be28fa4c0d4b71c52535a4acc9811456300c4ac8bf294573a6ca5b8e291d5e326c7348dab0db24e4a4acce9b296e38a4a7882e9180a256463a8e151dbe36024accbc90db252dc602895914aa4e4c516495996b61034a5b8c0505d20d7c374952512b21b6499f495985fe54c4a7b8959197254043698d8f029a2a14823498193022fe437e898117ae2f1c36c8e29296e2fec7048a53272628aa704cb591c5252dc5fd84a315122e82542c12f02b12606714898115092a2636c94ae950b305c5ef8a8509462f3a542c6d90dfe52dc5428a3127262962542d4b716c21b6437f94af175125be4b7857a930326045aa8981151238a47048a850dfe52dca788a6d149e0ba476fca77081a0d6476f91409c1326045448be3296e38a4a7882e914ee2f0c37f840d09463b7ca6594af1af929de16c8b9c93032a2471495331302289420684a3299628a24c0d533151238a4a9b898114ee297426ac40d0db21bfc17f953129ee52dc1ac911510a20e5440284d52a1e5404a744981951254cca9b8e29099e2f4c36c86ff05fe54c4a7b94b7087e128c6b4898127ae0b64a8086670cd20ba48738e09228e4d1aa9bc4df0db21bfca5b8e2924164e4c526520b8dfe1034251920b2996155452894790cce4f5aa99ca891c5254cc5a9840d0946532c5ab55338db21bfca5b8e292a5e2e6ca9b8bc4aa5f1bfc20684a3299652bc5cf50e7881a128c8734a899c522f8426f835f151231b45198c27081a54bc6444a8989be1b64a5b94d72a66155c54454d789be1b64a9f8bab17de0d64a6b553f8dfe35e4a9b8e26aa5f155ca97497b808e25ea9ebc2d906b24f5a99fc3592281482e299933f0a210c2617f94f72a62540432c830928ee171c0c1920aaa6729d452d9533146554f6242842898e70bfc32f9509030654c4a7b95010b8a171c1d5913e94f7397c6bf8e1318e61b541ac8a7aaa770ce48d55539900a144aa9bc3590aae54d60fb9404aa670d6489c5531828208fc18c534fa7fe19640d8934f06321b4c2d2913e990336341ac8c80aa5f52e4885552d90121fdc2c7552b89c252162ab917c94f7373c53d849f29091afe20691270a2a1afc2aa861b0cce51e2a94c3992795549e1d885c89ccb39942a08e34aa4b0b645d15523843217caa90c22d052d520e247842686131964a84948306120c2ca12551f8cfa12dc351548b8b421722391c59b26321c8c12d948aaa3b1964a33550b8cb21732a0dc555283538a6714950a887f137c2068399093e10fc2754cf189be30746128399093e1034678843f887e546e3f287f8aa2f1b84a8b55198aaa50d2a8bd3390b1d5456a8a864f0c8231eaa8ace1b0c86317aa89c4df108d54460de81c1021202e2a87c4df224d543600e8033076d3ad63fa88390dfe1aec37e8eb509d53a6e37f86fd1d35542ea85853d0a66384aa85ce150a6e3952a84d4fb22e6171a9bbc5a126ed541e6de853d1ba15316a6286410c86318aa82d5050c82190c63255059c6a193c64b550397ba180c5d855018b4e1694a724eb59c5a0e646f6496d808e25b263eceb50c7a190c63e4cf18b1e13ac29d8cf0a9ff1bfc37e8e5aa9fb1b8436e8cdea9f71b3c2d394aca9f313749e551918a6a4642a7bc091005652b2a7ac53329e748242ab933ea9e310a4a77c48f092251e2a76c35f067553ae2cd86690c391356035807101aa039c26a54e98b9205bc8b944d589aa1022a73d4db03ae06f2a72d4df006a538e0c194aca9c3036c2ba54df86120c2c01a52c781224b1aa6ec5a704552a1e10481be94df1bfc42888052412145c543840d14dd536e0de81c102120822a6cc6ff0dfa3aa2a6bc5572271535637f86fd19ed4c6e430931aa9a70afc13b54d181da15d2a67c851100a449a8e0c53d238153361c18426a997155c99f910aa96f52dc32086430c7a31b2a64d4c91d4e190c64954c98c7a192464854bda97a190c31e8caca98f531c320864318dd531e655864f1c9129ce53984a3153d5316648864f1c59530e0b79126a9071714a4185cca98317cc2f794bf892a0f529bec65f26f9523e37f948ea97b3b043248caaa97714ec2998e5a8f371bbc3cd54b7a96e391c3278ca8a9732024401917ca96f191c3248c6a89f313e4a5ac80310113ade75b86490c8a327a75bceb70c9a32a28d8c53f236152ce16086a4a96316b436954af86b25212a56c351059209daa55d4351be952a624886a8a94f196435154a58c8218fc70b54a389c231c258ed4a30a6614e458e54a39caa14fc58d54a18c9a20e2a4dc5352935527e26f949d89ba3a12597c543165d526e1cf91909c5714d42a08e2aa9330e7c1ce8dc6a92f192ca4ac39f27952cbe29a853b165d524e02e83baa92305bc12d8350a91f137c9e553eb86b24faaa46c35910d138a629a85410a7638a2a45c2f306a1) (q (ReplayFast.packedGroup 6 0x17bc35481110f8e10220d8c28328c614ec36c86e906be137c0d8830929ce05bc4c68a4d144a0d64537498d89be26340fb8bc50aae482496189a2931b32d46b689878aae52e4904430989be143429d86d905fe04dc09f84ed131a05bc18441b18a1a14ec36c828303661ba417f870f2a3e06c418c917302de05fc4c6857506c2163ca1a83950f8e260424c84cb29e6261c4b949818d5645bc20447c7a38e0f720d8c2ff027e06c4184d4ad06a200cc273822683670d7c3328ee30e2214c42a5898102de060c0bf815d03662f0c5eb8bdf081a29b43e38815061229e454184a329e50c2653d849909460c2488b91ae94f7532c2c081f71af929b6402882f0d7d06ce3328711130205bc2a5853103662f3c5fc8c17094653cc5f641b385fe1994388898103620c64116854b0a623b8c0d98bc717ea271637e86d9073e3bcc41388250ff6213c27584dd190106ce36c86650e2226041af81b3035a05bc2a594f10a623b8c26f89c5224e103440488072322200c40b8395073e29b45398a99241628ba539c1f714a529b6858858094a73644a428cba938b28345cd8b530dfa1b64a5794d706b21a5c8a0498d8fe61fec40292091ada110463049818cca1c442a5894b85fe1ba43d0d4ad22e60d44019822722b20c62149c39528ed0a2e1678e9685070a2c5ec82ff0506061c8b9916506be0cec14582830a964ffc63e818706be0bfc8b9831922ca484c1a882c904b652b4012953129ee53ec37492250da6145426d8555052613569b192f5037d0a4e1848be116aa0d6453b836f0f921f2c3e687a11006206c1498097037e079c2be853d14da38448be8cd086130ba46b58d89187632dc5278d7d094629dc0a6904885170a0c0c382ff09aa0a0c0c394fb05fe0d448b983190a2a1c5c36984db051604dc184894b1d5a369c64b8e6505b20d6496f84ec92970a0c0c394fb05fe0d448b983190a2a1c5c36984db0e320d7c145813722ca484c184833b0aaa28a435787e7124315045e447e78db213b43f987fb0ffe11045168c2122fa320a357c2e91b5230fc65c8a551b1e3694a92814d0cd2412a184c283030e0bfca56802518e60c2228ac54b0a563d847af8f4b01d62a1a184c2ff0506061c145917322ca0c24a7d835f0676061c17f9173063204dc29d854b0dd21b4c38884db0d5e13b42aa87f5102e15ec2be851503ee29ca28acdb7094635da184c3090506061ca7d82ff22e60c6409b851505161f9ca5b835f1242252c6148c8b146a053481381f728f9252e37e853b0db20d6422091410ff60b648138e98924314ec36c854b0dd21b4c38884db0d5e13b42aa87fb0fea110440b857b0afa07dc51284a314651f9e141854b030e0d7c28a82ff051645cc18c81370a7653ec28286e90da61c4426d84ed0fe61fd43ff88170d5e15542bd87e714b632fc8be8d948fcf128c5cd46af8a96061c7a8852a8a2b0a0c0c382ff09ab52b40128c7288831bf4321948c86130a0c0c382ff22e6459437a94ec850748941418c0305062f6426a82832a0a3a6c71486d9061232344e28d9912960d6474e93af1cf90c2617f828b02de0c242208c651936543c404885922360d7c61044418db254142208e391ae20d649d78e2288831b64a878809101a216443483591b56446c1af8cb88613541417f828b02de54c4a7b8921131a252a141c28317be0a0c26a8e290db21104a6289cd192236744a58a5306b23aa4359919d10ae0c2475a444185062d84220864f179d110626a828308822ea44c08c18888323b44a5428389aa38a437e82832a2a2a14220899f061229ea220cb5517862a14a8a82ff051605bc22082ff129e0a2c0b783091ab2127ca798d7c8883103437e83590d5e110436a8be288830d6441c885110d245043e488050fce0a149ce85150af21102542c8d512950a0e14186411457190c5a9494b8dd228aa141c6fd09aa0a0c4a58a8509aa38a45298b58950b0a0c5d04a5386b21b6452989d506be4e544944a538db220e442b82ff27fe0a2c0d88319030654c4a7b86592a0244fc2e28395070e4f2c36d84dd233a3a124a5c6e911b628aa141c6fd05fe1354145816f1c520a0c5cd8b5306b20bfca9894f70cb2252a515c2ff0516060ca7b8309269d252e36c8851291e20141ca92090b8a261ca80428385fe1354145816f1c520a0c26a82ff29ee54c4145816f1242543c40488591c52252c184891d06be446c47d494baa1e202442c843f18ba446c1af8cf09243543c4058835081a19648c883950b8a1654a80861b12b20c7a141c6fd0db2543c40688691012216421f840d05fe54c4a7b865905060d644a5830906be248488d89609297252ca80935123210a2e32c95088507103436c86fd05fe54c4a7b865927fe53c4a84816f03664644a878395101620342e2883510d21654a80862101aa0394141828b05ce3eea514c5a11e552566333855528f1135626a8c0309aa2f6426a8bf31c52256426a8e9b145252dc5ad8e9b0daa549499f8ba294531b5417f94b71c6e32646d4835910a22014a87816f06be45cc67e83190dc204dc37b44d592b252dc26a8bf916c22ea44c0c6ff0daa38a41ac939510920d7c98986df19d513564ac94b71c521bf44c084d517ae1b545148c631ade4e541af8cd494532d642518ba11512284a26ac959296e38a426a8bc316aa2e7420686fd0daa) (ReplayFast.packedGroup 6 0x79c08b8809261e1d3c205866708ca17bc1ca86af06e21f243fa84ee901320dc3e7939d17451f9e28a81b117b21bf436b863f10921fdc2a586e9030e0bfca73861f026e518228ac18703620bfca569173005e459419c91fb12961f9c28a8cb906b230823f3ca5506b228b228ac1870dd2187c26d854b29ce04dc1a8870b0362202428a85550fce35c46c7839f12b705344964809830e1ba430f84db0a96539c09b8351295a08a426c870b03624a6440494790bde15543f386ae9013152c0c386e90c7e199c404494b98ea0d646c0489983b60564017830b29591bb63768844908f04dc900483380b244ca404d4e706a2187c09b825b09b64cf43a7479b9d6e18f4321863f19411d3e2cc861c8c3f4efca56457f8dfe1bf475344d58dfe1bf474f44bf8c0e2d42230c5f91ac5114e08781c28363140c22981b122760a0c17f836129ee15fc30f818302fe196c31d8bdf297611840b786e90e9e2fe436c816f0dfe13541ca84be8e9f364c6ce85571011187e4a5857f85fe06c42a8835f0dd2061c20c94ad06a2539c1b18025044e4e1c09b84db015206fc0f38bdf0a7613b43fe87cf0ed615fc9ce8b608aff364c65e919514b110662b884190a55114e0d8913b0cb60d7c14182ff29ee0d8430f853b0a66114c0c3818302fe15fc54585330a76118442383a7075e267c72e84e70f3617e472c457f933e30fa230c6e912b5114e30f85330a761c2c17f94f703620d7c3748283295a0d4401284d9044e08a45eb855105fe539c09b836306a20d8489d84531b0629fc63b8cdd1c9a05340fb8a792739114e61f825b0cb618ec2a886e90b32114c2aa87190e9e17bc23081bf03ce20cc1b887c90f961f344188767103618742bf868f1ca22a0c8ca8ce2906736142fc8d8888a7096c31d855128f214ac33384530c3a06fc419883703ce1d9c3e783711131187e1af82830c3e29b40c3898d151705bc53f8cdd1cae261c7264a89a96a13ea4c6c6d714da05fc0c1818702de187c1b082ff29ee1bf40d8913b0cb618ec25f83a7075e263418f899f0aae26724c6c4e70dae0bfca7b86fd06be1e6c5eb898d17aa482440688690882445c2fc8c78897f1ba425f94790aea036c2578493091e30ea25fc66718ba2a2c25f8c61187e155c18f4a6d8c3e0d8417f94f7036244ec2a8835f0dd20a0ca56835129ce0d8c01284d9044e08a409b87a117b630fc37e865b0c76154437486d71512155438c874f0bde11840df81e7280a445c2fc8a6d1b092a262cc86d70c761544a3c852b0cce102c229861b281206fc41981e70ece29b444ccd7d196e4654527474f8aa215c429080ef0152119230fc36105fe53dc37e81b1227618ec37482830c3e05bc0c3817f0e9e318c44c884712b73174a3c890b891e15d244cc499187e22644ad8a891215318e36c913b0cb618ec1ca8c6309ba13ac9e587f3100a4824639cd9b06b2323a631cd91190a4e4c74648478aa22a2c2329479015215d42498c3a8e9f187c0bf8183030e1b641b082ff29ee1bf40d8913b0cb618ec37482830e9e51e4333884718ba31845458395074e0ebc2738c630dfa08b48b0907d006a20944aa890706b2213a631c5990db20bfc37e8319026e13cc3fc87fb104a20d4434907d0c3a0a1c5ac4c61893230fc4e8895527ae241a62ec4911a8210b261fc4af271d211e333859902de1b6437e86e9108e155c25f895308162a2c1ca85990b1e523c3fc8825106a41f430e828716ad254e9858905a87a186a25fc499095e12fc07789bf120a4f5c4a94a8b8aa211940548c3b14f701c4925484789be211c40588350c36102c404c4df108e201c40b88090fee154453d84ed0af60e5409b849908ca0c64057824122c22a1601984e68e9f06c489d863b0cb60bfca7b861f02de061c0bf835f0306154414185550aea0c7c06d84af0926123c1048a8518760e5423083a7075e070c27381370f362fec27986d90dfa1fcc3fd87ff10d232042fc874f09ba45f45454c3b8aa2119405792ce950b137c42388090fee137c276858f026e0e5418c849d00aa4b3a30fc36105fe53dc0d8913b0c76154437494ad06a2539c1b1802504b6089c09b84db12962a14a3c852b0cce102c99e861e950b136c2a885550ae2148407780a9097e06fc23281e7072a13c43fa93ba94f754b4a894a7982ce1d9c3e54a73a8de2122537c18729cd06c60d8850294db0d645aa4a538dae103437f88512206524453649c5881a0e7c2c791910ff205bc41a948706a120561cf94f886130e7ca4741b3a8c651920d8c35f0dd20a0c17f81b3061253c43d0816f03b606c471494ff2a2a2f0c5eb898d17be10345368815138a0d6442886d71da2289666e8a7f029a39324e2ca2718e207dc2ab857c931b32dc5278d7d130f13844c341b18dd20bfc14181b306121e840b781b128ca2f3c5fc898d09aa0e7c605498d9b5e364c1cf952d2411135629d858f291e1fcc1ac88052412321a0d8c53b0db21ba417f828303660c243d0816f06be518c0d884d517ea0e7c4e2822d063204dc27987fb174211045ac44d58a761b64206950f14da4644404880d102a0e7c40184d514ae110451744d589be14ec36c8a5314e6268c2208557190906c614186e903660c240d88bc686130bfca7b8283030e152ca56835106c60d8400e8025006608a426c8515077a15c438c84d5270e))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc40081bd12031fd4a0747a183621c8e2a787108987480409b84ee82ff1f843f540af82fe02bc26146db8db614d429b8e1e8db7397c2a08e308987106426185350a2b14dc5e144c397ae06ae2a08bc6815f05fc39181ab0a6a02bc37792951cea17e473d40af936a0d8c20c81b10a2a53dc3d084c3252a1b4c73d8361190602bc48041ab885e1064545841913aa0d8c0d8851529ee0d7c4bd87a109861b4c35f8361190615542b694e5271245840d58319072a04dc36d4723883206c428a94f70dd21e84261872309fe25b429a89668e471ba465f46db9cbe3a1467d895b151d1afe1b084b1285e06a452a4283873a372a10fc39f13a105fe10f81b3083205fc3748283131a244420c86e929b21bbc36d86d70d7e1c8c4e28bd28e47362c70f8e7506b2103464c885102de1c8a141c6e929b2318c6408e5f102a3a120bfc21f12aa0a0c0bf891198fe3084655417f92aa087c141898d0dfe06cc0bf86bf9cf236e47248359292905fe4aa821f050626340d98419036253dc36b854f0d7e27146bd899908821c443d0880d0cca05bc0bf894e8d7f26346c58e1f06b232e43d042838362153c388866509fe0d7c20c87a103b605fc0b794f70506254c4b28911184a321c4b086e71462155435f4965876a0d7c20c94f112ca27145a94965983e31c46268c5f07361034513814d20b10a0e20c87a102fe05bca7b828312ca137c2708e4e92cb06c42a787110cca13fc1af86ff03662594a4c93cb06b22ea24b2ce4f135a33844b086e70aaa1afc540428383660a0c26f84e11afa38441ac8a52850706c42a787110cca13fc20c87a102fe05bc1af86ff036653dc36b8283138a2e6c1ac8441279620344b2894f8a2615544b04283850615544b08983129e0d6464c42838a2620342208cb71afa1b9c141814d149d255610f81b30832255464094d91cbe3a1440a8e3092ab10645ac81b3083227944e68989133e25544dc86fd14d9279620c87a102fe06c42a787110cca53dc4b08555083227945468e8109ba396a546c41903661b5c5d0835908822f5c3fd84dd108e38824f2c1b109fe0d7c0d984190dae279438286b30dfa53fca6a8eb51d022a34400917a93cb06cc20c89e51b3a396ca4c83592795279620c8ba10dae11043fd8359036610645eb8847279627461ce8dc092c3153c990871a92a7137ca5149078dce491a10fc21f120d02be0d8817f096216b4a7280af12a615b40ff9389093a016c0d549538e3650bc34381fe920317e473a421fa52a087c37486ef120227b42fc89e492031bbc374929512a625840bf81b129ee1bfc480498d89be138472949018dde1ba489d863b252a0d8438b89010962079ca1749618dde1ba40d8913b0c764a5437f94f7295a0d841b18717004a12c4a1781e71202254e65685f9194d240636b8a2d131a36ea10fc1b1227618ec94a86ff08321454a7b86d70f42130c480821f12c22474863835918dd087e0d894f70a2a10643d084c306c20d7c4bd86d302fe05bc89d863b252a1bfc2588c8329ca087c18c8137035250bc2aa856d271206ac4a9839513a231fc6148c8b12b628d24a9ce7b1a162a8c4a98e9899070e1c1c881aa93a31b4c36b85ad272626362fc8db492f7050452a4901836244ec31d9295197e13fc023897b12024e4c9da4907883210bc631929519061b5c4c689cd120e25544e886fd2725318e3748a8b8dde2a2c2fc8ea4931b06c4a7b851508321b5c6419295131a130c2178cbf1b423204a6c8ea91516397c64a8e8508820b6442784dd0ff649ec3d181e718c532fe369817f083253dc0d88361197e0c648b08241003e01740d594ef085932fe2588141035250bc2b684ff27124a340d544c382fe1b242738027070e0e3c1b081ab8a9e12c423281ab015250bc2b680ee8963130c25880ee931b1e843748da129b2263220cc1b129ee153c0c38569295a0d8c7ab871106c200947a89181083203ba65ed43d224d32e60b78c9899371a5c8dd4c998dfa14dca6747878b561e1a646c53b17ad320ea649295298932066d08359192931f6205851098eb0e7ca0e8ef298df1b5c8a04c658cf650d435292450d45318e32684ed09d604dc2dc94810939318632686d719ee3a9c88d9395252a215c35d8e2d0fea4ff261dccf9252a3352423c39f14e6211c2794c21938a31ba545ceab252a38c23abc2b30ead2a260828693056e46ea53cc5fb180129ce36b86fd14e529b61ac881494ab0cec18b4a2d86b249849ce498d992a4e4c755495389be252e37386be836306c428247e78676459235fc14d05051ac61cf839d1b910d363588ef285072a2428941b1869a06c41418bfe869b0d340d88c028c3f10344a94515805e538a1a6c1b10a2a1f9c30f834d0aa2252c298816f0c7e1b5c4c68a5506b21bf4220884f101a20d45e486bf17e51f9e28a81b105fe1f9c714894b145a295664689c518c928b631f898d06b22fcc5298bc8931b36644e28d70929738a431f8e551296294c70a47e783621f9c5ad4899815e12723f3c1b10a2a2f645d187e7101314d45f947e7a532301437e86d70c7e4e4a30fc6e90a2a0bfc3d045158a2a06c43f38bd90a82187a357c80109f5187e0d88b5b030e0bfc374861f09b60d44a568229004a13641b0835f113206c45e4854b030e539c09b835104b60d8c374863f08324a644b980a9037e) (ReplayFast.packedGroup 6 0x3f740cc8fee9fbf3fc40cc8fde9fb33f640cc8fe6a427482c6078c1b0bf23052905d20b181a17fc604520b8bf618146095209807a01da900c22704e9476e0ee834f25a546c6247943aa35b089c8bc51a386fe11e41e451978c92191462a519581ae03ac2694efd890a533275bc2f5068933e675b8cf91df90b7604582b305020b728c9c113258945ee32b8722858f08841638250a24f3c9c027911781b2454288ac10f0411442e246838907b9440e2ea94490f2a20b430750fda6120f2487cc00d00262b3a757c6531d5d439e2a385690a5143960918158a18f0b3c12b50bf83c2056a85ec54327ed3c8e07e8f2300f142c62ab935aa15b19ec2f650a188e212a284ec53f2809414e2a1813909e5411e36685290a5a0e44a414fd38ffa1fd43e7881706ee51ac2c04f61891e1092211c4230a4d3d7e02e8c7a9ea3464c2894f4f8a822134a8d91769e97191c5e74f458c7a19045e841d383a6062a795c10524811d36031874c9e1b320c8bc43a588620e92772c11300d607949214edf88f20dfc1e34ed187ea4a12760c27904ea08a43184ebf83a249c275bc16502c63f4a75ad0a1213a13dc80d4eaf8b4618ca756d1ad0d4d3a9e33b86a49d4b19dc319469b8d364b3a74fc0fd00f1396e2d48e5a9d3b191c88a4e9b8d921c5c9a14e8da0a642b47a74a6f8a9629ba742c62d084d3a0629e8f449cfb3d240d8462381ce0394311868a9ccb13dc00849198b4201c403789189cb7195c98e4e598932102265fc35b23610b8615b82e098e315546384b2f8ca232fa184c63f061110662a584188e9f18fc3a74b1d965e2c72235c65508d51afe2a586be846f198411b41f981e607e272ac067242d393e37e94129c9b02349f74e4b80ca476a514c6fd26a5119e3758a2888cb119c387846490cb0fbc01f80768023058c87283e922ce2194008800325c9392602791a29c731b5ca504e378a6e21226ccc5471b3138b602d91750285388e85f8433217938862d583d49c3707bc6ce4e158dd24992708c04d0101382631d87229b5719646324da58cfa4c7a6cec53909be04e4276919710ed36662b485929b1f07cc29f857c9b1b363476086471c91363631e86411c9536060288082950f02440478a868eab024404780d301ba1d524c5c5350a82262a6b7c535291d33e60b2815f1e1933de3b7873499e3179c3694cebaa0e14ec2a08dc2846f169c11b85c699c3074c3db4cd583ae06ea669c2ad055e0b8c13e4c1f847e307a656c1c3037e04fc6564cd185fa4de2148c25d052132fe33a86329973321c3544cb78c9e190c6bb4cad812200d2655c09101260d42654cca91cd214f470f4ca98a76150471c4a8781a603745434c7b812a31ea653c183027e0702649c6590b8d12ce25994a8992314ec2c04c8b81a6037c17346bf830a1afa643c0ed190d322615f8274922b0c0c48a479181d21e42643c0db05cd320e17f8316990307743db4c7b870600d2638c47b21f931be164827c98d70e3c2124c63866e31860f0815698bf139c094831698770b341294c2989ee3b92423c54b09ca061442394830a59211e2a588470a52109c0c29162931b2634a4e8e5e984f06042944c1fa27e28c460f4c218de60c143694c1f827e0c5a547c82f0c392a3619b8a8b825e1b4a33cc6370cf209d2540c5c70d9e16942d3831914db04fc01a4a3186020c0c01a4305860a28c2529c057243928c61838034944f011c46649e5859e094a4e8c06721f1273635b84ea938b07dc4d6c53d1359245e48b94da935b127c2c0498386360c6417e833a887f190421f497b86a6495a4b3c23d055d252e02d894b076d256e2a581810a59252e17e8386824f049c09486d292331bac2f9491783b206f248ac7b70375211e2a585268eab08240dd471d83fe03bc05380f48d7f139429445158daa500a266c4e3084d105e8ab92fd082e457225cc4df0a6a255220cc1870a590e8e34d871a872f12e426689728613166430d42f98bfa3afa0d5c6090c0a2efa09ec4dd17c902be17f813d015e10640d8868d0a9e0d7c38892950c760e5c17c81ab0a2a0c246358c25073e545a184c5350dfe1b5c1ac8309074514566488e2d0a8231820d5c54f0e2218ec94a86d70dfa06ac29a89c516a60e8e1ac939510924c4c36f8cd28357153c388863b252a1a345ac81ab0dfa1b5c1ac93950882211c61d42f98362153c388863b252a0d7c20c86d729fe0e8c63d82f9272a33821d1c54f0e2218ec94a8bd70d7e14541d146bf98be307c206911b10ae201c418930f04b60d444a994c287471b5c1ac93950882213c668880d106a10342fd930f19be096ca1a941b06a10e5e5ce8ba908322e8494a89c5173504f63cd80af0362153c20c813d12b50be670d85371cb504f64b3813d05f214d43028ea685f304f41af86d705f218142bf8d09272a32a217cc13d0c0a36da09ec967027a14d43028bfa85ef0cec18a413d8b321bf41af836312ce53dc37a86d7036206544bd86050a32324c48b89151232309c26f911b10ae1fd4425858f09da0bdc17c83a3072e04dc38e83190eaa32248b9813d02de252c35f497b8dfa1b5c0d886050a324fac5d5494b8aaa252a4b6c4df09ba36324b3c60517c102be17f80ae85070e7c14149658ad24d0a4adc6650e21211e3fd884692ab54e4428494f8976141a488c53509ba1b9c0a6894b09f6)) (q (ReplayFast.packedGroup 6 0x2440dd813711361b5422093ef27ba25144d788d7225e244a220c287012623ac59788ee850f11040d0801901ba023c0158021005a32b42a8889b11f2232c469808f012206ec09b89b71e7e00640158021005a32b42a78551050e0d4c8048641114219040478091037604dc4db8f3f003200ac010802d195a154414383530032023c0158021005a32b42a78f3f201202440dd86d5107221a43e487fb0c4222448d789a48c4304dc9f14287803200b41de9009012a024c49d89411272250c26f839f0c9631d420690db279608b4143890d11f911060d080dd011e02440dd8f3f136e04dc44d88f90daa4f74310893b128223f44ee87fb088224d2310c1a100320374047802b004200b4656855127ba235c79f9009012206ec4db8137113623e436a86211212240c4ee87fb10d20d4c47f46218342006406e808f005600840168cad0aa24f7446b854f1e7e402404881bb136e04dc44d88f90daa0d544508621279a2612450c9a1236a271a310c25d06aa068400c80dd011e00ac010802d195a15449ee88d71e7e402444d88f90daa4c9c06e80950126103404781a1003200ac010802d195a15449ee88d7012206ec83586210b2a43642e341a1834223e437a8fdb0a09223688d918f221d068646588a10342223479f88d31152037404a809111ba23bc463888702e207bc206907091070974441488d81262cbc4754883812a023c049809101323edc7ca840d02e225120d0d3ef01ba00a400c81431e7e4f740d088b312123e647d041a181ba228400c802902863cfc06980950126068444188ad115e22ec455840d04ba400484b816522a23d0a0d0cf3f01ba023c0488fa10342223445889af132a25144898139013205c47b348b19e7e3cbc2068b5291434cbc47c889f8dea141244dc021011e00b400c802b0a62228444d8cad116614dc299889e9143023c04889b7037622842a185450a7e261499789a4914322c42a0853b113f22bc99788b6913714fc29c93f3265e271a44bc8ef27de2392446c8f90126225c446840d11424fbc44d41a1812a023c0489253127e41c40d08f9a9137226c59785fb113d24fe04a808f0122494c7f0490d811e024c94b48eba7da23e246bc991121a2d4a06ec0dd01a60824100854f12a24ffc46589df01ba034c10082090a9e4b1c09b893f0e0223e41a9895d11ae277c06e80d3041208042a792c7026e24fc1a98951265e23ac38088f90daa255c27684f30d6e257e2db93f692af1fec704886892a3277c06e80d3041208042a792c7026e24fc38088f912a2255c1a9895d0c0a274c4d985190ded257636a89c9134e137c29a84ed0e221fec31d886892af23e44ae860512bd25464ef80dd01a60804104854f258e496447593ef27ba279c09b893f0e0223e436a8a2912ae254447f912f89be0d5499a4a2993be037406982090402153c9638137127e0d4c9f793dd13ce1c040f388f90daa1c343e78a2913660bac4814a298e020d4c4f386d510921fdc514870106a61b5438687cf05d62a1e28c93f694534fd4276493f9e7e23e449d89410dee1b7c49f498b86a649ea475c98b134214dc4c248cfa7de23e436a88dd11de23d446388c104ba23ac3058355119e4df4469840d225e14dc3488a2893c74f4c47c49df9fb603740698208936f0084047802d0052006401581430a9632b24b1cf3f128e277c29986ff01ba034c047809112c6082454383530376154409b89b713361b644ee87fb10d2243432589e2920b103432089050a210dce32d83729ff30a241428ff881c30384016867b0d46131c1ea52918cae4a42547c6d7281120b636586cf0bd91e7e148825d151e1e7a309c0390c26491c416873ca72719249c9543da3ea443a226c3eb089923e647c86ed287a512679f88c6a87b037c06e921e9fbf023c04881bb01ba034c104854f258d3e7e29f83570e0207cc93d4f99928209744e74f2f84ba250420689389ddf067c7cf4eed9f323f7a774ceed1e5e3ba41408eee9e5f0a141448f2ea45f14fc917541d81be03741b453df8d964f7a934cf6b0b723dd291dd1eb07913cfe049809124d13cb6435923b1d253bb67768f2d051a3cfa990c6ef0b524c821d9c65f0765506e32f85c4a8271bf432085451071500e37794b0967f2c9c29d8b3ea7fb14fc29d8b1ea7df024c04a9286a7d709c40db82ad021602da9ebc6fd0c7a4fda9dfc35d0a7e20e29dec70f0d454eee399807488b3116497f53b584363d7a9cec27104e609029c7c6510cee4e3c35153958cb2529c9c7d2c50d494de68638f1b0d494d6e2d493538d0218ca9a8c1e50ae94d3e380835322814d1e16691b704a2088c18a5303824e00d243ed30310fa149a148c35505214cfe1e091888bef1b4c2fb832d844a0cb299ec26d06a14c8634085ec865b0b341968250a63f014c05e531d8cc208f4a3353138cc2171a233c46728f14c3e3409478a617107c7ab52fd892e123c97752e58dde1a042f752df80c601940348f12a58b4914a3c528d80aa4d8a8c4d17709ba4622942c4e127d12cbe2d48b2ea4e3197c2e65265824a04a429446758cea4bba7c9c1a1032e3e4a930c2b52497175c87e4f5b89023d6a923c0f300f1490e24383da8e631cc488752418d8613f2836c6d90a8620e27cbcf97033e065c7d24f979f2e06848364fdf9fbe3dda7eccfd91ed9487600f8080a42f) (ReplayFast.packedGroup 6 0x1cec8e7882b1f0e3db42f48f7f07e61a3c307930124d13e1e10882b9048d3cbe08c8f7b1f0e044477081191ef604547b48f2f1eda03647cc8f771f2a094a7ccc1151ed2044477081630392022c03181191ef603c41f4801109ee48247be8733103a0aec49f4f958066036c1ee4f8788e211cc7a1cf7922163dda797c08b0572250c4374f2b85660a0490f82629dfb13dc111415583a2073c0e58f651ece05547b44ee58faa26bc892910d1eee173c1f583ca9c330b4c24c81e707fe046a708cf7323aa3daa704c61504f93516035811101dd33ce15a82b91ee248dc7b74c99928648f2613c389228530861c3937a95133dcc1958f64945307140e481c71eca3d9c095815693cf1a4c49f49c987c23dd402883df01051836087923d1dc2276c01e89e2866b00f497d422382ba3d9210bc21904460c62082c01d00660ffc1ea80db010101fe23f83351ef901261bd89db08e6008403f82170b723dc408286970c1a175c7b682cf00920f1c4e484911ef223ac99983a49393043c035924d01de3d940ec9488809316e4024837b0fae1f4c1d28f790fbe1cf43ee882b13b6278c770807f042e12447b886971392183a4f1c0ff00f127262e98f7f0bae3db4167806f0fbe1cf401092f11dc2043c9d6460d93920f2210bc07f058a075c10b407f80fe3dd41bd89db1efe07b42e993750d1e3dc43ee916f105649a430686f51305277e08286970959276e1f483e11dc2274e03f8f74939f0a0416f49cb86563dca4e4d4470c1d271e7938f6a93570f7c1f389aa93670b1c4d7c3271ee526ae8af8f76934f0d2c06d82c90532229417686150d061a343358f7e934b022c87449a19ede4dbc7b346278226189c1ef8cf28c4f1a4415e84810bb6189c2ed848123d61e3c1e489958026047a4c8c105057a0fa47ad49859eea25762238efc92af04040e58278866b11e42398f791ef60254772419383263dbc86587950f8a19b430a86191ef214948b641938926079403582c9270e0d3c087888b1ed207247b2819325c2076c28f83351272480228ec0bf0baa432c3ca87c5128a185430c8f790a3a45b24a8c6910baa008415a8067041a002c009800504263dbc164827704fa09fc1a782df1ece1eac8f5873726ea01e47bb8ee112a23df424181cf11c9254603882c90926079477293871ef6043c23b8a89038e3da24a2c6910baa0ad433542798d22175415a88e5011602240058f6f1ece45ac123834f059209fc3ca82790f8a185433648e5856a019c567875123760834109881104fe3dbc33682f122f218541a594ac8fdf17542af88e48a3b0714066849b09320ff491e8f69038e072c3f743fd891a01c434885d5056a4e1c7b78213219645ac3ca91cf05021f143998f6b0cda1854a0f84471eea4bc41fe8ee0893703347bd81ed1eee126c28e47ef9efa14947b3451d871212343489147085a10bc30a84a9251220443f7449b9ef607b47bb838900e2175406681c500420ad424d8f67039a073c7b28f7d0a421474885815702b6006c18e8c21049216a43ca90470fe210bc795449b8a4a3df40e88f6509363dca4a1c477105311d4407cf7f0f4f1c647be455f8002002c40742e1811a11c43a441ed8abe0b842e983e7056e1a4c23981ed0f4e0f220f6c693056e174c1f3847303da0f2c3d3d4690fb907b634982b70ba611cc313837b1eea004c003800d0d260adc082855f05be0d6413f85d307ce11cc0348ec31d8a1cdc3c7882900f2091c3078ee11eda16d4326805122663dac1408f6f09b2185486b87c50fa21d4c3f48f2b095a14f40f6855d2809157e2e982b70d2611cc2af87a6928307140ad493f8e323dfa49dc0210d1e1a447bd8f710586219a49cc0a70385243e37e890e926b01640a1491b86aa0bd49e8428992360a241408f8692373e0c142902c9227152c613490f8dfe1c046a2490da732401a484c909201a10dc7bd4909887610c47bc490381fe499c47548ff86f64dd247ec01f07ad23e62b692ba91df01741de48eb88624282472c2bd0e9105460e691670ee61e0c0a892b902f123761ad922e91af07741a848c79196231a469c4df266e1442467c53b0a7e2ac2465c8cb03ee07c455548cb974607bc55b48c7942a28240f989ee918304c40c548bd8226384245dc64b189522de0fb939b0af922ce1ac835b158d22c60288080915f044404248ad8ca24a8c33b938f28f21a8c2aa8587063d22ae2a185451c3122a63208c9881c319642d0867b0dde03842f6489b8daa4502448c0991f75188636f851483431b3436490ac81bb128c2c04021a8920cf401086210342037447c808f005200640488891136e226c4e985ff1396519c8358142912318849ee94490b6a03744484021a892037401086210b6a4f74448489786aa097416c87309123023c04881bb115223047f4889680431bfc31093ef0342037447c8021011e00b400c802b026e224445588bd27ba32b44f3891b0a9e26cc1aa91b513b522ae19e850d0c424fbc0d080dd11f2023c0148019012217fc0a1906b27ba279c44d94670b9a26ac487839511430d546b7489b8c424f740d0822d119d22460148019032a050a310c1a113c62392220c4df050f04e427641a181ba23e40478093012206840dd89b7050e11044e793ef165e4fec4e4444191f2068400c80dd011e00ac010802d195a0a1c2a88f3f2012))) (q (q (ReplayFast.packedGroup 6 0xa400880f1020603bc2458f7a8ee3120423e8f428bd700c40118029002211bc23b8481084e3dec7bb8c3f2501054e4e581528ac3178c2f586d287af105419e8e08856303047bf84810b9e02241f589410e49054e0178250802b0054158802f04a226bc00a40cb82a645a476f40c787d2272477040c18bc233c200ac0c105620474018801b004600a401780111eda0af415a82b91efe3dc47b787591ef600548628d451ed23b84063833d29be0d3c7b380cb04ee22949198f6b0e321a2c01e8f7d0e2a15e41eb812f09ca3d9421681631ef2486467b8e9287af173c06780c10da64b347bb83e925f627047bc842f0d69032e7b682bd1efe1e9c7b682b91ede0af47bf862d1ef21854063834f1ece0cf400a80230eb23dec067811d0a1e3a4c3ba87e3082a104c1bf939901934c047bb40c79eda0ad47b8801100520ac400a8d451dc2008c8628f690eb23dec15c8f6f057a3dfc06780c1006200bc13e8369060e1c6431586811efa04bc7978f651cca3dda00acf6d057a3dfc2488f79092a3ddc1bf84971efa008c3ac8f7b05723dbc15a8f71019e032c06480c705620474017868304ee09f414c833d069e3dac7b3820f0a1e3a4c3b88775002a204c01e85611dc215e41eb4759857a3dfc008848b19e518ae38a862b0da5158e38d86c70c61135ea3c833a87fb0ca44a042bb8baa0af412387950f8a3e62131c6f3049a17ba012c02f0022088c23b81030b9e00cc03283fd004a3db41108f6f01160aec3478751103a20443f4866d0c2a18647bc848d084e10bc4d584a8804b0ff4081820d0056009400882bd04c6022c0468f6f1ef20afc10d848d1ed635140778ee1022a3da41238163239e1ccc90c4263857a019423b8103041a00443a8879d10220b0c1b4833d0ce21a34174827f04da098c7b743fd805600940e881c91efa3da424990c4874b11dc240847d1ef63ddc7bc809510cd01de1f9807686f73ddc2e98f7706f611cc1ef83c923d61fb4347879286f30254008848f1cb2090e1618d4483f7125400882c5004235120f0c2b50202083c123878d23861f4c0f08f7d08ea3a0c046915f1ef1078624a915f1e8e0f547bc8f7506f20e920cec2d100d60044088802105de19f4077419b858a47f20bbc08b050246ea0a8c01105620adc6a28f70802300440a8817707e63dea0a8c1771ef6054423a856282a30544008cee100223ddc1ff83fc82a33fa40eb8f6902ee3dec08182431f423db40e28ec31d8a07943a48f7d056a15e40f081dd09ae3d947b3938300f61ce439e878302a21fc40fd819d03361e4c34a9140820703fc081907087af01247b442438b9e00447bb82431dc20ffc0088f7701d6035c90e83d68487173c0088f77038a03ac121900107ae4d9c1c08f791eea023401f874c84873e847b6824309ae1d647cd500180223ddc0e283f71eea00fc3a68fe981124032008c01103c23d92008c01109ee158e0f28f7c802305dc7bd81d71ed2040c2398fa11eda019c0e280d700223b840ee8f6701123fa42b187d923d60f2c1ef80848ac73fa40bb8f7b03ae3da40f28f7d0af211cc7d08f6d038a0ad47b8900107be158c1e5500182ee3dec0eb8f6908e6040c00888af1dc13fa67d085d71ed905de0bb8ee1080e05dc77083fd81ae02120bbc17701f63fa20bbc3fd1eee0fac26b81770eb3472403d43fd87fa135e0eb81e11ed2058c7b243fd87f640047bc808d1f423db40f28f7d200e071407583fd1efe135c8e593011ee9135e7d08f6d00ce071407580d70e661ce43ac876d27661e0c15c82b51ee2075c0f081dd1f361a7c7b48f651ece135c9c1850f0aee05ec0fd873186a61cc23f7c2bd0fdd435e113827ca00f07947be847f1eee11ec80350ad84fa10b419e929ea143040407e90719ed201247704177838a07840ee81e51eca4e0c0bb8f7c9f37075c0f081dd1ed23e6c7b24fa1935e3e82816c9af04a140360ee8f66a013120423b847d1eee3dec803cf7920030fec8af4fe983ae3da27f0c4f707953e86074821704a13e6e8848f668a3b0c7412843fd80c60af42ea8acf103a00149dd424b80e20084077938705620b341618f6f1eda3dc404582130496091c07e944d0f2a14743e283f325123dec30c83fd1ef13e6615e846f0ce13e561108f6f04323dac019802b004a0aec7bf826522b63df427b8f770bd23cbe24a83dc84cb0aec7bf82b31ee209947974335866a173c863433581823e547b891b3066a3daa7cac2b31f0d26ce0108f9513663dba7cac2b305763dc47bf8119091648c27c3c2c71edd28a608a924c93a73dac93491028093043c8c9808522a63dec1ff8f6b1eee01244e9486f87be0fc41eb83811ee9092e01085d70baa3ddc92e8f7e80130024005824a864b07245444265811617a47bb806901e2036c06b80d901a609947708113021e35147bd8f691ee211cc34b82b3050228a48dd4265842208b42f48f770b9e03c406d803d07d601e497d87330e6a1cec7bc8797064a1e143d68f7105660a04132823105be1854934869707063dec2238426864b04647bd832508e611dc7bb85e91efd0c9608a8f6902323dec07880d7007a173c0458f871eee0c9443782bb1efe17842f3815d1eca0cc627b87a682bb0cc40ae8a8b825a2a2a437c06310de20747b281c71ece0cc40ed4f8782323dec06d803d07e6278c2e7822d0e66) (ReplayFast.packedGroup 6 0xac47b6814f017e07440e681491efa3d9c249936f1ede084c12391cf0e6609220a7c2b11eda00c401480671eca000400a80770b9e053c12a8ee1067e0c74008837d1ee20da44338f7b020601944d28f6f26de3d9c0448acf0e921d4410783df10223dac4d383d486fb01dc1be8495002a42840a785cf04aa3b844d28f6f00020c74018936f1ece0f5404483b886fb42840a782791efd0cfe16182c91ee23dbc85089a48563000418e802f270909561ff801b0105092e1ff8082849301ec1ef83d4829f053c4a18f7a829f00c423792be825f008c01492448257456c1244077806201dc1ee40c3807e040c48184a91ef210bc676407780020c740338f65006200bc076846f0926121c24a82591efa3dec7bf8f6d03a2040c1ec83df07fe1fbc770400180ce3d940328015006200042378493091a121c24a8f7d1ef23dec7bf81d1011a040c3a987f100ee0f641ef83f71eea1a3c47540778002124c7be80671eca11bc0e884871ef6040c00a848d1ef202340328751102212547bf85cf0d1e19c2000c03107aa01dc8b3873907fe3b840618f6d00023dc41fb92f11ee90006017801100020b0409540c387fe3b8403b91670e721d848e183df002a053c0978f7101860002097c3df002a04bc03c414f9d3e04be002824480ef019c7b28031002201dc06681c9039a3da47b38049026204cc770812f1eda0f740a792cd247a09261258f7e829f00047b8801500620f742e792cd04923dfc3ca86930e3d04be166812e80ef0f7c0338f65002a047401880230052053c1ff83dd1dc2173c0b1930107f63da47b98f751ef6431401f810312863dc403b86971eda1d342f483270d5224c203bc55f10e9000616180671eca005408e80230052004407788671a8a03c408a8f7b1dc23da40b181c9029e392c8b380010e7201da097c0290046004407780671eca00bc0e881c9039a3df47b48f6725ee04c42b0825282570e947bf85e904a5019e033812b025b0b447bf412b80ce04ac1618f708257019c076812f025a00c419f8f6d02563ddc2b083dc82570cfc7b690a106fa3b847b9812b1ece04b40978015005e0cac158825486fb019c06c92a8867f0cfc033801506fa3df424185d5214226941648f6e87af42842ed877f1ed607b43138f7a86fb428400a8031003600bc1be8477090211f43b88f7b1eee3de42e792811da2309c1ef8f751dc21a4497889d30e761eb441582df2456183a1bec33f06f90ee61ef874886fb428413c433f80ce03b406c812b1ece00540118029017e03340e781c71efa3da48ad8049059a3dfc7708f6d02a63ddc1f58f5a82a7004412540678062008c014801102a63db419f80ef01e20df47bf83d71ef20ee47bb80671ed2045c5148f7107fa0f541ef849a87fb00a40118011067e03bc0338f69247a0df47bf8a291ee21a4c23b80f102a63db40958f6701120ff4472406787ae3de41be8f7f02a6019c3b885eb01a316a4972406782563d9c0e383fd07ae3de41be8f7f0052008c008833f01de03c40a98f6d00ce022400a811d006200bc06887510ee620444d286731ede185485643fd86fa3dfc0a985d51ed90ee61be8f7f0052008c008833f01de03c40a98f6d02563d9c00a85db09020ee21ebc37d1efe00a40118011067e03bc07881531eda04ac7b3801508fa0f5c7bb85db07730ff47b481c707710ff60788049247a276c7ad8ee087af0df47bf847d0052008c008833f01de03c40a98f6d00ce04ac7b3812f025a005401883dd07aa173c37783df0da616a449d8e4d0ce2071c41d8f690f1e28a412389511ee10ee60448875063a42fa1bec0290046004419f80ef01e2054c7b6806702563d9c044812f025a005408e8031005e1c5438c86d31efa073c1be8f7908f6143c06887510ea61dcc8e187e31d260cf41dc827d1ede46f418e8368877318542d484151e5e0dfc7bb437d8c521e7219fc1531eda0ff41eb8f6f02563d9c097833f1eee124c24684951efa14bc7bc8f7f039e143c30c837d17f10cfe2088f7b02a63db41fe83d71ede084c237806702563d9c0448015023a3b0c76283b91efe125c2488f7d1ef2073c28780c706fe03443ec8753159e1dcc8f587e30bb2177474981791dbe1054207833f068213d430b92388773084c237812b1ece005400d811f0bb61e544d287df039e0ee47be837f091e3de2208c3fd07ae3dbc23780db02a63db40958f67002a00a4243925b09123ddc7bf8f7d0bb6073c4d243fd82a604ac09781030f063dec24484850a5e3d9c0818f7b090a3de42448f7d0a1e121c7bf85f11eda040c7bd84871eee176c5fb43d787ae0ff47b943d788de054c7b6806702563d9c0448015003603443a887d90ea61dcc8e191eb0fc60f5c7bf8411091a12147bb8f7b0bb626541dcc46f01b60f2442d83b8882304ac7b38089002a11bc0a98f6d00ce03443b987530fc60f5c7bf87d923d6036c08e801b005e3de41be827d067a3a4c7be849309123ddc7bd85db06fe489c1e483b99dc20f7c040437d9ef23dfc2378089002a019c3a987e30fb247ac3a888110c2a402c1be850f1efa124c2448f771ef6176c1bf866d07921284208437d88de00c400d841508260dfc1be842f1eee3dd41fb83b887af11bc08e802f092a125c2488f771efa3de42878e9306fe0f5a3cec42d084e152429447138c521c4c36947838046)) (q (ReplayFast.packedGroup 6 0x4edc1928f6f003a3dac8a8808b020a3ddc03480f10222044c7b88f7b05660a042398c9a820b02047bf81fb1ee204140898f7b00923da40a884951c320f6a0f0c38107123dd47bc83ed11d505460a88f6f01023dfc0fd8f710bd23db42f285cf020a044c7bd802100923da4000812f1eca38647b9821703c23daa10bc06b009e086c01a830d238d05460408f7f03f63dc42f48f6d056a173c08281131ef61a5c85090cb0f1e1eac4e78f6b009e092a082c0811efe1254010806b00224882040c1510ba63ddc2ea8f6d0b9e020406c810504a502060a885cf0ba63ddc2ea8f6d07fe02049b988fc82a305440c9d1931ef505460a88f7703da3dc445781511eee07b47b883e70d1e040c0248f69080a3dd4133837b23d63df43f6837911d63de20a8c66702a2121c7bd868f03263dc40248f6909263df42438f7b0af2085c6098c01277a164a10bc48d1ef2121c7bd80db07a2452c458926908ca4e64a458bca832705442468f79011a01247b484931efa072c2438f7b0af21a3c081846f01b6199c16982b70d52304c47883d1095622c49cc415182a201de7b6821700ed05460a88f7d090600840248f690022255c1218f7082a300840a880491ed2004419980cd038e3d9c49d819286670ccc7b890a1201209e2199c0210022090a158c2b508e60f9c2eb89df0fda47ac3c7928a84fb12441628d4483c701247b480010af2078c7be426788e60f84931424980923da423984971efa27242bc89de818f3ddc7b682b5020611bc0f68f7f092e3df4063924b02ef07440978f6482ab3dfc24b8f7d00d2040c237821904423dac7b782b302aa1a5c0bb4155833a0552103cf710d2e428424a848d1efe3de4129821904423dac3cc8f6e833b0744544419b935e3c6a098c5a30b9504be000801102ad047e770811d81f63da40818f7b00221ea205fc2c12059019e32b82ae802b0fd47ba803f00420f7c2438071002203bc4338c3f01e23dc4a0f80790c2a1ccc3e8894480271c647be847f1eee11ec7bc8f691dc2058c1fd84cf088e3dd41f88a0a801304640cd4001806200047bb80131ece04c4099800908de120423f84791efe3df47bc85250e2610b2004c0091efa005408190a11ef604bc7b8401580023ddc0338f65017e3db40048f7d00263d9c0118029002a07247b480490b121c647708f7f023a4bd47bd89911ee251049d5411d8b1203640769155030a081a00ac0bf1eda047418e80011eee00247be811f017e3db40098f67002a26949b78f6e823f176c49f411d80123df449f80bf1eda00047bb80150bb621d40008f77017e3db42ed866700123df40098f670062022c04688e91ede3de42478525085a18bc9bf4009805e00247b682cd0a3a00247b682cd00ce3d940e880011eee13dc0098f67026604c400a811d005e3afc3b187df023e47dc045808d001a3dbc7bc83cd069e173c8bf82590c5e0ccc369411f805e09242e78252801306741338f7100023ddc08f8f7f0bb60b0c0338f6503a213dc00a811d049200248fb419d823e155418e84d71ee5047e1338f7100ce3d940e880011eee13dc0098f67002a047400882c50f06047c8fb819d063a3da408a83690306080208fc0131ece00c4017808b011a3dbc08f8f78833b099c7b882c50f06019c7b281d100023ddc27b8015023a477c0b1819d1dc101fe2ed807e84cf42840338f6503a200047bb84f7002a09562eb807e823f1244316827d031210b203fd30921f20f32009c07f00263dfc0338f65011200047bb8015004600a400882c50f06047c0778d45022a04647708f691ef6058c2398c290f4d047e0098f7f00ce3d940e6808900023ddc032801508de124424b848b0ea63de47be8f7b0fbe047a03fc0131efe019c7b281cd011200047bb8065002a3dc485082550ea61f7c03f8491092e122c7bc8f7d1ef6047e1bf84f7018e0f1a03fcf712142019c7b281cd002a022403282550ea6204c3a591ef00fe0c7408f80131efe1c647be82b11ede02fc7b6821300023ddc0338f6509ee073400a803100221594286850f1ef210b430a921f04cd0ac60008f7700ce3d940098f7f1ee21c647be84f72142073400a808900ca09543a9881300621594286850f1ef218b4216425580263dfc0008f7702f711fc3d3407f9ee2047c05f8f6d00023ddc0338f65004600a4008817b08de11cc03f80ef247a3b844318f6882f73dc485080131efe019c7b281cd011200047bb8015023a0cc48fb411f825a004e05f8f6d00ce3d940e680011eee00542ed8481067e00047bb80bf1eda176c0338f65023a008c014801104aa004c078810301de3dec24484851efa3de490f8f2c802700047bb8481017e3db42ed80671eca07340448065002a1d443a991c30fbe0ac40bd8f7107ae047c7708013000a0f340a691b882f7019c7b280bf1eda00047bb8481039a005404480650ea61f7c3a888110e961dbc12a85db023a00c40088369067a19c4339817b0d1a185428688b51dc20bbc97c80db1ef610b49138f78856300047bb848100ce3d940e68015011202fc7b685db10e909560008f77090202fc7b685db00ce3d940e68089002a0c7443a824980023ddc0338f65023a008c014801101e2040c0778f7b091212147be90dd1ef1053e24485870ae902fe0178077859a40b2000c2551dc201dc2e78001063a019c7b280150062) (q (ReplayFast.packedGroup 6 0x1ccc3c7800500f6091c1ef83c30b9e0f6c7bb400f825e3d9400180f1001a3b840458089018a3dbc7b38743001d01fe0978f65000603c40068ee1022a3da40e4800f063a01fc0458089134101fe0978f65000604547b481c902323dec07880db001a3b84031881d23721ccc01f807b1eea0fa40644025800603c412a400380fe3ddc0018025092605dc7be402580fe3ddc0068ee1000604bc7b280cd002207347b3809100e207440958f7c8007040c7bd80cd00fe3ddc038802500063db415a800d1dc24284008811f1ede04747ba803f07de05243a6411d823e3dbc066807f1eee01c401280031eda0ad40068ee12142018c0088381023a1f640a4c08d1ef212349c3411d823e3dbc03f8f7700e200449c3811d02063dec066807f1eee00940018f6d214212542468f7f1ef21a4c04683d90b9e239208fc1031ef6033403f8f77004a000c7b682b5001a3b848508063011626949dc87d90b9e204439b81111eea0e0408e936728863de47bf86190d2619ba08ec00d1dc2040c7bd873702223dd403f83f71eed044601f83ef13c5040e081807f1eee01c4243801100424882081cf7f00fe3ddc24380cd001a054c77040cd80fe3ddc038801120123dfc0668f7d08ea11ec7bd8f7905a24782066d009127d01fe0008011020603340ab807e820b0c7400080110292088a081c00d1dc2009485080031eda032e15a85d70209031e00080110296032a03fc02500063db415a800d1dc2428408185cf00fe3dfc0bd810480ff040c2e7800d1dc200940018f6d1eca031c7bd82b5214200447ad848100fe011c4d284f71ede3df4244938682073d9401280031eda0ad40068ee12142018c0818f7f0bb6120403f88e9159e21d440e8005029a4eea081c02500063db40068ee10bae23a443887a6818f0f0401280031eda0ad40068ee1214200444c880c707d211cc7bf81031ede024c16580ef00da3d94088887900c620743ec874d24ea1ccc3c7800500f60534122410380063db40068ee1004a26447bf83c1018e0b4408181111eca4acc0488f67039e1e9a088c1d10f4d040e0018f6d0426022c239800d1dc20fa401282b52142018c0008011103a1f6493a87330f1e01ec122814d0197055c7b24003859a000a040c30d1841000e037801100063dec8f08f79019602047bb40cb80063dec0378011090e032a040c0031ef601bc00880811efa1224065c02101dd02060018f7b00de00940068ee100220084077848b1efe174c15b817710e5000e037802505a60034770801100420fcc0778081040e3ddc0f68f7f02aa125c24882591efa3de418e819d151213dc0658edf00061f7c39e80508103003477083f3004a1a5c24c82d301023ddc2f483d10d522efa040c5cf08de003477083f3004a1a5c00881ed1efe125c2488f7d1ef2489c8f587ed13be1e4c2bb82091ed100960128f7080a30fa44f14037841e00f44f182310f121cea012c0250b9e05440128021002217542eb8f7f1eee0b1453d4025804a239c012807100de17c40728719286a0bba012c0511efe008400880251eda020416180ee804b04440288f7f004200347708011246211bc0128f77105a00dc7bd8485091226cc7bc8f7d020646cc7b5811d023d040e0068ee1011a0fac0ce811d0e4900de0068ee107d600840008103023e3dac8d982190de630847ba8267007e1f7c39e89e2804b11bc16080210002004443383d307a23dec0ae803722c60934012415d801a3b8416080210022219c7bd83f30d1e040c4f1873b0e7a20ac3f88611095a1bd42bb8508822304440a8c19b1ed904b61128252823f003477083eb007a11bc000801125f601e47bc8733091e1f547be83cb1fc22a2477e411180a23dfc0068ee100220af404092351ede047c86591cf0e6604447bb8481020904460068ee110de00347708079007e49ac7ba4081857a00840068ee1002203b42378081020a3ddc4338493091a3dec7be8f790d1e0fcc17082bb039e084c7b38f6f069e4e9c1078f6a820b0fac7814081801a047a028c021001a3b840088009058a3dec0778103092a12447bb8f79244e1f748e1868725f600f47b593c71eda432c7b7868300934e9c1a7834b114900360a885cf001a01240fd8f708093064c00681510b9e04147bb80811efe0084035801108e60f9c09682cf01de12441248f790fda0dfc91d400d82a202047bf81e31eda179c2f08011001a05747b2400d83c63db40888f7102263dec0828f7707ce11cc07881510b9e01a40248f6900d600040e4821713be1fb43f491eb0792099c1e5800d06fe3dd440e8f7900a23e5463d421781023dfc0898f7b00923da42bc87a683c704147bb81131ef60f9c23981111ee203c40a885cf00923da415a81e3056105460828f7700923da40a88f6d0bae085c078811102263dc47bd82b1056a11cc1f381e383c641bc87e4217820a3ddc0a88f6d0bae02047bf802100923da40358011042e04b47b88009058a09f47bd80ef1ef211cc1f3849706fe3df41e491490f2504b608280811efe00840358011025a03bc24580c71ef504b6040812c842f04147bb81511eda175c0fd8f710d2e064a0fdc1051eee02047bf802100923da4035801100120b1413e8f7b01de3de4081847307ce125c1bf8f7d079215e48f587ed094e4e64028915082a302047bf80491ed20b3c86393c913ca) (ReplayFast.packedGroup 6 0xcc63788c62864b1b5c36c8dd285f31414263850685e308f44c142e1875a51da16fc41f10fa13940a1805b00a611aa144c05b0775092e12582891f090b1608a8208825b0cdc166812c8583421c81881631e610aee19c92b6856705c41ab81ef10ee1ddc75b42b1881a32f430d429d8a761b6414ac701131504c6329813085031ac46ec839b1c3909f634e871084f71bbc2b686870e3509e61d6927084cb09945628353158509961ac835515b509661ae83571869077e36c935c8323062c0c881df0a4d09567aa84331ea508bea059058844308841178bca8497025c144902b051a40ea124d1c707a9091e00e802f0285090e166929a846300bc019950d07660eea117d3c304420e645dc4225828204fc3c34223851a0a148614221912a4f0a10bc9cd2339084e2368549085a1192108c4850849083e02c80550381082e06c836880ff097403f42078cae1c420fdc125031907b685d84371f5502de02980b683c7471c1ec41e1a4fe1bea0d6c4e509c644fa0cec6510cae0bb20cdc19b0bf218045dc419b9776181c604417b8bfa3032002c005135205ec30486031d6505ee4d4817b1d75064e2b5891282f716d44d482f882ef00cc13a827b0596115a0aec41f254905562d8802482a723fc240872882a300bc00d82408107013c041414b8e020d5c9fb41498cae09c4156412f8cb644a2095c23f26ad03360a080cc823f05049ab411da7aa1722088c5a12a4d04160a08318820707bc1b887cf0a8a1c32067c6b70d66150c99a40cd84764d5a064c6472a51031e2a181392669031625d820a8187077c48540bf83be1eda05ac35d0c9e110a04ec35d0c9e02642a2829480ff18f4a75407b83060d4414e81ba80ef13741cf854109d501d61ac8e3880c7100c8b786aa80a3006c09f9510804b107c9584015967e150c29f8e688027043405a40118db212e2007c6490cd2166c3cf400788ea03e4219850f02f21dd43b987e30e8a103c003809c801b077466a400b88ca198c8b6854908d900164478e071126383a001c5930a090006000831d00263db40978f65000a000c00591b31ed609947c3400b80020c740098f6d025e3d940068ee1001e3da40b18005019e000c0788f7102360adc159800b1efe3dbc7bb910d066a173c2f38f791faa513c4c2400180263db40978f65001a3b840078f6902c6001400180f1000200440128f710566002c7b78f7704420fac03d80150e6647447b3402580263db4002812f1eca000c0128f6f04ca3dac10c80be804b004c7b6812f1eca0034770800f1ed2058c00180f10002004411080151ece477401e8f6b23aa0a647864015869e4ec417887b70a9624e2009c015025e3d940068ee1001e3da40b1800301e2004c7b592190e6a1e1400282b51ee20ba413f822e802b04bc7b2800d1dc2003c7b48163000603c40098f6b24321cf43f88005057a3dfc06a87591ef61a341f987930f4d004e00282b51ee20ae47b782bd1efe000c06c829904360ba433b8276801f001400181151ee20acc7b782b71efe0ad47b680cf025e3d940068ee100163ddc007873306623b92007c003022a3dc40058f77000a0ad47b6860d1c21002e00282b31ede0adc7bf82b51eda26bc89240058006001464c8005001a0144001811b004a3de47b4800f1eee04bc7b280d91dc2002c7b6915f0996132400a80131efd009623e847b101d002e012800301b2271c0978f65001a3b840b180511ee2009400180f101b2004490c87330f2e018c0058f6e80c71cec3d687330fa201447b88025000a003c7bb800301e2443489285cf1efe1a4416f827f09b218543354051800a000c06c801102320e944148f7a804b001418e89af1eda250c0978f65000600347708f7b247a04647b488631ee1003e240847f101d00160028076801708447954005801a3b8400880051ed6083c00180f101b2009439991cf048a0c74005879700fe3dc47958f6f048e04bc7b2800f26de39540e68f66801700147b5820f004a1ccc8e78245000603c40068ee100c60414005881c804b00147b5800d1dc200f40978f65000603c403a807902c63da41f9923c800b04bc7b2800301aa003477080010186058c7b4923d018a1ccc0888f75000a1e543c791c30fbe0094045808d1ede4ed47bc4025801a3b84001812f1eca058c7b4923d02223dd407880630fb23a0c0638f7d1e8e3ddc1f4927300a10016001812f1eca003477080c302c63da491e80c50e6604447ba805d000a1fa408a8f7101e2091c12285cf020a05340128f7704f21a5c0f083f728863dfa002c00d1dc204447ba800301aa034c000820d000a00d402883811eed03160068ee1025e3d9406181631ed2000c07880630002473c005881d020a073412291bd1ece08347b793b105e206b414f87108017022c044800b1ede3d9c3a18244818701fc7b8812f1eca000c0068ee1001e03140e881c91efa3da491e80c90e661cf48e787f101863ddc4c8893e8187000c0978f6503923da491e81d11efa07347b380db01aa034c0068ee1000203340818f7513ce030a081c05d070200d410682470b9e49aa066c003025e3d940e48f69247a07447be800d1dc20fbc7a38f748193000c0978f6503923da491e81d11efa03c40068ee110ca01ec7ba89db1e8e3dda062c07f1ee204bc7b2800301e2036c0068ee100c620743ec91b913a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc2a0839512461ce409788fb05d624ba347c0e301aa082464191ab062e1624365926c8bfb04dc9b645eda80e141a2e7cf0907ca4082290c6f128b111f6038806f0b521a049bf42738da20cac139835088ef1b7c370892688cf0d541ab8ad087c72f0460785fd18290a2e36786cb0da217cc145882c859718c431b82cb24010ade16484aa84331a0423341c9826654420e3c1e52865067e0e3819f03323fd20e3c001032e3eaa0d5c1c70356228c60641c7983622745e0409f8006020a03ec46f273901a66cf8da90aae3652022c521091e31aa001c04f0432101404f91d9224e454406c93b706220c4c1ff916f0de601a4001913304fe03c406d80d300fa012c20383df07c615dc39c81c70d62173c33385ed0b56109c23e804503921d1c86f92d51f71072623b87f10d1e12b2022c477056e1c7c3f480650e26072402290a88e274c1c40e808920f511f603290e1056e42ac87990eb1f7a072423e92ea808b42947d1804521551ac6379806b0b5219d419786b10c59173e04f8219080a013c8a880d9276e0c4c89386f307c6476418883ff22de000c899804b0e7209fc06d80d300fa0f7c03585cf0bc20cbc316835f0d631c749d145cf8b9e17b42d5842721ea43c48d187d70e8243b487192ed1f7d0f8e027809f224e454406c93b706261bcc37d850480071bcc069840728561ac438787190df6000a04fc219013e013c389409fa3aa0f8a046c40d2935022e36b86d91ce1011602284710866129c903809e810f022c043808d1f6d1ca616c8aa48d6b29dc5aa449b94b636246db8d9f1af22bcc09c840d0935178e32e925e8a3b18145d543e38432013c035831705fa094406f82cf105a0f3c518438f89c235fa197c6d306571394271803480d301a4893832f06561ad418b4069a24e1bb48ea8068860b0e3c668422f8d9a14720a9d40b045e054c7c7406980d2071e89382fd009e454406c93b701a601ac0e38787024a0c5a0e3c04f22a2449c06c93b70de6035c06982190da60c5c099862d09c60d7c3db4069a24e013c8a880d9276e1bcc025915300d2178417e8317024e050c8c5850482a710ec8324069a24e013c8a880d9276e1bcc08980f101b6034c025916f22a610141ef806b038e20b42f68069062e16a42d58787060a04fc0a94305885e502c213905908763e3a0e3d127009e454406c93b70de6034c10c806b0bc60f3c182862d062d054e893804f22a203649db86f3022603c406d804b22de454c20283df118617b489985a90b5601a40a986630425054e80e842702a615dc46340699f22021c03441538d52407439484a70fda47ac0a98697175629d40f78b1682a7412c82283e3208501a681190672092417c809905b056e01a40e381528e73198c062473784ca20e2223cb0b16322c3458784468e5311cc23b847122011c9660d8b6505b22eb238fc4770d2612b2389d11704a51ad6091807d02ad0cae19591268d631bcc46185a1238e18b234ec64709461a6433394790aaa3a02348c45f25fd19e607584248b63359c58381f31bf109be32b85b104de18ca33ac271249d19ce2488e848ce30624337c4e5026919b60ee92da8cd72b042fd8aba8c5b01ac02693028c4f15142a08af8884310841bd4623a16a3a6230bc4e5028518467fc80008acf151c2b3852a8c1f086c8bc460d8376070c2a58c808c0332fc29f93408bd71b2c36785ee8bcf13840b882b08bcb191c42845dd8aaa44e22edc1f11b3917660f981710bab1ee475b45b5875a11ba2c5c68125dd15e6a8992c31b1d15c604b849488b31164157456b83ae49b22b2c54302e2137c7a88eb687d30b341f4455f8a7e514228ec1350f0d0a9e17782a68a1f143c84f86912181143e34b868f214514264609185031513e60f9909c89eb2f2c3228bd089b3130435544d7a592369a0b6c7070ed2206c0b683f30b0113262648a990c7e2a7a267c1dd24d91326322863d152d12e61f08da7167607bc549443d952a296c0f98a0288731ad42934435886a10e421e8fca89571b2c36890d683230644296449789c213e424b43338b520cca220c53508810f3695683cc82f718040bd449b8a6a234a148c6430521125e29b928483b307642c54411805e1042057c5b5015d125629f9314891b11e477c44898cc6466a243c039248d121677f8622890719447524481880e22f2237c653254d11b6328867488b3043422c41a586ba0692235c06b1c91111e36c93ae88871b643d74307860e2a3221fc6510cf110de32e8cd2885b192c53944158daa4c6a209c6eb0bdd104600d8846881f150463a44039e3231921fec53d26550fd629a843e87e318249e043ef8c8244d21f6c1090f01030e29280c287c70f8c47f43e98d923c5212bc2cd04ad0f861f081f103ee2bc21f0ca0114b10f762fd8e0487af1b0c1a2429389b61b3414984ea81bb14f406e43d38a9639f21e6d13d03610f2e2b892ba87931bac979945528ce0b3c79343c7849a08aa1e1c2f523310eee36c9334877314e40b88954818f1b6406343b386b621221d2d1990f621fca1cdc54302723d049b643898a9a51fa1bfc39f09ba04e487b437d8ad251e202bc3b50776015c8ab43798ae60de40ee852a86f703bc2b88683067f0cfc1bcc70f0ac50cfe295852725a61b341af936f0c710cd61ae80990a8a44b414b43338d024bbc31c86571ec5) (ReplayFast.packedGroup 6 0x195c292942c807b01bc035831f0046153c3888f37090a3cf40388f350aee011c25387ed23d600f44c9826708a23cca01ec06f00e201ac2e98f34802f01bc038806b1e6a011c00b84a70fda1fac8f587e12346123436e86f711a9005e06a806f00d6009c00b842f086210cc79993811dd5001e01d806d0046153c2bb85ed063e0a5c023806f000e022404d816100f242347f380ff06261c44840803d1382278c21787330e7a1f543f884ad01ca048484540e581ce039406a806f004e12142139091033a1a4c84241218bfe468a03cc577032a039c03780270b1243547fe81a9036a41dc7d981cd024200e424389c10e6610bc219876d00f2434a04dc06f00d63c7c2c48f3a811343bc01d40078aee0654073807100de01ac01390cf1e6a42240b085891ff643440d481b503a241d47d781210072121c00389c10e664334217876d00f31094286817880db01c4037806b00da01e423984751e6a43440b18589211101e6038806f00d63ce4867816308fe42342c490d480db038c038806f0f52161c0368163211211fc847406d80e201bc0358f3b08fe3cd201dc8c900e201bc0368089206a00ec0fb88df00f211fc23990390b0e40da03cc06f00da01ac0448f0b052e011c464803b03ea289c0fb88df02ca3f441899029007a01e439e87f10e661f542f6809b0dba467442b87f502d61a6481b416b80e201bc03690350802131c25d90330bfe4a3c4d88713132d00ee2f6809b0dba467442f876900de01b403580891e1601c481a804701c6035480b816704121ea401d8577206e278c07f84730d61026e18f88e681130c7c473807100da01ac04485d71e250226464816b03ee07ac0fa81e7052e01c403681650112026c01e81f91fae0c4c81741f9878a236204dc04700f21cd43c285ed052e01c403685fb0bae3f5c1898233205d022646f85ed11921b748ce88610f9e008c0ca804700e201b4044827d05360af404d85d71f19026e03c87350e8207e404d835906dd0af6038806d0bae40ba14dc29700460c4c974427d852e01b401e803900020c4c7c1408991be008c2a785d700460a5c02380e501aa01c40368fd7062606bc817900f007a02243a682b505720af4822903f20c609f414d416b8bda1b748ce885f0ed2011c07180d500e201b40b3816b0076175c81082090f5216242bb905f20c203fc23a89e30d631cf43f886998bfe12b22f6c31f11ce23dc51384ff25ce038c06a8209052e01c4037806d0a0a0ce4a2d90170bae4082011c8a70046005c0a180e301aa080451385ed11be13fc44288d911ee0e6c46a45ed852e2324036857703e6141419c945b110a23542aec1391f9d130e890835b240511f605c81ba863f011c46685ed063e11f4038806f0dd61a642f9431f863e1c7c48c88e2863f01bc03882971192038c06a806d09861d943e486b111be082438f831f0672516c442887911b251b40b590172042157443883748e3f17b447b46b18bda13fc47b44c38c7e1b5c37e806f00e217b42f8866727be01ac41087f510621d3c12d86b111be13fc4e189b509ba01dc4cc84bb08120e54261907c8d631ac441c853b11a91ac62bb806f00e217b49ef88c906b60d4c46c88f7114e231418f83510aae061c46d45ed9e321bbca2b85ed11e51a662d488ec8d1f1bfc71b45ed8c0a238a290c0b30cc60aba23ec47d13d111de7a0854322ed0bb61a98eb6852f0a5c44242c1a242215c43087f50f9e46949b6429b85360bb214bc5ed280e2324347829708ee0b0429089248583446c42e872b0d62429c23f855510f6008c00b875f028601b4037806b05820f7c282899d0a9e50bc27b87110932131c787901d0c7626c407d81eb10e21fbc34c46b180da01ac88d88550ffe1b847468505133a15a40a6899f09c213ea23bc68f00d601b43588e8d052e1d7c09b94070e2e516428284770ad2467437b89b910aa24a426e814d28311ac601180170d1e1d7c0a194070a0a155414b81370bda01bca1784c709761ac417e83308d6303940718477233a1bdc42b87f50d621c7c4b283688e3f26e44c487138a824db2358c0e300e201bc01380230d921b34273926d0e3617cc7ab8f071e990a5ea0385050d1e501c4da85ed052e14d42a089d513320c4625d8d98852f501c4da868f0ebe04dc4e1936d0ff2209401180170286153c358822d0e220a5c4f6812f26d24ffc4cc89e91de6278214bd407136a1a3c3af813713864db43fc87a30046005c0a1854f0d620c44464806f052e06fc389833112651c4e4649407136a1a3c3af813726da1ff43b587f30ffe137436c887f0046005c0a1819500da01ac853806f0582018418e86e7029a4dbc7668f0f02ce3e2427d903d272603ec0f58039013611fc39f46b181ca038c95b916506d10a5e04b863b045a0a9448e835905b20a5a347d4070d62270ca0386b1136a038c06a82010d1e06d409b8713029a1484499471381c60354104857703ce17b41ef807100da01ac8278f0f02ce3e243d48765007241443fa847326da15044e046b181c60354100868f035204dc104854f03ce232407286b10dc21c448ce871310be218417f916506a21da43e7829f262e059c1ba8651029a2762389c6e1233a217c3b48167029a25ec49e46b181c60354100868f036a04dc10481e70bda23242908477124e24948ce84dd10ae21843fa87cf26da)) (q (ReplayFast.packedGroup 6 0x47d455681711d6d0b4626f86630e2214c414d80e510d21fec14b8b6a85832c046f982bd8bb6299a14dc35304da0d5c89e8ae8852f503ca9d426786aa0d5c626913d15f10986628913d15f9095660e913d15a5025e04b840b08c901be33180b30559015e00384570de219542a684690e360d941b38555096201bc205805708c500160028bae828b001c47c93111eb1026e1648ec103f246b2002c09b000a0c940a28dcf1ba622b46eb8d1f1ab209542708dcc84bf07dc8f3425586a6177420683530a6e0984a3c4145813600141928145115a097c5da839f0c9603dc12a8d6484bf348407b8d28828b37a46928d6109be0d4c0a2943504be155489c8dfe828b34946b083531bd2137c2a08dfd028a37fc2cd82670bba51e2133c40d0c820d4c0729438828b37f46f4867728f2051c12d93c9028a1b8c6f041458cee51e42aa86e903ca19446928d6106a6137c0728297028a099c1a185950f8218c44068c7c828b155426f82f306720cdc0a28de109f620043fa84ed026e46aa0a3d2a5028e120a14bcd251ac20d4c0728ccb06d20bd416482670b2a120a04dc09b175d097e33d825e84fb048409d86a284cf20f495e87bd08160d0c12d92a4842b17ec6ea41758bf62eea04dc09b064a03940ba8de91b9e37c410f8d5d0c9615041a9884910b21fdc10b41758136001419285371772192c0ba82151bae25a46ed8d59081a16641a9925104ba31342fd865d0806375210ac53709be0854a1a855504ce35944a6840d0a22202c20188350cba4f8461b4267873e192c12ac3531add085610a8254811b166420684df073e14dc046807708861fe41a0939084c3199c54742158c96039410a41759772192c29b809b000a0c9407281751bb635641a9870d0f8617ec6ea943508da2cbc2aa840b04b601bc361834282eb001433b817504bf1bbc2d4846d228e07e42fb4175977205d412acd69048b17ec6b14175873e001432886770c9614dc04d832501ca0d4c351849902e6102c8914173800e194433b86a302424a8c92285628277001c37892450e35026e0028d251a5a348468f839f0c9635bc686893706b230b432e85fb0806349a002cbaf176a026c0d58005176203de2068537073e137c2c787f90fe620d4402830912b21442002c0051779026e0028ee303562e0c1928dd31bfe09146f4840d09be14dc700897512e203942f2884f10d222a489c91f5105e1f94395881b02e205cc0ba855520ae2c04a3c8dfd0cce026c09d861b04c2097c6f9859f1d3a15641fe869d074203dc8e6424586a6358210ac4df073e15041a993ca8277001c4bb943304f60b44a1f81ff232a134c08680f4800b04ec366800503f208543408333082508565d78bb104aa2efc10a8297048a0d4c230402f805e2a12002c005264203448a3833283f31b246358045255504ee0fc870f04fa04ec2d4858b228e099a14bc39f036e35ba141c339199509f60fc870f000a1bbc2d486810b1608ce8a385f683f307e48a3823329de10941c8813b04cf1ba43698681065a4f9a122cd25048a34aa119c1f9228e4c8400241f9864a07e49fc8207046637046e48dbd189637143248535044209f2119d3f9040e08cc9fc832504ce2ec429b81b7073e09f469588a118b509f6072858f0fee17e46938c5706aa2122136c35506a630da133d3f904ab066c70042458bf2349a119cde91bde08562fc8dea83f30b24388865724021bbc3748004836f191c3258e0082af152c0038187036e4d0c0a0827281cb1bf45de8157115a03920fac549083e00948ed852a82af1bf40ab8bbc83d7376c1418e0282af055c28041cd800e0cac2118034836f4d5c17f81872616083c9a69510833b151c2b486cd0d8e149c314816a82af055c2a3819c836b057c369419da6d203920afc00721fd03965cc815f02ae067437a81b501ca1a040b5850081cb001c0da819d02be039479f82ff02ae482c2d18f17047208fc19741b5833a057c072836302ae1b2436386ef1d361c5438b9345067e482c3299360833b06743748bc0833b2efc0af8a0b000e055c0728f3f05fe067416982d916a206dc9a6823b046a06248f9832e833b03941af8b6b0d7a1c141b787cb0f6a46645d941798d02396a0b5c5690e35059606680d482bf1bf45de41578dfe2ed20a3c5af1ec104ee0cd8bbe8243194475340e7a86a349a072c7011705038e8d4858081ab001c7a6934304da0caa04dc6ef0e36199c1a186c10c390226340943280f333840e1407186b614e44aa406f8dfe44da036c007028229b2035c11523f101860918156808f2a2c0ab403d84aa3bc201dc6bb1e01009e26e83ba804708f43309410802f05340a94007910a236446a803b000e057c0f3831f0bda289c00b802310ae1fd44ee936d0a82236c18888d0800f235418f803b11ce23242f680070046215442b88610f9e23640a682c1027613740a386df0daa01841b883750e0a0d4c15a8215048a1e3417d884b0b3a21e43904023a33a448436e89bc800f001c00bc89f0bd9001e01d85ed144e0c7c071807100de001c3d48587098e005c0b190890112423a00bc07100de01ac79a8f3b09ee009a003c0230a9e001c0f380170aaa164a013c9bd0bfe26fa00bc06b00de00ec003816302be3ce446481f503ce01b4011854f0aee17b407380d5004e3cec38880171e6e00f42178427084a) (ReplayFast.packedGroup 6 0xd7461b41a58c9a191462d4193a29a4ab405741018a6a15046e040978ad20352002c005012e151c2814097800a040428380970506140c00386e9079615a47ed94350326039c32d84c107124314355419383ba062c272850881cf15a487384cd0a55025e5d881010a0e00145c1832517720a0c94a8097176e152c7a480e704da064c29d80e5109221443fb91f5176614ec26e8077052e355c0d28dc685070404456850683270a0c29d80e5189620546274097800e152c37483cb0ad23f6c0ca89611c2a06dc0ee8193287e025c29584e328510576003865b0cee4a8c20f815d05360b441bc826b246613141bd42d18cb619dc20f815d05923b02160c2f508850af61aa93f6853b152c9b4429b800e03b406d80eb08410a0e32688ba839f495c66541cb8a86150457b41b7800e1bc41b38960834b09748878cc300ee331a0cac67702d6067436486f109064dbc8734101976204042178b83000a0c94072829b032a06dc13381cb12fa25e47008d671bf216c4583848918b619349df88510e1a1f248fa877d0eba0a74a0282d705aa11d491181cf034a0d1a0e5c195036e099c0e58b9884cf150c29d8afe83970c940e58005091204020dbcbbf17320c940808195227a06dc0e5c0e527262d420dbc53b176d06560d59407035600140808b83032a29a46f281b703962c1a0dbc54302724db43f983390f620f0c6674195835600140808b83036e0c940ca854303962ab212ac329217d072e00385691c2a1ba47ed854922760ce493680eb03ba50fc225852a832b191414d80e5032a099c50580e50c8a137414d88490f6a031c12a419581ca44f40e581950c8a0a6c07288490f6a282c12ac0e517320ce49c983c304a9099e6ad8a6315f608560f791e68397356c9c98c4e836f0a6c0728e011ac23784533821509ba031c580913d18aa0b64a03836f0f961ed41e18282832f4b4c295410197060c940728bb9020237646e48d67036e15041a988490fee01dc6f2410183561ba4002810119d615a47ed8e15039636f40cb8626839715a470a8fdb0dd2150c2a08af7032f065c376926c832f001c0759195287d04065d88b831772001408085690aaa0c94072864504ce21243fb8839102e065c1608dbe832f01dc7408dde82032ec41928005170606ac5dc82bd01ca1914133885123ea21243fb88231072210c40b81971aae25246af839f0d3a3a0406e93cb09e63a7408081cb0d8613a423d82dd0685065e0028b8303562ee419282bd04ce0b046df864501ca213c3f2885123ea21243fb839f279613cc26d86c3068a05bc29785290816152c8f3884d032e2bfa160c0e50c8a21243fb8077175d0af60728267057a36f46e68a610bca1ec41e186ed19890af632280e510a247d416093cb073e0af46df42c189b61b0ca1b90e6857b039442487f710721ecc26e807714be0a5c1e18cc284cf0d4c5cc4261a21e0dbc12d82d305b2509c6294245a7961adc9fb42158ad2152431e91971bfe107c0ce852b004a44f48ed40118cb6466a002cbb104c20cb4008800505a2196c1928b8305361bb41338bb505822e6410a824484cf001ca0e8c64848b37d466685d91605085626f80e50b2e2ab40b882151992176c51c421585ea1b949378eb6812f1ba42b5838880e31b3c18091790905015e2fd84031605004600282d10cb60c9407280111b9e347c6e98ddb1ab2099c02b8c4d0c9a44ec57c82150a7221448fa8171286a15541eb807080af001416880111a3e356489e8af91b9e14e46ed82671ba60c9418f8dd103e6015c31f833f1bad015e07294050aaa17eca1a8dd480230b440028057065a025c1308b1d04da0c9407280111bd237c46ae8c511bce2bf432681f306810046136832501ca137c16080111ad230dc574864d048a0ee2008c0110c9a2b1c62981710af2155c6274261800a4a541684097865a015c1688005057a09fc19280e51e920a6c298833f012e37c46ae8de704c237b40f9863f068350142aa85fb286a37aa04bc3250cb644ec008863f1bee2c147068d6502e215e42aa943507b9004626f829b0cb644ec07280111ad22c246fd817111ba35bc428870d09320e54402877d0a2e025c24a40118536196c89d80e506822ba40b88011048b1554a1a82448683137c32d913b01ca35bc4348395103617ec1a0849907420ee446e855529550e8657f8b032a3215ea1a0c0e50e1a1df43e78851100a196c89d834102e20ee428b8555081650d423285711be90d06581867b1d590cfe7a481738cee196c0b984490d450af66f48df30cb644ec15e8b00865b0b44097800481cf193431f8c5880af0014168865b064a34946968d0d065a30b41ac864d00ae348c89d8add03e6039a02bcd25000a0b441968c2d1a4214d426f84c10a9a015c690853501ca0d6432684df0cb64e5c9e585fb195e0e546938463286a0c148ae40579a4a19341ac8d2105a2001419280e50cee015c9cb8cae865b348418f8d230cb644ec56e832d1485039e072909d0aaa17ec073432d83e614d495081390dba4cc4693951913450c7e2a68f48862319549a942fb82e211049a48eb685a32ec40d58005064a2e0c14d82d1177e03948cb82fb097e2ed45cc82d9273d0bee0728de91ac2315429a939285a32ed43319129227a0b041688b071bf2176c53442d18cc61c44298913d05360394322885105a2))) (q (q (ReplayFast.packedGroup 6 0x1832234c1b308d1105e32d84610216105a258c06d038511a636a885710b211a45e18bdf15c2504c3478b1a88d32c3c2348736895b196ca3d44a7a94a2f7a24ac35b09f103ee37e93f6812f1bd490980970c0a2f8437a809701f606ac3028bab17de287489088570fea14641cd8077157e2f442a784bb092a064c5ca44958c0a448442b87f507362afc253849517f5129e1a987010a6a257c2c74495804209ec1b2856906f503ee04b860501f630145f78a1d0a3a07c426140fb812e181455f8bef012e18145f080970c0a301450e8bab03ee448442f881b21622fec42b87f50a76409c03b858122ee04dc5e88499072a29bc7f68b9516c61c0407d43358c9e0cd2246c4dd018d025e04b8ab917d2285c1cd8bda890f150c29a8b30812f1bd4909889f0a9e1bd401081ab17d21b7c13d8365039e121c5fa8bdb0dfe14d43888ba50c764fdc37b8353026e025c5c744879b320d9c0ab4485830a19ba23dc6890d0e03ba23ad19b1d410c1e1838c6288db4ff42a18b36883f107c5d2446986b641b222bc1250285099e133845715f1072e0e586271b79118e581835d18ad118632d84d888af099c29f8dd081f70d5471c404381f6010c97d434984ba0d22228ca0b029a2eca04dc6770ca2026a1fec3fd286911262ba926c8867097493c4349881a13840b883490a2d026e04d8146884745f4361919888431bbc1bc86d2883f14fc0f986d506b6105446e87cf0d2e0dda209c8390f92231c1b843fd83ca53441b443dd8b264654936420185160c5a0e0c0db01d6080201ec03d1dee10c421d8ef480f301e40e043d78d060eca1e2c1f723420f0a130c8610f9e215c3dd8d231bf2357c1308cc8877b003493643b982160bba136c26d1a1a0d6461643b386f6073c077810d25d10e861c383bc872f091c18c4273831a07ec0a89356800b2ec40028502800f001c139432f800e0cba195c007065508be003822e835b001c0d64231800e08c21bdc007287d0de60038786844b001c1124347800e3082040c00701010d160038f5e8013001c0044343800e4ca21a0c0071b550cfe00392c4865b001c9ca4329800e3692192c00715010c7e0038cac85bb001c60f42d7800e258216ac00714610a6e00384b0852f001c1cb4283800e1c72140c007187d087e00394de842f001ca124215800e4e1a0ffc00712e507ae00390c483d3001c91941df800e4c120e7c00703fd0696003913e81df001c0774157800e12d201ac0070069015e003911c80831974201400597320694002804100ae055c5d9812f03962ab40e7855506be282c85a8b6a839f0bfca3c86670cee2ebc1ad839f141604e40f791770ff21ff441a877d034605bc1a8825b0e9e2ef20d2c0050082015c0ab8b010a86299c09c81ef1bc24db43fe876b02ce05340d2415782ae001c6f089770dd20d841b18a6712c20b5c0d2c35f1995015e020800500ae35846b4815715d2292c6ad85fb1ac650d42aa835f216a32ca06ac0070ad23a6c1b1896080af0104002812f01aa055c0e58f3f064a039402b8a6b13ee297c1ad864b1092467c531405781aa010402b81a50c96372c57b839b1b7d06960e5832501ca21a4424877b0ff621640d281eb161204e40f784f10346136c26f816f21ce37c20d2c1cb01ca085c9fb839f0d6e031c57b405785060d6c32e80571611055e2a7820326d202ba06ac0051c0603545808a6706b607bc1af81ce81ab380c020854f01ca4da47a49295036631546e283590c423782020c0411761025ea768c8280832e6404b804104ce06ac002832501aa38045838df90b6229a41ad82ff0272055c0ef863b034a0a5c24482711bde512c3fe844083bf04e41ad82ff0dd20394300909d018e05bc2aa84db09be0d44a3c86d31bde12247e0415781ca0a6c14081de81ab2ee432280970082099c19280d514160d6c072821481ab025c5564041812e00140208a69160e379409c81ef0a864db43fe876b02ce0d7c0a68cce8083025c5dc8005064a0354217854d229a0b5402085431559010632280e50e1a1e9441c87c905fe15dc0ab89f71446298c16c82eb09ba07a4020933482af191407288390f9221a43fd8aad03de04e4175936d189d035604b8bb90396191419280e5155a0ecc3fb8a0b282a2eca04bc0970a05029e91f8bbc812f2efc0d580a7000a153c5dc81930e46025c332815702020d7c06a41579e7e15a40ab40d5800e00141b08f3f0a9e064c391863b064a039443487fb01aa15542b4856d03fe0b741cf821f1b7e330c4888a5e85bb45dc5d940d5a61e066a04bc0051e7e153c0c980cd01aa025c08040d5800e45ec002836306c23cfc2a781930e4618ec19280e510d21fec06a85690ada0b740ff80ef0bfa24e206ac0e5000a1c8c31d80cd22f63cfc2a7819301aa0b7426e82212795029e002854f1772064c1ac80a712fe372462d917b019a382c07b80971bdd029e002835f06b22ee425f8bb916d6001c8bd800506c60d8479f870b0a9e064c18f85550ad215b416e81ff01de13743738939014e04dc0df84ed02de1fcc40287ff0a2613ec0a68a64863f0014066917b1e7e153c0c980d5175e2ef407b8bb485bb36fc6f180f71bb90b5e00389770a9e15542b4856d1bd207fc48842d5a29a0a0a168c33b19050a6e32586451b910a5e31f86451c15010609b80412a420c62141c8b315d2) (ReplayFast.packedGroup 6 0x27c2f28097113e046c11e835f0cd60fe40f59323121e4fdc298871083d71b7c36e8bea823704ec04f859d00421bc404b86f504f20d7c08d8661046e4c4c17886cd0b4a01b41b290d7016f0ab4154810b016d046e04f813b012e167413c862906be00842f2889f05fa1bc437a86d50cd6046c1ca83b1049a167c48786d30b7a0c941c0884910b207ac8908bd4849b1bc42b4816b0a8e10042c983650d1612442b392d91305046e04f813b012e167413c862906be008444f83670daa172408e86cd0b4a169c09b806d26d6439c487838110924fdc3fb86df0dba14245ea409f913e1bc404b827b013e194c2c593210d0211bc8af816b075a50ea04fc35f012e227c37a824d09a60d9c010836502ae1bc498e827b01de04ec174823f26fa0ecc2e1809f296e0bf49bb81ad0e2214c42a780bd0236079c25943b3812e1684378889f06ce4c741b2802104f604ec37a824d09a64df40ab94b705fa4ddc0d685c50e1e0d7c2c285ef060e1c6418985930766079c1c084b384ca1a74132890f0daa212442c84b28b0b168417e8003064e0f3c62f424d849a16122e8ceaf250e1a0c212459f8d9a17241d49159130513a6093814289671b548ce91210d72364c68993d91879093617e9377263a1bc4313835f04990fe62cf85ff0b610e0658785fc84fb015402c81c283d72c3c12241b78b4251541c094c082771bc404b86f5004219641a0827d06ca04ec333867d05fa1f1c34c822d047a08e411f83f9068e134c1b3835f09d21c6435582d3240a35140f584b30a0a10240db8d990b261704132890f031e14c436981270ba2226c1b795150f921fd414945d194122e7414987f90c3e1e8c2e88ac515b60a4457845d182723f642e88ba68d33008404b8659027619f4333827d0dea542c64983950b2a134c13c83b1064a0d9c1af84e90e321aac16d82d303d609942828d990b26243c2988983026e187c279951511362e7230fc2650ffa1f3c1b786990c3e1b0e5558b8102e22e8209dc0210d4604ec352466b86b20d4c5a6459f8cd6167a358c35b06a62aa234ed1e3082908ae193822a8c3f2e745d08b9b0c3e2ea234cccb716a6190462246298c5217fc7a28c168967196417083ad0b4a12ca314c6291d7a1904722468f8dfa305a337c64327ed19ae31e8649194518a631e86471c8513e627c8e330a82398a313c5a10042522c0888319070e0cbc8ac460d8c1a182c5a88bbd04ba2e0a306d1e516c518065ee85ff17c117f65e18545156117de2a08aae8bdb19844b345e58bca2eaa091c6c70d9e1b34096812318c117962ff8ba68bbb17642ff8c010a762f722eccc050a762f822d8d11316c5167e75e8643194916762ce86f511722efa2cec60b0c06304a2c7c355169d000e00185c88b0b168437985c72916197c4a589828af307042c945779c0a190c62b45718dfa15c20e5c1cb0c0622aa2b8c839282628aa1f3ceed07d60f9c4b58f0488b311642e6456d82fa139215fc277057e47122b1c021042e0d0c2e244f189e214ec29e8bc289e313c45ec45619e5e1a8a1fcc25313ca52ca04fc3f9013e5152259c4650426321c259455983e626b2294d45305550d1e0108343068e51da28ec603180113ee0d98c9d06b23a247588e3b1cd61bf431044d993fe29c404c8a2e897f150458943f198820d5468a439b98860d5468b427d8042194433b827c8207155c081409786be025a16dc0210a51040e1ad909c812f025c25f86770206285c5c78ba518161c041a982db179619045f4862117b50b6e32d8be917b60e6c89d8ab88207025c25f82db09f619dc37a80210bf630445c88a19174e1bf431f835307e22f34081866b036e15a426c41038c7e1bf436a810287e30d4c2fd86f50cb60fc45ee848d227619aa27dc4bf05b6025c33b84fb142e2ffc0ba8b8f174a3024605870103ee0d4c36e920f05a641fc2ac44fb8daa17ec53c8b9114322e9c608870103ee0d4c31f851d09f6479a28ec1750cb641fc169913b0a3915665e5853d0c824fda294c65d0a4b07a435544bf85b605d404b84bf098e12b4a3886a90c76194416986f10e3615a448784d90daa2e3c5d28bf517b60d4c9cf44d9921e17ec1f88bcd172230445fb84d917b912fe16d8175012e1b5425f86a905a60dcc351863b0a522ffc5e5853d0a4914a636a85fb09f62e449a78ba68a4b2e3c9a78ba48a3b1bd436a85fb14f219ac5c88f9f174d12fe16d8175012e0084274426584ca12fc1ab835d1855145e019801f0481144e37a85fb0cd607cc5d345118bf6192c5e6450993ba467c73f44fb8bf629e427cc53d17990fc62fd8bea82eb0fc40ba83f1177104960c881250a5913c629d892084c714dc58d424d8b5a09341318cf5045513a61b3836509c9000e001840889cb12dc26580ee89c70f3c273856085b70b6c44f44b190a6102224bc15109cd0b6e04b867b05b511a627184e5084e074c29542db812e134ca38865d05fa0b6c193831710664ada16dc4d3012e51c438784c700421bcc1b986a90cba321c0f585930aaa1944169863b0be217bc1e083cf0b5a0d7c1b2816b05b6042c2588469092e1b7c5cf4497973e2e6c5d08497175111a625f846889b31b7c0464469921e1b54234914122422c3c5ea44d38dea141a266c70f0b0a1a8a262c5f10bde124c71044c38d46036c16d44bf86b6099225ac01b015a)) (q (ReplayFast.packedGroup 6 0x2bc1c0802101aa011c25f84d50366011c8ce93f710ae215463988310ffe10e41ac8b53184628bc64f8c8512a60eaa21cca571b06364465d8d731b5e25b41d5c14d0b36103427e85d30c350e0627d8dac80eb011c25f83ab00ea467442b87bb07e210e42a08b5319ae35cc1c08e3c87e334dc2a08d2e80eb11b40d98074875706cc02385fb0c160eac2a0868e875711b403ac047097e01d215ec433076606c4236929503660eac023845909e20af41aa8b5c875710cc1d981b10bf613e402386d508b22de45af891b182101d68ce885727ee01d41cdc3ab07e101d62fd839b06a601d4618468f9a7239cc66f8d85070231e228ec4f10a2511b638086fd1a92147221cccdd1cda31dc8f68d82876710cc02386f508720e240d9833b0766116417f83f4876709341d9443988661674467846d0366183421c84150a261f3c37e8abd03e60dc21d9c7010766144e02382bda7ee1adc37086dd29fa0af4a4b8cfe88db10cc2ce88cf014e011c83f82d30c1a10e41b787cf0a26105492b846c8a27183428981f3157112fe36e84be8ce31b3c18083030cdf085ca3b462789be4fa222ccb8f0bf62e4221cc459087118365d285fb174d180e22c8439155517f618586708bef2abc3208abc8b3b29e45ff4585873e110a2bbc3150636050416a452980da0c62269c06d05aa0c5a219c021068210ca256ca21147511b62368c230c7e3092236c6430c9a3402219c0470dea0cec219446385861aa221cc359154910ce053804700421bbc33d93470bd617c42f78315062e0f3c2d6815100b200d220bc67b0bdd0fd618a831702a224d21cbc301072d0b36a918056857b011c5b6426d89ca1aa2126c5fd0a8617da122d3fd08da39820e5c4d3119e2f62053c2450b3a09141268585049a072c1228603036200149ff854b0a620fd413686d5059a2ebc5de82bd16a22e0c053825d06aa4c6215ec6e101ca315c15e8d2687eb15449ff800484cf0bd4219424d8396099c122860304da011c126950284cf10e432c912904cd0e26256867f08c213048c682e70712366420b4267808e091430181cb07ea1b7413380e516a22ab45de835d0cdd0fd613380e5199a15dc23191188397091430181cb0a5210e49ff854f0a9609141fa95028a53091430181cb0aa214a2301c0470dea05d42cfc33b0045147638086fd1a9d12fe36f86e119d10ec65af8bcd18222de45d3864f0761072e30182450a3a167c0e584bf1641167e28e859e8c130264304460b9c86182c66c459f8c060914a818b5f179a30442cf83990dfa193c9e584dd17d514760978603048a14742cfcb5f06ba2aea28ec59f0dc2091428e459f8c0609142cf40fb8dc203ea305cc691aea0e0469845bd8daa46742b888568a3b180c28e8c1116be2aec37e933a8b3f011c5bc45858a9e14a69ff81748237151c08d444d8a520aa21fac6030a3a30445e683f517ed10e6122817482371b1c08d42cd808e2daa136c26d1896190462c426d8c86193c6e34261889a4172086c10d28a50916166931d048a2ec412284390c162f82122c439059a16842de86270b0a08b41228b990b3e0394023872716a22dac5d78541272d09165cc8047036218340d8826d0b3e039436a824519d620e438693f710ae1e94370868f107e3072122c1b104da167c072842f283609841ca853b0489161631384390b7a167c16680472916519c1ca865f0d3a09b42c285411aae312c6e38cc30702347234ec2ff023e1bbc960468fa236333a313c0470b7a10e42cf824d81ca2d445b58aad0dc20932304c139000116f621c82cd008e182c31385bd04722eac3478b6316fa305c1c09397172a150c29a82ff295a2afc0c38bfa8b7b182416684390c16189c023948b28ce0e5432f950d0b79187e64081810ad249b22dec61f0b7a150429a8e4718da336c6bc8e2f07021a7469945bd8b7a091434c9357026e13cc28c93388b7b15fc2de869d830e0bfca56461f9082159c12286b30c3d1a6634c835306b230ca34ccc4706aa346230fd19d0e5a1422304c60b0872176430f81b1059a10e43058627008e2d8c5be8b950dc20d54304461f859a10e4305861f0a8614ec2b387271679187e16684390c16187c313c63b2222519a30fc60b087221043058439008e2df437086098d1e4fda130c1b11992370c130911a8b7b1c0437e8d508a131424122459f8b3e382c3218c5a8b3f18f43248c588b0b039412245678a86150458b44b38966142635d84ea89a7150c29d8ab6896709148bb8b570c862fb222cc35d06b62d3a21cc2cd00420d021a4c2f5069106462a3819087670d5c1aa8aa4859b1bd416681aa87631bf49cb42cd8042100c32d80050c12011c1788bdb0dc250d4377867b098a0b342aa8be904422f2c74b8541267e06821d5c35306b230ba1c0c25d11190cde010804085e3011c5bb424d86ba42f211bc3790bdd07e613e9363038507ae22c83be827715a40b5854706564c34293411b8d9a15a421c816a813f3cbc95a871a812f0eaca0d40478de2025c010813b05fa027c2ce80470b463c5c23786d3047a08e411f83ad06560d7c0fc9179250d011e11b813b013e00842f28097113e167408d81eb233a21843e7823d06be19ac1fc823f04720d9c17e86f10e1e197c2df86d3008e0cbc1b28c3b066e243c1b8815706264fdc0f383810b26222ca8842378276) (q (ReplayFast.packedGroup 6 0x2d8c2ff8b5e8047059402386f50676008c03a803b0c06011c37a833b02ca029c01082010d320bfc3f38c8322e654c416e813f030e0d0c14385e506b22d8a143c09707520a1a100c6f5008e029c01d86030676059438580210bfe080417f87e7190645cca9882dd027e061c1a183a9012e0ec4143c287079e0eac1c942018cd6163c5c041c98e1e1b4c09381c88007055c00141658dea01d401d82f1008e484c21981650a321c2c19d8a1d17c2467442b88550fea1ffc5f7814d26da344409b83c104010bc6302803b0e160bc45c78be90dea011c19d837b17b6320c42b84dd12010bc6023860516ee1b8450b919d10aa1ec41e18be882cb01d40b2843302ca0bc2059c0b315c60d6c68a4165807601d4010838b143a301488d88550f621ffc5f7952b17f6107c5ca842302ca2afa211c35b17550e2e01d87090e0a00843028bff142e446c42a87b10ffe2fa4a958bf5083e2e3c1c58ab902cb06c40b285550845107e88d88550f620f0a1c5c605083d0936a3086d281670d4c1ab8aee8077011c059838b007617fc1268b7887171bf45bd424d808e029c01d80b3071617fc126937d16de2db42a084d487571684a9e8429000612442f8438b816600ec178c60505e10dee8908be881670dec059803b0c0a0e2c5ed86050a762ffa1bdc37b016600ec1d5838a8767060493643ab8c0a029c0108bdb0a8614d42a08ab917ea2f2c25d8072871702cc370803b0c0a4f5c605437b876602ce1c5837b014e02cc023931d075606c406a43f98dde0cba1d5c4b30dfa1bfc2d0802117f211b4377832f074f08e41cb438b814e0dec9be80b309e2029c01d85ff049a44621bdc03b0bfe304437e80a700ea093405986e1074d093631e8c1126fa10d2122c6ef075502ce1fc80b3007617fc02380210dea093437e80d518220bfc122424d816600ec053804700421bd488c84750bfe01d430085410e4e2f32059c0a700ea02cc370824d0d761bf450d8abd17be04e49a5424d814e01d488c80b3849a4df422385430c0101ce2b4827b28661a241bd403b807601d41c58be10866129c37086fd00e6301429d911b09de4fdc31d879b01664c9426e8bee80e701d40398bee89df129c37e807508661b84771851517a101ce03a8a1d0866029c88d885f0ed221543ff88570fea1b8437a9213008e13740a684fd07820a2c27d84bb06760c5c09b84ef00e605a227dc4a70dfa01d4771862117a10e2e02380a7071600ec01086f508eb12cc2368244871701d43008433094e1b8437e83f907160e9e2ee93f68717129c37e807508661b841fc93f70a821c9c5e84287826603ec0d242458b421bbc36980fb06760b7417b40fb80660e2c02b403b88ea0fe403a80a701f6146401d8b45088e1bf49be83a727ed00ee03a80fb0a3211d41fc8245050e18042a18139217a00ec8ce428781f611d4053937d263a01d41d385190b7a305a122c075143903ee23a83f900ea011c122828715b203ec5a2428788ea0fe403a8047050e33f46718d09147e1bf409c91b487f301d405384fb0c520fe411e827889f74df498e94b6850f1b8403a8245050e180450e911b02724fdc01dc03b10ad0a1e3708075048a11d4053937d263a13ec88d85bd27ee215c73b86bb0fea0a1a27dc6e100ea16f454f44f98062109a23ac07509f22afc5f08a1d00ea10cc370813900ea446c95088570fea13b427986bb27ee18ec77185b708e913e603a8abf0a862f82236c02108d9135636a884910b244849fb86e116e112ce11f8110894f01d460b446d85160f3c16a4447957e17fc55d443996aa0bac5ce43ab8d1217ba131cb0f04c6151429c8e12848b01d4053945d08720eac9be8605048910e61d585ff087214ec2a18b388873398c29f8b2084c71c0c3858b0f04c6111a1d3c567074d10d631e8f4a8867011c5be43b380ea482a1d5c3ab164a14fc73343ab8a76150c59e43a79c3a15145924389808e338c3028cdc856b0ad479142e785fe0e2203ac2e7014e0eac03a84bd1fda0ebc1d380470dea008416a82f7046a0cec26942e7875601d4053843505ce0ecc306843308b211b41a9843904061472219c65d2a3e10ca173c0a7098e10d4278807507661834173845908da0d4c28984398a222f2c3208c0a85cf029c03a84b709960d8c1734435866e01d2219c36305b50eae03a80a70756035c06d84cb05b50ece02386f50b3d0eae03a865d014e547c03a80470dea167c03a82e707660d8c03a865d0042100c306845906a6029c2f182d3008e12fc1d543b380ea197401084030c1a011c25f859d06c6467442f881b119e01d432e80a708b211b41a993f707660b4c83f86ab0a22129c24c8bcb192219040f98abc87670d4c1d5d19d25ba21821c4c1e90532235a173c65d004207a419486a480eb01d432c889f0e4601d432c80a7113e131c908925f008e1bd40108791231a366419d867105ce320c8b281fb22e50b9e053889f00ea196492f951f098e10cc0579211231a366421482e70216243c1268265008e12fc36a919d07124fdc42b84350bee15c45e74389808e12fc8ce88570fea4fdc259951487033bb42eb82e19fb23e4c7779068857b0bd43df40d58e021bf45c940af8cb212f413c83ad05c241fc8f885a5042501d6219802107660af41c4807501aa02bc1c08e2b1c2e14dc72b438188660ecc15e838900ea) (ReplayFast.packedGroup 6 0x1374160460998922bd46bd86091b15174e2e98e8e8dc33d2432e81b9055d0eee7388d4d293e0d4c1dd46c98d92439a36fc7010dfa354a35bc35b06a62b9a359c61f21cd10169c9840523cd19e60ee818e8c0b45e41648369006619e2202c405146917d60938034835f0bfc9ab934d035e052221ac43500a6052228cd29b0e35142667c8feb1e42058480d42118422164a268c6111fed0e0e1c385f485971b4436582cb07060e3c21291b101d649b2092c1290a8e0492243c2f9081110fe378833123060c1a1f8c5b325c50e6e32886770736026c35386c71912120a1cdc09b042210fa1c4cf61084a03ac268437b8aea5032191c15f006a350431886370d0a09d209dcfdb027507d61b3856909f6151c1b2930d032d033e0fa80ce8567090c044419d8946237204dc67701361c6a067c0cf0d420e6c0ce8d151a9630bc1f882d925ba10520cec701033a4fdc36f86e119cd06761bd819d19ba150466b419d85ea0c8a067c39b0046195489d819d019e291c6588d3715c6350c37092a0819f033c24387010712134c15985190ded0ace26986490e662b2c61182b3191d0e269fb86e1071228f456b813919b907d6350839b03ea1adc38086b3233a215c3fa86050a111ade3028a8683eb07d43028d330a8234f20fac6050a32467442a87b103ea15046718e5107862a0a0faccdb14ea0f0c713419d8ad206740fa45099a6634f41cf850887131bd435986b7071107362b485470e060732067c0cf15de360c09c8a568e771bbc2d492e28aef195489440cf8e762bbc6c18d9b14ae033c95044d389a615da1c4d3f707761b841c4473b8e7619243268db08e77311c3228c408e7307dc0714229894e08a40fdd4ad0e6a07ea39bc8310e9d1cd6074827711ad1cce3248c7709a6192409c8aca8e5b1504a4b472b80b6102234cceb91d762a6c7388e8f168636cc31e835b091910160f78ad0816702cc57240c58f161014062403d8d2600f40b0815287371a64302839a8e43092c0b08ee88e270b6439840b38c0a02ca225d1050b0e112c293470b8e261c2a38fd3a924861a8a144c60d051104969329483024915e62bc83da89a7134c3228a2e8e3b471c8b187c6817302e403c45cf8b9e407a05cc0b901ae1eda389c35506b2346a386ce7b0a6a3aaa385cc3506a631222cece790b3a34fa384c96313ad1c1e94e82ac87130e24672458f8b1e397c29c8b26887f1b1c21f47058a6248a4a2e47038a8e511237bcea11cde4a845a046dd8dae1b6453f46b98a7627ea0bbc2ff05aa05dc35c443f8ca210fc31846d5a93e0eea35dc6ff0e02351a35cc6cf083a0b522f3cb271cbe34fc70f85e71ca51ab673d8aa316923aac6ce8d548c4739ec68586231691107620e92b08d431a8432486470c8a319a350c6a11942193c71f46a18c96193463645779466134e324864d1531119e2bb82350476134a12cc46704b22b9a34ec13f02820c3c1a186d28b7b08f40ea44a58d9e4c4a1f2c5bd1831066677689bb07ca3e5c00084a503323f72349c909121a4012252cfef07ca3fc2250c63f0c7a303224fc4a1093e12945e844a1980a12845e441238b42048a347c5c9023a169c2d2806c8bbb287c2ee8b7e8d1352fc354466d978a155c5e343358db20cd204ac6330c6a02540af46298d023aba310c05b09d1186635091048c1b00c400f81428c17016c22b424d826e0c3c12646019e7e0bfc19745ff9f6a3f0c30c8fc4859b1b3436482cc8bef09ec1ea45e3a6e24ea4a3c45dd829a2fc22e9c14d1a0516f65e9840d17f9167e5b7814d17a9167612e8c7e8b1f150c29a8b348ae311943324567862a0c5c02c914e85f70d5c17d4521953a34140a68e908a3b150c38083570775107e9af823d083e0c6a28ad05520a21a4c82044918a9651ca0b5c3670de2151c1af856902d6065c248842701ce00c40c54513956a14d455844fb8de205aa243c4871cae14e458f44ef9b32117439144d78a96061c82344d58126023c15644b382e24642131c70704c50fe636583030c3d0e462d083f886170c2c19584191d360cbc1c88034895707cc4bd421792da085a253c35111ae07ea23ec5471e9111d602c88808847302c3228c16882307bc1e2406f829a2d5a035c52100d601ba1f1c2ad27420aba1d3c3a705fe459464194ad047e115a192d35709560c620ead3dd0cc2171c36795310649056e0ad81db21ca035c0ea847c878b2bcc0fb8b3c870b108c54891e91b4501ce7ed807286970d4c1e241938aa2064a0bac17507c50076015801c8683152c9aa41d9870a4562070c0e10681045e08b81d8861700c420840978b4a025a045c6d501150ade1a582b685bf1bf49ed42b18a920b7a05ac5450169033e35680ce84631904158407b861601ea00ec01d046111b629b8904886b195c9f5442d8a8210b216ec2dd0aed10ce25c863f08462a448f484d688472bbc4ff81f7166d107e02d929287630ec41ad835313e50ec64fa835714810d761d88aeb06ba30e21d8c35906b62b221d5c3ab188a0d7457843ab86b20d6c56643a98752343c1ab8aea87530d6c1a98ade872735e41ad8b16871f1b4433690e687170e1c429437b944a150466b8e25029a29c2178c29b0b250a1e0a69241233107fe1b1836103fd085e1c78d7c840315a42b58d9882cb0c4c10b948a814f0d54503407596962d5ca958b588077))))) (q (q (q (ReplayFast.packedGroup 6 0x44ac5d680230a6a16743a7890f0e16022c19d86d50d6604dc0f3898311324b5a12cc7270a09023604a802304b20232135c5ab01f61b4c14583cf035502364878b97011a303a12cc505001e02540118d8d121e153ca39859d04b204dc38586db0da9096619d800f130608fc1fc401584b2005460640958676003c16492952546194433b860508ce09ac018801f05ee025414c812085930acc282800f0e46194c9094173a98e05ca113c22718dd099e42988ef063105ce36f8c1516fe2e5c60c8be317fa0f945b286e50b361b6426f8266802b191c27a400f801e05cc00a94350cf63d240f283690cba036417182c9089a0aac22d86a6802b10141ab8405085200540b9800f08b20e24199445982e64c7400742ed85da287a199c74f066510a60b9800f225608cc073800f02e644ac11984050dbe2e5c214808d98322dfc5f88be317fa02345e94429801e19e40b9823304f644ac214931d080a3ae45a18ea31c8205c420690bf1536174c808441f883e2cd429b8b18883f151429c8e30846744ac37785a90cae1a04044858b26460114119440582e6003c01183898b52195c3408633058e0342199c08b0dbe30645bf8b9717e22f8c607859905ea241a117c6cf045d05de34085a902ed05ce00786ef02e61d0c5978643286a07941b482c30dde090c33d8f5d098905ce19981730c850d3e324864516b90cce00782b3004652f42ce86d909f2039c20242ed980e2dfc5cb8bf106962eb2118c2e916ca30645cb8ac10e4a2ff412e817120f105de1e8848f06664dfa0b9c2b3001d05760b884e10461052e2cc859b181104f66c68e751cf619a42f3407189be04f2007c00f029605747a4853100e2008c1ab8c19182a2dfc5cb8bf117c60bd426e86d90aca1224727864117a501c6011807108fa2f8c4c686d900461b7c60c8c1516fe2e5c5608bad17fa166c17a81710d8a1f0c176415d801e484c19d841e8297003c32b817326460e240ae87050a02052c5cb8b7f181e1c0403882f5182a2fc45f1834f17a5052e00783890cae05cc0ae850126461c1422c814b02ee2dda0a5c4bf095617ec288814b157512ae55c8bff09562e92280c23d20490e261c4800e82e7003c0b98389868a484a0b9c389001e3d240b9855287131404007838904d6484a1c4c501001e484c1c4817488b3140422c426b8d9e1b2c28c826b09050e2633b85770cae131c35382e30a321b1c241863105320e2430683188a03003c1a2c23d1e2d0b2e7a4921284b3192c27a41778bf62de2007c00f0a0901c60388cef0dc6341a038c6e50dce3a52007c00f00e204bc90940718a260e3c12c8513001e01c4909400f8a260b2c1a2822d047e1c9c0bb80230e1a003a0bbd3ef02ed0d1632f86cf0b8d0b2e28982cb0a8e08b41a285630a02507433845638046003a1a2c5470a260c0c18086cf0ca61c541a285c48a8f0b2c78b86428597144c1c782cb00461b242a386710a0d0b2e165823f0a260c0c18086cf0ca6158c38a42cb8a260e3c12c86cf0ca60b2c098464f847219ba2c7c6ad16c6193c5e845638ac64d82289c5050a260fd619d83f48a270cec52a831500b2115c0a185130252439a289ca5506760c5411c87270c1a09642d186530b1e1c5433985d0866b2f8c5e9872516ca0cd456043498a2614e42a18bd684b3008c12c83488e1b02bc280447797c22fbc23b8abe801f003c60d46bf957e1ca455546b7981e2fc45cb8bd317c6137438094968cdf0d0c33746438046035460c8bad16ca005432186b6820707cc08141198cee0484351811927150d261a48b648c0b194433b809b0d8e120c302863086932ff45608539069102be32c951f015d15965fe8c0717e2155c2b2434997fa30645608bf116fe2e5c1a48bd28acb2ff45f18ac116fe15945cb44b397fa2f8c56084b3172d1ade60c8be316fe2e5c12e86d90d7d003e60c8c1516ca2e5c392800e85232b441488ae68bcf179c73c46ad8c92191c5a9458fa2f23aba2a3c0230b3a52f436c840489f31bbc2a384058b1e1b7c38588690ff613e436f858f080a1ab21abc6b715ea0d5c68d40e784f61bbc07345358b3a1c3429a8cfb1a8e1c4c6d047538dce13742cc8442811b1b9c04643bb877636ca159c2b301a1151e4a78200899f1b9c2cc940081cf15a42a384cf01cd06f6399861f03791d4637f870114891d3e87d863f24291d3673c8543168d188e3118aa28e97253c2b54713992a225c754459d9a7e33946c58c7f1cf6167438943f18c1a091c1f843838706172a3a0cae70a8634fa356cdbb16922a8c0f786ac89f31d0427c474985a6508a3a2cdb9168e354c7548e791c362a823a1d1bf05921462202c26508091d0657a8a5d0272362a39fce150d1515ae2b58d9887f3153c18b83f92a21074e0e983508a3319dc28c45e79cea166c2f347158c6e18c434293a48d9327ac45f8947123e266c44189d68d7f1adca1e88508d77046c7ed832e8b2f1aec6548db3198236d46bd8d8b1a3636841cf85970dca0bd426f84428d671c2c8f346098c12297231ccf97242e00022c2cf1703aa06c22b5c56903521b242b544f99b2e4db46c544698ad21afc36886cb0d650d3e2cb84dd0b09074e1a787150c7106560ca81d305f236620e9c5690a8e070423480e70a4e13e40e9473d80023b9c0b08f808e6716242b546f79dda0fac4dd42c18dca) (ReplayFast.packedGroup 6 0x94306814300b604c4a5b800f04ca04dc282816b0113243c13180230daa0222049c093011e034c06f82a682634fbc0d28130804b003c1af802481c300a401684e6815f145c24b4089827a39e2012c0250a090116044804527f100961188983045a003c17e802526b208cc8958118804b08c40078983015e1b340d480e10a2e054412984e7004a13ec33d80470dbe2f8c04685431581094e4c180e102a2145c11880af001e139c0b585690111038611880e126fa141a070c1a9046218a400780e103f508c62828983001e1bc417e823104a608ec8958507242623e432e82f90f8e0e844c04253801e094c1338269025e07d2134c9830462054428b84e7015d099e129800f130608c40a88517015e05ac2734253846202bc36681a90906484a118c00f015e260c11681a905fa4d64132872728ea08c40b582530cb20be435586a304c60b4c3338047298e1d1430485e705261fe43fe87a30f9e0a441b681ef143d094e0d480af1306003c17e93590e4e07ec118d3ef1d5e11bc9438683035a50ea10dc6cd05fa0c1c1f4825283f705ac10d41cd8096099a057c1cd03f6003c28283670a0e02bc17e86f10da644ac25d82310b52500c13d831902a209040c5805521ce4e242324231a256003c37882fd063215dc28b808a839b02bc00782fd0de21b4c4c1822d039a16a408cc0470231073600786f11306458428282fd0da6046c1b380af0462073447c82f905b5099e8b782aa8463145c2d9839b2425086e33c8047046108461c3826683f7141428380af001e1bc40fd912b075e49dc4c141fb801e1bc417e8387015e099a0e9c0d729c107360579212818b008c11840af8a0a003c17e86f10da6168c9bb80c502d607d40578506818b003c17e86f10da616949bb89830b8216fc28380c505f251c47978980818b003c4c182fd0de21b4c2df85070b4a168c9ac81cd00960314215804703f5073600782fd13061bc436985bf0b82141c11f8367031e169c9bb831704aa441409a871d081106a6007835f001e0bf418c821b18de003c17e81a926b20c6414c85050466048490941a9801e0d7c307898283271b4c036c5a3242500ee50e84a31419003e00782ff1e7e00ec03682f7030e152c74d8351043a083c197832b12ca106431783cd061501b60368504828b0d6c2af406d801e3cfc0a28333047600ec11a832b00da0bfc23e85690e061084909415fa4aa0ab405582ee828b01b400782ff07e9046660c8bd3181e2f8c5f8834d00ed01b60368333047a003c19d83a680db003c199823f047200ec79f81cd0a0900ee2828119001e0bfc01d82f706c63cfc2a7814504064da428b917305a201b48ac81a922c21c5c1b082970b250516007803b023205140c985770046303a0a2c00f0076153c08c82ff05ee3cfc0a280cd046a49f4653803524261bbc1354145801e00ec391854f02320bfc17b8f3f02a2145c33282d1028201b48ac888102be08748b081d303521c5c1084119801e0bfc01d82f7047a051432c81190f41051601d92250a0a003c17f803b05ee08f439186530046536436d808d96ca2f8c60d808d175900ee01d81450357198c8948504828b051400782ff05a20cd4253414584b200ee00782ff1e7e00ec17682d1094e09a40d58f49286a0d8c0a285528357003c17f82d1094e0bb419982990626016401d81790046263437782f504d20b1c12d841f09d2050c2ca8505001e0d8c8728d8d026e3cfc0d5815707064324a1985550c46177428a43838be2199c5f184ed0ff220d430e8c1885eb198411e85a1024e0e0a168c2d1001d0bb601d800f05fe0bd425382ed066b11d4199c7e7001d0bb600782ed0fcd0bd601d800f26ae003c8db82ed02ea086c068829f85fe0a7ca5642ed801e46dc37782ff0b4208e436980d1295a1cd488f41458cba1c5c38c814485bb2f8c5b28ac117a60f946078099073e3f0a14fc73504e507ee17483e516ca2b045e98725112105d617f835111ae09ca067c2610812001203ecd7b1b7210346d0403b801e0bfc79f833b22ca320c253803b00fa08f4134829f05321aac1b184e502e901f6007833b22ca0bfc64184a70436016444081fb0cb219dc805807d228a1a8a01dc00f0676459401d823d242500ee007833b22ca320c17f84a700b2220410d81fb0ca6096c116807d072a1c44298858f019e1794223803b06b611dc9b28414819f2ff437f833481174584965400f801e033c045833b0a0a1d2c2348316830b083ca8840518a96061402842cb8d0a1a0c07740cf819e1412164c2f5073e1d4a073c23504760c3419740cf819e0b7404580e70592003c045854b0596033a16ec00f0116195ca2f42c9801e022c2a59473019d05de3739188819f033c28241598ca6517a067c00f0116152c19d846902b20c5c2b58507098e0ba406787250bba4102067c33b0116003c23483170a0e15ac26387230046194c067415983b601440ac4173811205dc9a8409586a61752046c6d92725022e046817307fa02540078023011a4a541648173121e165c5cb835301161b6c60a8b7f17a62f8c5fe8c1902961b9417a84df07dd05ce0468173286a19ec2b7836905863d742834173812a003c011808d252a080c0b942c9801e0cec046809500461964391870905ba00cc018801f0cde142a046c095011a008c176408d801e0254011808d04b2)) (q (ReplayFast.packedGroup 6 0x28220abc5432311009692183db27520092064c5410191055639f94788293067c839819f1f3a3f8a0a3c55708d9050e08d838f065d040e37f8102827b1bfc2ab88390d5d04ee2d886490c7a2d82098cbe117f62afc5d5812d9c362e52094c12910122f62094c5331919049e5ce853b174504963cd81550d41048e29f86b8824319143268b6280030004308828d1ffd0466506839f141d042e38086fd149103d623083b504c1031626e86e30885030632b830525dd02ce32a8271029202c405580b3011e087c46b81ff0596106c31a40b98816096c31b40b783e22bb2022c6ef008902ce2d7841c811b1b9c143407f8c8e470203ec273031d01e679f82e6800f0bfc08f8187000e06d2030c7010dfa34ea015c6f5000500a636785a50b4e14a2012cc870d4d008e50d8a051432287403f8a06801f4b3406740038a0a003c1af800f0de20bf4001912b005608ec11a86bb0006008c015854f24fa009413d800f06ca0d9c17e828301ea00a401692c70626139c19880c10b1250ca015c0230006080c012827b001e0d941b38093039e0a0c6cc81570a0d000e001802504f6003c1b283670046018403c8151005602443db829b00e500ae2a7820f2302090401580ee80f3003c0118723004a0bf418a8319027e050403c8fdb06f2023203cc00f00460d9c17e8319027e0094001806104f60d946409181004203ba030c7230a9e1bc403080b30a2e054433294350ad2139c640820f24ed0186391854f0de20bf418a8319028201843329435064e105c2d682250b56023c2c4831e80c30d9437885a90d02011436984fb005e09d2001c02500461c8c2a7800f0de20bf4a9885a10cc21c9c0e480610472170c05b831300f24ddc1b283670662000c28340799fb60e42001c5a101c2138c001406180461c8c329800f0de219848df872705fa54c401285a103924ddc18a8319078e141c0b2948b1fb60762012c00f06be01840128023252a484a030c259004b003c011807d00c200942828365276e1bc417e854f06ce080c9ff851702a2022c03c8313087d01e62a792c7030a01e429182d680c3484c282807d047208f4011800f0de20bf4a98854f0e460d9c2df86d3039202dc1898061043502de03c92c700810096007835f00fa008c00786f1004a4a549b486770a961c6c09093a7028d0096011800f00fa00949094079830a01e402a80b8804b02cc37882fd2a6208f411c85a327de009419786d3006204fc099917906ce536c2a885d081671bc417e87230aee195c329815101660504189913318c502ce1b3854f258e0614640856909f61a141eb407d801e0d7c011800f05fa0c64378807d016e02cc7a4865d0e0e152c637802f044d02ce0599212816f008c03e86570e461412059c07d03aa008a04dcb5b0a762d5203ec505004201f4011800f05fa0c64378809b252a0e2c2a7836511f20d9c09f82d7039e1f1c2b487b7037e141c0258486813701f4909408d8de213ec1978625045501f6010800f0de2008c39186590ca60bf418c813f06ca05048df8315064e537409d869d068607642e440458b520c4402240478942108a012c653004901061a1832e804b4fbc1914023801e0d7c012800f0de20bf4023802300b20c4c0a184e90ace00a4094812324ee010409640238a0a011c03e808d0cba0094023860d001e1bc447c82fd00fa04bc0ca873b084a547498f860d10a6065401182dc811b19eca1a84cd0e2101f60078047004a1bc417e8367025e065447c836500fa0fc4951812101360b94077407d808e003c378802505fa04bc0ca860d22b21b4c2d180b727fe165432c819504c6160c38d85cd0cce0e5401194c7131a1d142f384eb0ff220d430d861d00fa023412e8a35192a386c568408d9a6a10346a3408984c201b62c383a2808f009400786f100da011c02c814309d204a42d485a124ee06ac1168118808f01b4012800f0de20bf40238089049e02348bf80b30cc6057a059c5050112011c0368025001e0d9c9b580b306ce093c123860d0de213ec7ed90e70c2e141c2f085e90c5a0a6c39540b3804a003c1b3936b008e0bf4378806d011a02248bf80c4811b18342d482b125c50226023800f00da009412380d118de02243319255055a02ac1b282ee81131414036800f004a0d9c023936b0a9a0d9412380d118de03147ed856905e2003c1b380470a9a009403680d1048e31bc9b591290c76197c0628569032e102c87384db09f6199c132813703ce008c36f80890e9a1d0434c8309106e1f3c1b88af50a3a362a044c06d01a2008c36f808c808f003c17e91d3008d01162d480450da5011e007806d004a1bc4044810b008e517409280b300461ada092c6610b4218842e54047801e0094085808900da04dc0b5931d02323b8c131890f008e0eec1f285b90965042e068806c816702cc1ab4089801e01b401280d10a0a091c8bc81fa80db009400786f105fa01b402c83130286159c094812c80db003c03680250112141437882fd03ea44a432f83f0811301b400780250c1a1bc417e82b122b2064a036c00f00da009417e80890a0a02de12386f102d631bc1f88661016d02260078093004a183417e86570de214141b387112646160c8ac871b0c560b2c154810b055901b6012813100da52dc132860d026e1414092808880db003c3788025026201b40934131a426) (q (ReplayFast.packedGroup 6 0xc6c00186e906320a2c04280b10d9e0c0403985ef0d0e034433d80fd020e1b4493681dd03ae1e7406a852f0216044427f8047025604a408988cb022e2da45ce8aab17420bec5c041178d62479a089c1290256011c06a84b51132043c0bd83592726097c602410b800a0c6a042c3ff010902c618c86cf00061ba49ab831b06020a2c03985ef0d0e091407e81070162044c0eb81df24da3d1c02f40b186321b3c00186e926ae0c6c180828b00e617bc33d80fd020e0bcc00283b101a2042c08884ff07ee1b7450a805f0246046c26480b10826045a08dc3b10566042c2698413141101ce82680728227000c18c828b26ae0c6c07e810705e62264002811109fe0fdc36e805f015a0acc08941178dba293c52b8a37149a294452c807709ba133a089ca1b140e13c49ec8a04820f008416a40fd800a0f3c14540f58902475c35540eb8ac21022072c0e502fe1d6a065c0fd01950396238843110d9037e089810708c900be01791608107471c04f4081970e2f7c5e18bd706a6492202bcbc517aa2fa45f680f717c900769c6800d8586035c17740058676003402b80050b42039400e400580ae0cec040800d0dd603d4041830d131e140c37580eb000a09ec06f411585460ba207ac05701020c6418193570676003437585030a9e06f2040c33b001a020407285a101e9039618686eb03c203941668f2701da092207ac081061a0cec00686eb131e140c040830d0676003437580f504f6092207ac50301020c34041833b00ae003437582cd0da616a408a800504c203d42c38e15022e32ac1b1829b023604ba08bc00504c244142c6858707ba49b422e81dd0332057208ac67b236e17c2040c05726ae020418185030da2003419d828b22be064400e8005022a057408e81170c0e287208bc607022d04760b58bda822f2fec5d5812d17c104569ab867b286a090c2f540f58382164406fc24904c10076375811d036e007412882cf01da4c04979408180ae0c62039c24328f1015e19d800d0dd60c3c02b813f0a061c8c2a780f5058e037c36980fb22b201cc1be85690b2219ec7a683dd09de020206fc6cd044a037c74b40f581ca008411240e58da603eca6040818c3e41ac0fe811724d9015e8728313061e0cec00680e5051250c437583970c1a140c00280f5022a4a042c885870b1a441402b863b0da616542d480812256112c14f938504ca243c2f883490cce05740cb8195143a181c50b419583de06520cbcb6917022ea45a786c30579065609585cf0327479c02d40818dd60e5c306928100ae1b4c2d494310102149c097c22102ba05ec0978a0f141a286c50980f7142d04be0f7812e82f72e745d28b9b175203dc5d0415d957e181c55c412fa15e0fac79241158c1a50c42fb826081eb140c30682892862045407a8587286903d634480f4822b186413083d5297e03b426140e586260394a45402581da48b2006c021004a0c3408a800d06761be44c781e30106140c0bd8004821f2d6c5ab8b4b169e0d2c5a640898d3e0cfa040cd4128510096281800d022a009419d92950102057439182030df202241ed93a9248632e2044c3b5011100960c99357004a0216042806d81ae082a012c503021e057419d8115001a1be409783b5004a1c44036826126e215e2012c70f0b1a0094130410f82ba04540878503022a19747a4800d22560ed42c6871f04c1064e281833b022a057400682890c1a0f64a1886f902f709842c383a32209043e32e804b010a0b9415740c58b320312075c7230b2203ac15292e881d71c8c2c892e908ba4a32074c2c501d203aa040d4310096021404093570632035c087854b122905760068004822b003408a8004828727bc2a18a0e82571b5c36c8bda822b05ec0cd8c1282032dd40a68be681d7045417740e59c5a1c9c28140818096114c042400d8676003423780e50102140c2c3858d28f24ffc245815480b72da40a68b9e801b0cec374800d00b6140a006c33b01ca020437485030b0e16342c8812b28e649b400685c3220900360ee8a53001a51e433383950bc63c5c4ae80eb01aa14ac2608c93069216540808b83175e2ecc5de8aad02ba2ed2080c6f715622aa45598abb05822a9a072d4310106360408e408186761ba412a85e3010211bc130850301ca0c3c189868f0b9a1724938950b0cc21b3408d8229263e0ba45a88227049611445b540e58676178c13080e508de1ba412a811d047e08e411e830d0e4e050c391854f2a2219642df832f29e2064c0ca8a4b14c2288c0808a68832b153c01e83ed285e15545d88bb516d624445d9419381ca36f46258d571b92040636c81012725050e374814328ea53c4505803d175d0206040850281933fd479481612045020619d86e900b604ac393950d22ea02040ca80c90cb20efc908879106d1032619d86e900b604ac10087270e66032419d86e900b604aca8691751902020478b819501d60da493680d90aaa4f145b58a0b17662ec40dd90b51559016e187805b03250326393833b0dd204ac100873304aa178ca8691751902020478b819505d2032428480eb06d203649e281bb07ce1afa075c0eb0ade05520cac4a526b103263a88a091422281c5098a1d141a283c1a984e1019104ae09582ff03271c9c960418f826a06d20b5cba5142e2ae45c78e1b17e905965ae82d91819057e50e8a0505b2) (ReplayFast.packedGroup 6 0x1bfc37e8a13053a286a052c023142e2834325803b0dae21a43fd8a11141e04648bb409d8006032c04e81430076008c50b86d7141222b427f8a1b118e1bf431f91e6813b000c376802b118e28240118a170076050c07186450dae02748f387010dfa281c50d82ff008b03441638044813b038c011807f142d00ae0158a1f012f13fc065407f8bf2286201dca0f00fe00ac50f80cb007613fc4f78a09079a030203fc02b143e032c0118a17141a01fc50c85f901c600ec45684ff13de286c50480f706a6284c1e98a0680ff00ac50f8a0906b627bc1ac8a0506a6281c06680cb09fe28543758023142e04645068179066e286c0718a1101ee3d3c509840b02361b3420c403b86b62822011c12d007601fc957803b00fe44f45028097014a1a3450786d90136185437e81b1140e0d54427883500464df4065407f8076283c36c809b13de01fc04e8a1b0dfa2824463835b23cd02762da850280ff025c31e864914360d14502403b942a025c3468a0f0db2283401d864700fe27bc04e8a1b0dfa2374504409d824e221c2d18f17013a1bfc50986e9035a078204ec46f072a3c5c11686530b4601fc4f78a0d141e1b6404e823d140901fe5078a1109ba025c50686470d1a285401d86d90136045c2bd88170fea201c275839508de286c37e81a700fe284c2488a050362029a08bc127142a283c36c809b0aaa155ca3c8a130cce12440ac8a05143606c4503835504ba4f6436082de81830d4c5034097824e285404b8a10814b191c3248a0d227a281204bc6ed01c6025c05280c1280e196404b86f90b7a045c20086ab24224834645918d005219c40cf85c106261b4c09981ba822f1964a2f85bd017217342e28187047e0c4c2d284b702b61d540d2811102fa1394085c5751c29025e32c87db02d6025a052c0e3013619649bc80a501720814463810b13de2a9c55d8aab0dd242fc1a5814d1552405c2eb902105fe020a085c8ad217e045c5ce8b6f17be2f0c507835b029a1bf4320810a822f045c504805b035d045e36c835b1fa6505c5068a1b0dfa19048f340e3825a30145d581a9177e038c55f853f06b607cc50e8205022e2f8436c81391d8e479c0b691a6822f04dc5d580e3157e06a45df812d180a2f840d58bd1022e197c8cd8be1175628740968c0501c62afc0f9835b17f611048f187fc822f2f8436c813703522efc0968c05143a2eac0718205157e07cc1ad853f181a0a241ce90531db242943fe87fb10d20c4c31d8117024106ae29f855907322222071ca1d03522efc0968c0517c21b6404d8bab03ee038c5ca83cd17a227141cc88170fea45dc5f740e38e020d4c8f380e30c7644ec24f41a9975604b46028a1d03ee06a45be8bef029a2f840d58abf035f505c09c947c835704b40158c1b1756301450e81f703522df437490bf17de05341a58b9517c20bfc1e68bd103563b2c0d785bd181a08441cf901e835f2f8436c812d01362eac60281f716c6163c51641ab825a2eac0d48b7d143a30145f7834b172a00ac60d83cd17c2137436c809b06c60d8417f814d0dce1ba447a944103be03a40d585ed0b0a54c45b181b10b1e08e41ac85a3065e04f45fd41ab975606a45be8a1d025a30145f7834b172a0d8c88a80e928820d840ef8bd117c2137404d82ff029a00ac60d86e9217e0f7c606801504220e7c03b8ecf27963e2c78890430fe60a3c01c87b1056a0c820d4c02b0dda306a0d3c5370c4d01669488058800f3cfc003419f847e193a0cec53d0e5d066e19c84ff000905fe0588002812f196404b817e81db1c640f2938d0d49025ea8e809701d902e60cd8278816b020c4c0409d813a02e405a419b875a4df425e81868333426c1118fa4825b04b406541979f5a3e9c27b8f80832b09dca6991868323501c50f4187877e45bc32c947713020e34075417fa856519c1e4805d243505ae1fb83c882cb0f0c9e791ec81674d5c05981af086905762018256828f09f400186e924ed04c65028a0927262872096c4ff000504a646e8b9c824f00ac50f40298052324a091ca7d03e627ea08ed29b28f101660018657261e4d6c340817925fa01640e3806d0429026e04d85d909e2196c0e5945f0251026e0e5809b04fe04c40d88123024e0474098809b05b21cc412e812c826313c495681ca823b0474097c6f1108a000a096cc030a762f7a091cb8d0a762e1a04dc09b039644f4278411d96de14ec5ba411b830e0bfc99e860080e701cc21e40379fca3fd47f38efb07e600da08bc1f306b61f3c3be83770e92069a089c6470339044636686cf0269042e76491e681fb13840a340018e42000426840ed8b421baca608f2701da0b3c1ea92f28197000c060c0ad01630ce400240ada80e000a052c005280d016619c85a90de646ac13780c1057601642fa40a388fe032a042c47324c102065d281f717fd01ce1e281f1082236a2034c0690935006600186e926ae0c6c18c86d10d9e0c0c18091fb01fa041c14580730bde091433d80d10d0e0214058810b1e8e172402f800509fe0fec1dc801903ae077a00cc12b0cf6011c06a805f0aaa1a1c00c8509014a226405680a3084e043c23d895b02f6015c0b282d901022f4460b80f717f50296465812b0396155433d8019022215cc23d80a50c06043c08991e71755044ea029524822304740988697216616e4841410ba6ae)))) (q (q (ReplayFast.packedGroup 6 0x3d2429880ad0672100ca2f929500a2080c37493570632146408e82b70cce0aa41698023025605ec02b8049006207dc01c8b9306962dea01cc64102960a5407e8b8a8063000c5ec8bf317fe03dc601402b800602b419c80050062000c056831300563f7c94a830d06721ba445684ff007200fc03e870f0cba06c428b818503ba49b4445808b028e19ec16286a8807f000c27f802b252a02b418984cb25a200fc387865d03f100fe01c80030dd202b4015830d28be018c3698061007e09fc0574063805602b4001945f115a0c4c7ef86e9005e100c01c85b30a2e09fc01f80618046132c00180ad062600ac7ef80890d4a0ca41b1833928be13fc9688407007242fc4569295045a14240bd8057010207dc1b5804917b210b4601403f8996000c056831300563f7c04486a506520d8c19c815d28be13fc9688407007242fc45683df00624a54346802302f6015c28480c1009200fc0a68b6f073e2dda01fcf09202e00fc15a4049970a2f241a58b6c8073000c0568339217e00c4189802b1fbe19642e2832d033e01f433f856d022100c60159295015a0c3400183390dd20e1c03088ad09fe100447794a70cb208f41df867d28be06c43c88448805702b40018339000a000c37480ad0062019494c8549089e115432d9129040a018c217802b00ba0c341c38395062608b419c868d07be22b483f80b907ee0dcca8f9211217e00bc8ff80490cf64b7c1208087011609fc172807909b603840778679038a0794048808500fe00e404c81491dda0b8425482b90fda425c84c901923d60e04435409987be1a34011807f0e7a02843a387f109520322048c8ad01360e1425c84330b3216ec41387fb09d62f6404e81f7016d01fe03f80ff01f23b9a03fcf2901e63eaa01cd22300fe3ca401c8faa810b021423890b6810b42e423c90ba80ff488c8838faa80cb0174186838700c213fc20088ef047a08e42e093ff0e1e1aac2a98c8b065d018602e83b6805700c400186e9015a0c341c3808f00c2514ca3a80d901ae3d2411e802b2925018622f9298806301840188065021a116c94c406580c200c48f8808f019641fc03e865d28e9018609682048063000c056833900c20244065803109960774272832906c20cb401d8151031500c603081dd00c20244065807d0cba19640a8818b00c20244065807d0cba18ec00186e900620f2c27f88ad07be02b419c81db06260cf41b091b703120044077819f01e2145c98b8427010a1024027916f08d609040d09003041a029c05a86fd118e026c07286d70232054c06880651c4602640e88c7100fe426c3ab909282330d7408b80ed23ce30e208bd1e71ad903b60cb8eb5050a425484c84f7203103965e5869301a2136404c813918ed03467d28fab08623ea205ac65d0c7612e450d80b501a23a2c64f8e3d0132065a068c6d701a205146c38c451aee0dfc6c940d197b23a1c64b837f1c6902d67658edb1da6175c29040a78cba18ec00184ff013622b455c86d7014e2c8c59d83e1162a2bc41d5839f1db2479a053c6fd0dae197431d800309fe026c46380a59556180c8f3408580061ba41b08061019622b4048807d0cba4c5c01880ad067200441e58189033e145c213863b0a1a13fc04d81db061a0c4c1e0808307fe50d433d826d0aaa0b4c05280a7010a27f44f8817713f5029ea1a85550cf613fc45680a714361b7450a86fd0bfe05142568a4f14a21b9c0ab40a7807a03040f781f11ae10296a1a855509fe026c05280a7007a0d7405a8bd9116e35aa05ac139016a07bc45b8efb1fea03947f940b5996a42d46b640a7a86a155427f88ad14361b7450a86fd092a293c52b839f1499029604d808513fe27ec1cf89f8810b00f45758b1106ba22da03ec003015a0c343748403016900c600184ff115a19e41b1818d006201f4388951f0426154a03ec6590cba01f2030c061015a0c341b1800306c20ce479f8351043a001400188ad09ca0afc0158f4880c302b4186800306721ba4065806101060fec33d84630239018600180ad0672032c0309193009e01b4967407f83da10ec2188fbb1f8e02147d8406180061ba40568339019642fc1868313081201fc00180cb015a0ce485f84ff07be0c4c34686f500c20e14011873d17fe029456b8b2b15de0d2c57140a58c2626ea030c003015a0c4c0658339217e12f4456849909fe026c0118061014a029c5c68ad516522cec58887010591029e053839f118e030680f8f2502c23fba053caeb07521ce2052c6d7000602b419c81390c7226ec7e685b7073e058c02d83a901aa479a030c6d7000613fc04d88ad17b2018405286390b6e04a2052cae10e722bb204ec123149d01fe32c8239047e1714088834680a31974171867f0d4900ee32e86e90e3603b47a483610dd21c6c0f2800500571c3c272951f0a49008e05280e30046285c504802b013a00ec32286d7079a44f4503815f01364d3a01dc0030076025c50a403b941a014450d86fd014a038c01d8023142e1b5c0ce87fb142201dc50740518006025c052807f02be283400186e901c628240118a170c8a027436b8a150a7a029c9a78a0701821bfc509805114de0c4c00340c18a7a008c50b86d7026101fe05280e30046285c02c807e814f000c37a8190814b000c37480a509fe05fc37d40a5942a029c04e9295141a14f405240a7813a) (ReplayFast.packedGroup 6 0x10e41cf8037093a180c39c8048807f008c056830d025e001446381f700362e9c02281b08053117489d4009815a032c204802d062604bc85f802900460004001850900420cfc0068008805308d405680cb081200b424c91d5062604bc85f809b000a000416980e30046008402985f9007e0134463914d091201442c0804908b64fc41b1881704b631bc01487bb221e05cc5c8405381362fa45bb8bdb010213740a6896f1e1240840519016809b001400080e3015a04ac01180cb081200b424c8313025e42fc04d803f118e16040608049102e1fd402640518006032c257848902160a02026c04d0b3e2f0c5588ecb022501361cf8bc5282e2aba024c05b155615745ce403f8002038c00180ad025e42fc18985f9004208ec186913d007e2e9c1668045084212140bd403fa27a000407180ad01961024016812f217e0c4c01185f9004208ec24c830d013600140fb932d01822064401803b073e2dbc5ee8bd506960b345c3807b084100ee0118bc516da0124a958a6f178d00b60eb87a8800b00145d1401b861a0c4c00183390dd2070c1de849d005a06ec2a58211003605f401c814f019e124c008403983a64542018c001003900ae00186e90d9a033408d835f01f64562002c0010006038c0028c0101362f6436c802b263a08645ad8c030dfa4e4a015cbd9013604bc5ba800518020004071802317fe19140158b8d05fe011460186fd006200e426e8be680630014600812f00060004071802316ea026c5ec8bff00562e3417f804511c21ba41ad8359156e2d6c1e680cd0062046c1128a6e8073031c3968ab7079a2f22015c6450db21c041a980391091001600180050dda2dd2002c0230002038c0028b8d00760f345e4803f14de2f9c09b809b17b200ac9b686bd074900fe5f986ff000a2e3401d83cd1c522f2400080e30057008c0158359009a2d6a015c31d02022f9c323803f0f662004015403f90721b645ec403b956e0d6c4638023063a0dc43e587b510062f9c080802b811a175c190400580460d4c0028bf30056231c01d837080570d4c00080e30a962f9c1e187b50f960dbc0159473007d0016011800506a60004071803b06de00ac026c5bd007f17e45ff403b8f9600e63da83c317cd00164638005156d00de5a982d9173500ce0eb9114805b070c0dd83bd0a9602fa015d52516b500a65538b6716de176c5b9401f8002000c374837b06820da2002c17101290006000867b000602b419c80290dd200ac01b8397270a00642f880cb22621aa4169860d27ca100ca1a849312561c3c0cd81e50aea17bc366852d02de04dc04d80230c06231c00281a30ef21dec3b387cd02ce0dd402d40058066000c056812b033600a44638001006e00ac19c801927ca100c31d809b115a029437e8abc800300040658003009600dc014800520fe0dcc33f920c800b1ba4a1080bb017a102400f809e8003000c0568339000a000c00092990e2200a401586e9072e00dc4568033005a0d8417f83631e7e4d5ca5684e50106084422b804d081100b631d803700ca000c4568037237e00a413280ad067242fc0cd809b006600ac01180d5021e231c0958193049500463748448800300a40158003015a0e5c01b819b115a0ce4387819501960044000855300c641fa000c70f006e000c4568029005602b43748397032a032c0088339033600cc2a481b300720c6417980010d561e440284001800602b419c90bf006e066c01591930802017c083802d0112008c000810e807300cc00188ad006e15240d980290dd21c3c0ca80cb002209940568339217e14c40cd8205005604dc18789b701ea18341c580830b6603ac36980890a36008c06a810f118e04ac0768199022e2fb45ea8be90b72103a008c0030dd200dc019802900560d8417f83631e7e4d5c0ba808309ca03d43068011096100de00188ad005200ac05683390cba3d2426a803b0cfa19fc01c81e906c600dc1cb83e2806f1974001802b09aa100c456803300521ba401b8053072e18342d984e8806f00a40018f49005622b4056865d09aa0ce4019803b0cfe00e41728691009619f40f490bf03ae02240ae827f004600fc06080371fca3c740b09014806f16e455c803702722f6a01fc097118d00e632e86ab055e0aa47e48324806700a40158659006607ac00180330056196426a832d0cfa3d2464985a70b9a409401482e503d21a441b183e28067000c056802b0cb2173419c8c930b4e1b3c0149025032a00cc3c8938d26ae182c1a84033800602b419c802b0cb217343558401000900a60158033004200a2019c0390066194409681b1025a01840158319026e4a5400186e904220414328863b025a00cc0568339016200fc2aa943528f2020c036869a807f026c011812b021e00fc5d2805b17362e7c5b48b9d073e24b2032c003015a0ce4031c7912719018600180ad067200ac187801905e61944387863b00664a5437494e703ba014693685550136008c09580d5021e00fc5d28ba917362e7c5d38b9d073e031201fc0d5007e2f9c5c68b7502ca300a01fc66b2a6900e6001945f115a00cc39181b1121e4a540d987110a62008c095817b0cd6097c018c031179100ce01580030cba3d2426a945f007206e438386e101120b94015865d09aa000c37488ad0d460ca41b18437044e00cc8ac4039800600ac32e84d50052)) (q (ReplayFast.packedGroup 6 0x1ba40d883cd027e001c01040139d963b5c16c806f169500461a78f170275003e36c86b51da90036001800100160ba400281f7025e1ba485f809b021e19ac32482d9116e155493681d7002e3b548f3400b801204bc000800b03ae03a41028209288203640848067001a006400f400d8012000400180ad01d2075c104810900ce081403585bd002a04ac0169115012600140fb809b025e1ba409b830f028204fc10880cf01061084015926d01aa15548f3857d06a6003c5c4400b800a07dc0048003025e1ba404d800b001a4d5c059813700222f545f686d90dfa18f48f3835b156616f489e811f00ae135c08d401183ee003c06e85812162004481387fd0f9e004a008cbc309122f5a007c81710321fd43b390270b3e059a006c1f7001a003c40b881f0fea1f3c0088370802f1c047658b67029a2e22008c6b106a616f489e8b89170e2e3c03b8b84801f1a5c2c0400d83ee3b5c76a83750f9a206c06e85810d2a479c14a86b1227a2e12005c00503ee002400180ad013604bc00086e905a60094006800b002249b42448555116e15f43588353102e16f45c78b8517122e1c3fa80768017000c000802505a607dc059800b02aa15541ba855b0af9002e9ab8137000600041b092f905fe002c16981f70dd24c741ba87c90f961f343fa87671036059c2be859f0aaa13cc1269479072a1b34007400b800200c41b088b48013000c09786e9015a42fc04d800506260c34004823d047208fc00592251fbe005c00d8023003a00860fb802101ba19b42be402183ee206440f88030f9e0bac03a401d800a04bc056800301360c34004800b244a1ba485f8313047208fc7ef80170036008c10b8ba117362e7c5b48557094625ba00bc4850081002e056800b0002002411e8313025e42fc01480048017002411f8239015a47541868313000604bc37480cb217e000494183ff22a211bca2a80d301b2035c06d836906f617f40204009815a0c4c001812f0dd2026c0008009232600cc8b7804f0016005c28b815124ee090444084e7024a006c463802102560072010cedd0d2e3b5a00ed0bf0046180c8f380488037000407140178016002494180cb07fe000c056804f23264b3c06b80d322de00cc025830d062604bc37490bf000208d400b848901ce0cac00e801b01c5007600186e90cea081c0c7851f24d9006e09790bf0036008c46380488037000477180050006032c96780db01ae0364069812f0dd242fc04d80230256231c287868b045e0de40c4926d0d6203542aa9534802f002494180cb07fe000c056804f23264b3c06d80d722de012c186812f0dd2004401c867528f2317406f801b000642fc0118057178e005c5b9401b8016000c004928301960ffc056804f23264b3c06b803928f2199c18686e918ba037c8ea80db01b200041bd85f30b2a3b8c002812f006645bc85f80d3059a1084189813502de006c36c801d000a04bc85f88c70006015ca7a86971d69007604d8005000201cc2bf806923ce05141c98b33165a03f45a2401b80360074541401b97ae006ca7a8bd48037128c5e1400b8012000c056804f0066012c189812f0dd206ec0e1870f0a9600bc120936f03990026056830d0626000c09786e900120e1c108805d001644f42a883cd02a249dca7384e70302148c936400b800602b4374830d0012084400280010016122400d80e302562f6c5ea8b9d15622f5c3228102803b397467189871ca1006e0048003015a1ba41868211001612241898023072a081409790bf0136001400080e3118e01c402484eb0ffa1fd43e78817265a004e34b83748017000c056800900ba1ba4186838701961004189800102a249dc120888109ce049401b40098012004c00d800b000602b4102823b046a032c1fd830d0dd2020c1e78313025e42fc0008021006a039c2fe85df003a038c463850e8017000c056801b040a004c097830d01961ba40048083008a0fec1e88313217e026c00280010076002c05591f103fe243c011850901c604ac02388c70d2e0124358875c8077000c056801b040a04bc18680cb0dd20024041804507f60c4c85f80050002154c38881150079006e009823b046a000c056812f061a032c3748009010601141fd83cf062642fc0028fdf227a00d4242803b00f6006c150803d8002000c071802302f614240fb8697019100ee056830d0626000c09786e9019642fc00982350012020c1e7823b1fbe00d42428045227a507c1fd83d1000a075c104917100220424a3c81830cce0d4412d802302f600f401d8bcb179e1cdc4004013800602b4097830d01961ba40048083008a0fec1e883130002004c01f81b10036075c008926d28be152c48b80c30ae100fe0048003015a04bc18680cb0dd2020c02280010f360fec1898037840a0004174812f217e026c01b4013800602b4097830d01961ba4041804500021e6c0a882e907f60f3c18990bf0136023c02a842109ce004c102803781c6008c0958603118e142402486971dba479a014c20505d2026c07180230c06231c28480490d2e1ce2009c05502a2000c05691d50dd2023c11b812f061a0114189800128be152c33294e70152060423d400981961024004803700aa004c014928c806f000407180ad01961024016812f217e0c4c011800523aa126400482e90a12014c2fc809b007e1604060881f0f9e) (q (ReplayFast.packedGroup 3 0xc00685bd227a0054003400d9556231c0d7400796d21b9c26e85bd227a2e945cd85f909460e7c03b8f4f174e1fe43f987fd0032016441287e50ffe1dac09b8ba91de6111427e8167008605a2001c00b001204bc0008011169e000c301835517020bfc0d88585008a2e942fc8ba68007000c5cf812f16d21b9c5ce84dd0db2016c00486e9217e026c002813d174200342a580071072009c400813722fa4d5ca7385550765001e38086fd17022ea49ab813f000d00361028aab118e3b2c246400b801204bc85f809b000a00040fb800b05d2004400682050c06003c00991e6801b002400693570016000c04d812f000a) (ReplayFast.packedGroup 0 0x25a000407180230016002404d812f000a00045ce805b173e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33825 : (runProg 6 (evenMask 217) (s33825,get4 s33825 0) p33825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h96 h106 h107 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33825 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7112,(R u1 Z4 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4747 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u108 Z1855 108),(R (R Z5173 u20 20) u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2672 52),Z5695,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3974 u76 76),Z7398,(R Z190 u84 84)⟩,⟨Z1077,(R (R Z4864 u76 76) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5277 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2862 127),(R Z5792 u107 107),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4206,Z7822,(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4996,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),Z5495,(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6740,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z629,Z4506,Z629,Z629⟩,⟨(R u65 Z1689 65),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5610 u96 96) u106 106),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3471,Z6902,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,Z7195,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z4769 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5215,Z1911,Z1911⟩,⟨Z2744,(R Z5717 u107 107),Z2744,Z2744⟩⟩,⟨⟨Z271,(R Z4036 u76 76),Z7441,Z271⟩,⟨Z1114,(R Z4899 u76 76),Z1114,Z1114⟩,⟨Z2042,Z5300,Z2042,Z2042⟩,⟨Z2920,Z5825,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z398 1),(R Z4318 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5016 u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2332,Z5524,Z2332,Z2332⟩,⟨Z3319,Z6782,Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4560 u106 106),Z663,Z663⟩,⟨Z1730,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1730,Z1730⟩,⟨(R u121 Z2535 121),(R Z5630 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6934,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7238 u28 28),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R (R Z4813 u76 76) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,(R Z5241 u96 96),Z1948,Z1948⟩,⟨(R u62 Z2780 62),Z5741,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4124 u20 20) u84 84),Z7482,(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z5441 u96 96),Z2070,Z2070⟩,⟨(R u57 Z2946 57),Z5869,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4392,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1464,Z5044,Z1464,Z1464⟩,⟨(R u62 Z2365 62),(R Z5556 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u94 94),(R Z4612 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z5136 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2596,Z5655,Z2596,Z2596⟩,⟨Z3595,Z7009,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7275,Z88⟩,⟨Z1041,(R (R Z4839 u76 76) u106 106),Z1041,Z1041⟩,⟨Z1969,(R Z5259 u107 107),Z1969,Z1969⟩,⟨(R u126 Z2816 126),(R Z5768 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4164 u20 20) u84 84),(R Z7692 u28 28),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R Z4969 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5469 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z6713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z4462 u96 96),Z548,Z548⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5069 u20 20) u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2425 u63 63),(R Z5592 u96 96),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3428,Z6868,Z3428,Z3428⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4686,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1819,(R (R (R Z5154 u20 20) u84 84) u106 106),Z1819,Z1819⟩,⟨Z2652,(R Z5674 u107 107),Z2652,Z2652⟩,⟨Z3663,Z7062,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7153,(R u1 Z12 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1867 u116 116),(R (R Z5178 u20 20) u84 84),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2680 52),Z5700,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u76 76),Z7416,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z4873 u76 76) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z5282 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2869 127),(R Z5802 u107 107),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4224,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5000,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5503,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨(R u62 Z3192 62),Z6749,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z644,Z4522,Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2487 108),(R (R Z5614 u96 96) u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3495,(R Z6907 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,Z7202,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z4775 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z5220,Z1921,Z1921⟩,⟨Z2757,Z5725,Z2757,Z2757⟩⟩,⟨⟨Z288,(R (R Z4052 u20 20) u84 84),(R Z7447 u28 28),Z288⟩,⟨(R Z1124 u94 94),(R (R Z4907 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z5307,Z2053,Z2053⟩,⟨(R (R Z2929 u116 116) u128 128),Z5833,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4338,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1373 95),(R Z5022 u107 107),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2344 u125 125),Z5528,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3328,Z6788,Z3328,Z3328⟩⟩,⟨⟨Z679,(R Z4570 u106 106),Z679,Z679⟩,⟨Z1741,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1741,Z1741⟩,⟨(R u121 Z2544 121),(R Z5635 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,Z6940,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,Z7243,(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R Z4822 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1952,(R Z5245 u96 96),Z1952,Z1952⟩,⟨(R u62 Z2787 62),Z5748,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7547,(R u7 Z312 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4926,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2074,Z5447,Z2074,Z2074⟩,⟨(R u121 Z2956 121),Z6173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,(R Z4421 u96 96),Z499,Z499⟩,⟨Z1472,Z5054,Z1472,Z1472⟩,⟨(R u126 Z2382 126),Z5573,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z6840 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R (R Z5141 u20 20) u84 84),Z1788,Z1788⟩,⟨(R (R Z2610 u116 116) u122 122),Z5660,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3615,Z7017,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z4846 u76 76),Z1051,Z1051⟩,⟨Z1974,Z5263,Z1974,Z1974⟩,⟨Z2826,(R Z5772 u106 106),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4171 u20 20) u84 84),(R Z7741 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z4979 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2145,(R Z5476 u107 107),Z2145,Z2145⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6717,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4476 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R u95 Z1600 95) u96 96),(R (R (R Z5089 u20 20) u84 84) u96 96),(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨(R u127 Z2430 127),(R Z5596 u96 96),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3437,Z6886,Z3437,Z3437⟩⟩,⟨⟨Z761,Z4714,Z761,Z761⟩,⟨Z1825,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1825,Z1825⟩,⟨Z2658,Z5681,Z2658,Z2658⟩,⟨Z3689,Z7070,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7182,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R Z5183 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u52 (R Z2691 u20 20) 52),(R (R Z5708 u106 106) u107 107),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4012 u76 76) u106 106),Z7422,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1098,(R Z4883 u76 76),Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z5288,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2885 52),(R Z5807 u107 107),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4238,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),Z5005,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2316,(R (R Z5511 u96 96) u106 106),Z2316,Z2316⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6756,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z650,Z4532,Z650,Z650⟩,⟨(R u65 Z1704 65),(R (R Z5110 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2498 108),(R (R Z5619 u96 96) u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3503,Z6912,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4780 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z5230,Z1925,Z1925⟩,⟨(R Z2766 u125 125),Z5730,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z292,(R Z4084 u106 106),Z7462,Z292⟩,⟨Z1129,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2058,Z5425,Z2058,Z2058⟩,⟨(R u57 Z2936 57),Z5853,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4359,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1384 95),Z5030,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2348,Z5537,Z2348,Z2348⟩,⟨Z3341,(R Z6808 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z685,(R Z4578 u106 106),Z685,Z685⟩,⟨Z1754,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1754,Z1754⟩,⟨(R u121 Z2551 121),(R Z5640 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6965,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R Z7252 u28 28),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4829 u76 76) u96 96) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z5250,Z1956,Z1956⟩,⟨(R u126 Z2800 126),(R (R Z5758 u106 106) u107 107),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4146 u20 20) u84 84),Z7615,(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4935,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2078,(R Z5454 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2963 121),Z6209,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,(R (R Z4432 u96 96) u106 106),Z515,Z515⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5061 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z5581,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4638,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,(R (R Z5145 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u52 Z2617 52),(R Z5665 u106 106),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3620,Z7040,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,Z7301,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R Z4853 u76 76),Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u63 63),(R Z5777 u106 106),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z334,(R (R Z4177 u20 20) u84 84),(R Z7753 u28 28),Z334⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z4987 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2161,Z5481,Z2161,Z2161⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6723,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z609,Z4489,Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2441 127),(R Z5601 u96 96),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3445,Z6890,Z3445,Z3445⟩⟩,⟨⟨Z771,(R Z4736 u76 76),Z771,Z771⟩,⟨(R u52 Z1834 52),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2662 u116 116),Z5685,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3696,Z7075,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7190,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R (R Z5188 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2735,(R Z5712 u106 106),Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4026 u76 76),Z7431,Z267⟩,⟨Z1103,(R Z4891 u76 76),Z1103,Z1103⟩,⟨Z2030,Z5295,Z2030,Z2030⟩,⟨(R Z2902 u64 64),(R Z5814 u107 107),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4243,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5010,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2321,(R Z5518 u96 96),Z2321,Z2321⟩,⟨(R u127 (R u95 Z3257 95) 127),Z6764,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z654,Z4546,Z654,Z654⟩,⟨Z1723,(R (R (R Z5115 u20 20) u84 84) u96 96),Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R Z5625 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,Z7224,(R u1 Z36 1)⟩,⟨(R u90 Z899 90),(R Z4801 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1936,(R Z5236 u96 96),Z1936,Z1936⟩,⟨(R Z2771 u125 125),Z5736,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z296,Z4102,Z7469,Z296⟩,⟨(R u7 Z1141 7),(R (R Z4915 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5436 u96 96),Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z5858,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,Z4380,Z453,Z453⟩,⟨(R u90 Z1424 90),Z5037,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),(R Z5546 u106 106),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3355,Z6813,Z3355,Z3355⟩⟩,⟨⟨Z696,(R Z4590 u107 107),Z696,Z696⟩,⟨Z1761,(R (R Z5132 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u52 Z2576 52),(R Z5648 u96 96),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3589,(R Z6982 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7266,(R u65 Z69 65)⟩,⟨Z969,(R (R Z4834 u76 76) u96 96),Z969,Z969⟩,⟨Z1963,Z5254,Z1963,Z1963⟩,⟨(R u126 Z2809 126),(R Z5763 u106 106),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7646 u28 28),(R u71 Z321 71)⟩,⟨Z1197,Z4963,Z1197,Z1197⟩,⟨Z2082,Z5459,Z2082,Z2082⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6319,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4442 u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 Z1515 62),(R (R Z5065 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2403,(R (R Z5588 u96 96) u106 106),Z2403,Z2403⟩,⟨Z3422,Z6862,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z4654,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1815 u107 107),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2629,(R Z5669 u106 106),Z2629,Z2629⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3903 u20 20) u84 84),Z7332,(R Z164 u20 20)⟩,⟨Z1073,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1073,Z1073⟩,⟨(R u7 Z1990 7),(R Z5272 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,(R Z5784 u106 106),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4184 u20 20) u84 84),Z7800,(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R Z4992 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2210 u44 44),Z5485,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3107 108),Z6732,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z621,Z4501,Z621,Z621⟩,⟨Z1659,(R (R Z5097 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2463,(R Z5605 u96 96),Z2463,Z2463⟩,⟨Z3454,Z6895,Z3454,Z3454⟩⟩,⟨⟨Z780,(R Z4740 u76 76),Z780,Z780⟩,⟨Z1848,(R (R Z5168 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u52 Z2667 52),Z5690,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3712,Z7084,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7145,(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R Z4748 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1857,(R (R Z5174 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u52 Z2674 52),Z5696,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3976 u76 76),Z7406,(R (R Z191 u76 76) u84 84)⟩,⟨Z1078,(R (R Z4865 u76 76) u106 106),Z1078,Z1078⟩,⟨(R u7 Z1997 7),(R Z5278 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2865 127),(R Z5793 u107 107),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4216 u106 106),Z7824,(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4997,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),Z5497,(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,⟨(R u62 Z3182 62),Z6741,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z631,(R Z4514 u106 106),Z631,Z631⟩,⟨(R u65 Z1692 65),(R (R Z5103 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),(R (R Z5611 u96 96) u106 106),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3472,Z6903,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7197,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4772 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5216,Z1914,Z1914⟩,⟨Z2748,(R Z5718 u107 107),Z2748,Z2748⟩⟩,⟨⟨Z284,(R Z4038 u76 76),Z7443,Z284⟩,⟨Z1115,(R Z4901 u76 76),Z1115,Z1115⟩,⟨Z2044,Z5303,Z2044,Z2044⟩,⟨(R (R Z2925 u116 116) u128 128),Z5826,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5017 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2334,Z5525,Z2334,Z2334⟩,⟨Z3321,(R Z6783 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z675,(R Z4562 u106 106),Z675,Z675⟩,⟨Z1732,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1732,Z1732⟩,⟨(R u121 Z2538 121),(R Z5632 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z6936 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7240,(R u1 Z41 1)⟩,⟨Z935,(R Z4814 u76 76),Z935,Z935⟩,⟨Z1949,(R Z5242 u96 96),Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z5743,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4130 u20 20) u84 84),Z7504,(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4923,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2071,Z5443,Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z6029,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4400,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1469 u31 31),Z5045,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u62 Z2367 62),Z5560,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩,⟨⟨(R Z704 u94 94),(R Z4614 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1773,Z1773⟩,⟨Z2605,Z5656,Z2605,Z2605⟩,⟨Z3596,Z7010,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7277,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z4840 u76 76) u107 107),Z1044,Z1044⟩,⟨Z1971,Z5260,Z1971,Z1971⟩,⟨(R u126 Z2818 126),(R Z5769 u106 106),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4166 u20 20) u84 84),(R Z7696 u28 28),(R u71 Z327 71)⟩,⟨Z1212,Z4973,Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z5470 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z6714,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z551,(R Z4464 u96 96),Z551,Z551⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5070 u20 20) u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2426 u63 63),(R Z5593 u96 96),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3430,Z6869,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4688,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 Z1821 52),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2655,(R Z5676 u107 107),Z2655,Z2655⟩,⟨Z3670,Z7063,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7155,(R u1 Z13 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,(R (R Z5179 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u52 Z2683 52),Z5702,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4006 u76 76),Z7417,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1084,(R Z4878 u76 76),Z1084,Z1084⟩,⟨(R u71 Z2013 71),(R Z5283 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2874,(R Z5803 u107 107),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z363 71),Z4230,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5002 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5506,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u62 Z3193 62),Z6751,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z646,Z4524,Z646,Z646⟩,⟨(R u65 Z1700 65),(R (R Z5107 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R (R Z5615 u96 96) u106 106),Z2489,Z2489⟩,⟨Z3498,Z6909,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7203,(R u65 Z29 65)⟩,⟨Z859,(R Z4776 u76 76),Z859,Z859⟩,⟨Z1922,(R Z5222 u96 96),Z1922,Z1922⟩,⟨Z2758,Z5726,Z2758,Z2758⟩⟩,⟨⟨Z289,Z4056,(R Z7448 u28 28),Z289⟩,⟨(R Z1126 u94 94),(R (R (R Z4908 u20 20) u84 84) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,Z5308,Z2054,Z2054⟩,⟨(R (R Z2930 u116 116) u128 128),Z5835,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5023 u107 107),Z1375,Z1375⟩,⟨(R Z2345 u125 125),Z5529,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,Z6790,Z3335,Z3335⟩⟩,⟨⟨Z680,(R Z4572 u106 106),Z680,Z680⟩,⟨Z1744,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z5636 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z6941,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,Z7247,(R u65 Z62 65)⟩,⟨Z943,(R (R Z4826 u76 76) u96 96),Z943,Z943⟩,⟨Z1953,Z5247,Z1953,Z1953⟩,⟨(R u62 Z2789 62),Z5750,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7549,(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z4931,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2075,Z5448,Z2075,Z2075⟩,⟨(R u121 Z2957 121),Z6175,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,(R Z4422 u96 96),Z500,Z500⟩,⟨(R u95 Z1484 95),(R (R Z5058 u20 20) u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2384 126),Z5574,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z6841 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4632,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R (R Z5142 u20 20) u84 84),Z1790,Z1790⟩,⟨(R Z2611 u122 122),Z5661,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3616,Z7022,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,Z7295,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R Z4847 u76 76),Z1053,Z1053⟩,⟨Z1975,Z5264,Z1975,Z1975⟩,⟨(R Z2847 u63 63),(R Z5774 u106 106),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4172 u20 20) u84 84),(R Z7743 u28 28),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R Z4980 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2157 u44 44),(R Z5477 u107 107),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3046 121),Z6718,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4478 u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1620,(R (R Z5090 u20 20) u84 84),Z1620,Z1620⟩,⟨Z2431,(R (R Z5598 u96 96) u106 106),Z2431,Z2431⟩,⟨Z3439,Z6887,Z3439,Z3439⟩⟩,⟨⟨Z764,Z4716,Z764,Z764⟩,⟨(R u52 Z1828 52),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2659,Z5682,Z2659,Z2659⟩,⟨Z3690,Z7071,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7183,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R (R Z5184 u20 20) u84 84),Z1895,Z1895⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z5709 u106 106),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4014 u76 76) u107 107),Z7426,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,(R Z4885 u76 76),Z1100,Z1100⟩,⟨(R u71 Z2021 71),Z5289,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,(R Z5808 u107 107),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),Z4240,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),Z5007,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2318,(R (R Z5512 u96 96) u107 107),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z6757,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z651,Z4534,Z651,Z651⟩,⟨Z1706,(R (R Z5111 u20 20) u84 84),Z1706,Z1706⟩,⟨(R Z2504 u128 128),(R (R Z5621 u96 96) u107 107),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z7219,(R u65 Z33 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4781 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1928,Z5232,Z1928,Z1928⟩,⟨(R Z2767 u125 125),Z5733,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z293,Z4092,Z7463,Z293⟩,⟨(R u7 Z1132 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,(R Z5431 u96 96),Z2059,Z2059⟩,⟨(R u57 Z2938 57),Z5854,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1385 95),Z5033,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u62 Z2351 62),Z5539,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨Z687,(R Z4580 u106 106),Z687,Z687⟩,⟨Z1757,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1757,Z1757⟩,⟨Z2556,(R Z5641 u96 96),Z2556,Z2556⟩,⟨Z3574,Z6968,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7254 u28 28),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z4830 u76 76) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1960,Z5251,Z1960,Z1960⟩,⟨(R u126 Z2803 126),(R (R Z5759 u106 106) u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4148 u20 20) u84 84),Z7620,(R u71 Z318 71)⟩,⟨Z1182,Z4954,Z1182,Z1182⟩,⟨Z2079,(R Z5455 u107 107),Z2079,Z2079⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6299,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z519,(R (R Z4434 u96 96) u107 107),Z519,Z519⟩,⟨(R u62 Z1504 62),(R (R Z5062 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2396 u106 106),Z5582,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),Z4640,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1803,(R (R Z5146 u20 20) u84 84),Z1803,Z1803⟩,⟨(R u52 Z2619 52),(R Z5666 u106 106),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3633,Z7042,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7302,Z141⟩,⟨Z1067,(R Z4855 u76 76),Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R Z5269 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),(R Z5779 u106 106),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4178 u20 20) u84 84),(R Z7754 u28 28),(R u7 Z335 7)⟩,⟨Z1235,(R Z4988 u96 96),Z1235,Z1235⟩,⟨(R Z2162 u44 44),Z5482,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3059 121),Z6724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4490,Z615,Z615⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z5094 u20 20) u84 84),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u127 Z2443 127),(R Z5602 u96 96),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3446,(R Z6891 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z774,(R Z4737 u76 76),Z774,Z774⟩,⟨(R u52 Z1837 52),(R (R Z5165 u20 20) u84 84),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2663 u116 116),Z5687,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3707,Z7076,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7191,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,(R (R Z5190 u20 20) u84 84),Z1900,Z1900⟩,⟨Z2740,(R Z5713 u106 106),Z2740,Z2740⟩⟩,⟨⟨Z268,(R Z4028 u76 76),Z7436,Z268⟩,⟨Z1105,(R Z4892 u76 76),Z1105,Z1105⟩,⟨Z2035,Z5296,Z2035,Z2035⟩,⟨Z2907,Z5819,Z2907,Z2907⟩⟩,⟨⟨Z386,Z4244,Z386,Z386⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5013 u106 106),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2322,(R Z5519 u96 96),Z2322,Z2322⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6772,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z655,Z4548,Z655,Z655⟩,⟨Z1724,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z5626 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z6926,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7227,(R u1 Z37 1)⟩,⟨(R u90 Z907 90),(R Z4802 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1937,(R (R Z5237 u96 96) u106 106),Z1937,Z1937⟩,⟨Z2772,Z5738,Z2772,Z2772⟩⟩,⟨⟨Z297,Z4108,Z7474,Z297⟩,⟨(R u7 Z1145 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,(R Z5437 u96 96),Z2067,Z2067⟩,⟨(R u57 Z2943 57),Z5860,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z455,(R Z4384 u106 106),Z455,Z455⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5038,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2360 62),(R Z5547 u106 106),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3357,Z6815,Z3357,Z3357⟩⟩,⟨⟨(R Z699 u94 94),(R Z4594 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1762 u106 106),(R (R Z5133 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,(R Z5650 u96 96),Z2585,Z2585⟩,⟨Z3591,Z6986,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7267,(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4835 u76 76) u96 96),Z1023,Z1023⟩,⟨Z1965,Z5255,Z1965,Z1965⟩,⟨(R u126 Z2812 126),(R Z5764 u106 106),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4158 u20 20) u84 84),Z7661,(R u71 Z322 71)⟩,⟨Z1198,(R Z4966 u96 96),Z1198,Z1198⟩,⟨Z2083,Z5461,Z2083,Z2083⟩,⟨Z3018,Z6323,Z3018,Z3018⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4446 u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1516 62),(R (R Z5066 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2406,(R (R Z5589 u96 96) u107 107),Z2406,Z2406⟩,⟨Z3424,Z6863,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4664,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u107 107),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2632,(R Z5670 u106 106),Z2632,Z2632⟩,⟨Z3647,Z7056,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3935 u106 106),(R Z7356 u28 28),(R Z166 u20 20)⟩,⟨Z1074,(R (R Z4860 u76 76) u106 106),Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R Z5273 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2856 127),(R Z5786 u106 106),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4194,Z7809,(R u7 Z339 7)⟩,⟨(R Z1256 u26 26),(R Z4993 u107 107),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2212 u44 44),Z5486,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6733,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z625,Z4502,Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5098 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5606 u96 96),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩,⟨⟨Z783,(R (R Z4741 u76 76) u106 106),Z783,Z783⟩,⟨(R u108 Z1849 108),(R (R Z5169 u20 20) u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2668 52),Z5691,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3713,Z7100,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7146,(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u108 Z1859 108),(R (R Z5175 u20 20) u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2677 52),Z5698,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7412,(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,(R (R Z4866 u76 76) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5279 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2866 127),(R Z5794 u107 107),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4218 u107 107),Z7834,(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z4998,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),Z5499,(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨(R u62 Z3183 62),Z6743,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z632,(R Z4516 u106 106),Z632,Z632⟩,⟨(R u65 Z1694 65),(R (R Z5104 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,(R (R Z5612 u96 96) u106 106),Z2482,Z2482⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7199,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4773 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5218,Z1919,Z1919⟩,⟨Z2749,(R Z5719 u107 107),Z2749,Z2749⟩⟩,⟨⟨Z285,(R Z4042 u76 76),(R Z7445 u28 28),Z285⟩,⟨Z1121,(R (R Z4904 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2047,Z5304,Z2047,Z2047⟩,⟨(R (R Z2926 u116 116) u128 128),Z5830,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4330 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5018 u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2336,Z5526,Z2336,Z2336⟩,⟨Z3322,Z6785,Z3322,Z3322⟩⟩,⟨⟨Z676,(R Z4564 u106 106),Z676,Z676⟩,⟨Z1735,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z5633 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6938,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7241,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4818 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1950,(R Z5243 u96 96),Z1950,Z1950⟩,⟨(R u62 Z2783 62),Z5744,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4134 u20 20) u84 84),Z7539,(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z4924 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,(R Z5444 u106 106),Z2072,Z2072⟩,⟨(R u57 Z2948 57),Z6031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4408,Z493,Z493⟩,⟨(R Z1470 u31 31),Z5051,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u62 Z2368 62),Z5562,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3376,Z6831,Z3376,Z3376⟩⟩,⟨⟨Z705,Z4622,Z705,Z705⟩,⟨Z1782,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1782,Z1782⟩,⟨(R (R Z2607 u116 116) u122 122),Z5657,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3613,Z7015,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,Z7278,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z4841 u76 76),Z1046,Z1046⟩,⟨Z1972,Z5261,Z1972,Z1972⟩,⟨Z2821,(R Z5770 u106 106),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4168 u20 20) u84 84),Z7713,(R u71 Z328 71)⟩,⟨Z1224,Z4976,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z5471 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z6715,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4470,Z557,Z557⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5071 u20 20) u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2427 u63 63),(R Z5594 u96 96),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3433,Z6884,Z3433,Z3433⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4702,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1822,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1822,Z1822⟩,⟨Z2656,(R Z5677 u107 107),Z2656,Z2656⟩,⟨Z3675,Z7068,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7158,(R u1 Z14 1)⟩,⟨Z811,(R (R (R Z4757 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1879,(R (R Z5180 u20 20) u84 84),Z1879,Z1879⟩,⟨(R u52 Z2687 52),Z5703,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4008 u76 76),Z7418,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4879 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5285,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,(R Z5804 u107 107),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),Z4232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),(R Z5003 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,(R Z5509 u96 96),Z2295,Z2295⟩,⟨(R (R u62 Z3194 62) u64 64),Z6753,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z647,Z4526,Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z5108 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2491 108),(R (R Z5617 u96 96) u107 107),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3500,Z6910,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,Z7204,(R u65 Z30 65)⟩,⟨Z864,(R Z4777 u76 76),Z864,Z864⟩,⟨Z1923,Z5223,Z1923,Z1923⟩,⟨Z2761,Z5728,Z2761,Z2761⟩⟩,⟨⟨Z290,Z4068,(R Z7450 u28 28),Z290⟩,⟨(R Z1127 u94 94),(R (R Z4909 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2055,Z5310,Z2055,Z2055⟩,⟨(R u57 Z2933 57),Z5847,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1378 95),(R Z5026 u107 107),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2346 u125 125),Z5530,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,Z6794,Z3337,Z3337⟩⟩,⟨⟨Z682,(R Z4574 u106 106),Z682,Z682⟩,⟨Z1750,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1750,Z1750⟩,⟨(R u121 Z2548 121),(R Z5638 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6943,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R Z7249 u28 28),(R u65 Z63 65)⟩,⟨Z958,(R (R Z4827 u76 76) u96 96),Z958,Z958⟩,⟨Z1954,(R Z5248 u106 106),Z1954,Z1954⟩,⟨(R u62 Z2790 62),(R (R Z5755 u106 106) u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4142 u20 20) u84 84),Z7612,(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4933,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2076,Z5449,Z2076,Z2076⟩,⟨(R u121 Z2961 121),(R Z6195 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R Z4424 u96 96),Z503,Z503⟩,⟨(R u95 Z1485 95),(R (R Z5059 u20 20) u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2388 126),Z5575,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R Z6843 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4634,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R (R Z5143 u20 20) u84 84),Z1791,Z1791⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5663 u106 106) u107 107),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3618,Z7037,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,Z7299,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z4849 u76 76) u106 106),Z1054,Z1054⟩,⟨Z1976,Z5265,Z1976,Z1976⟩,⟨Z2848,(R Z5775 u106 106),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4174 u20 20) u84 84),(R Z7747 u28 28),(R u71 Z332 71)⟩,⟨(R Z1232 u96 96),(R (R Z4981 u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2159 u44 44),(R Z5478 u107 107),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3048 121),Z6719,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4482,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1627 u28 28) u31 31),(R (R Z5091 u20 20) u84 84),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u127 Z2435 127),(R (R Z5599 u96 96) u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3441,Z6888,Z3441,Z3441⟩⟩,⟨⟨Z768,Z4722,Z768,Z768⟩,⟨(R u52 Z1830 52),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2660 u116 116),Z5683,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z7072 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7188,(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,(R (R Z5185 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2719,(R Z5710 u106 106),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4018 u76 76),Z7427,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,(R Z4886 u76 76),Z1101,Z1101⟩,⟨(R u71 Z2022 71),Z5290,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u52 Z2890 52),(R Z5809 u107 107),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4241,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5008,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2319,(R Z5515 u96 96),Z2319,Z2319⟩,⟨(R u127 (R u95 Z3255 95) 127),Z6759,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z652,Z4540,Z652,Z652⟩,⟨Z1712,(R (R Z5112 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2507,(R (R Z5622 u96 96) u107 107),Z2507,Z2507⟩,⟨Z3506,Z6920,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7220,(R u65 Z34 65)⟩,⟨(R u90 Z895 90),(R Z4782 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1930,Z5233,Z1930,Z1930⟩,⟨(R Z2769 u125 125),Z5734,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z294,Z4094,Z7465,Z294⟩,⟨(R u7 Z1135 7),(R (R Z4913 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R Z5432 u96 96),Z2061,Z2061⟩,⟨(R u57 Z2939 57),Z5855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4372 u96 96),Z436,Z436⟩,⟨(R u95 Z1386 95),Z5034,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u62 Z2354 62),Z5540,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4582 u106 106),Z689,Z689⟩,⟨(R Z1759 u106 106),(R (R Z5130 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2560,(R Z5645 u96 96),Z2560,Z2560⟩,⟨Z3575,Z6974,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7256 u28 28),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z4831 u76 76) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z5252,Z1961,Z1961⟩,⟨(R u126 Z2806 126),(R Z5761 u106 106),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7624,(R u71 Z319 71)⟩,⟨Z1184,Z4959,Z1184,Z1184⟩,⟨Z2080,Z5456,Z2080,Z2080⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6305,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4438 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1509 62),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z5584,Z2401,Z2401⟩,⟨Z3412,Z6858,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),Z4642,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1813 u107 107),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2620 52),(R Z5667 u106 106),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3642,(R Z7043 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,Z7325,(R Z162 u20 20)⟩,⟨Z1070,(R Z4856 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z5270 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,(R Z5781 u106 106),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4180 u20 20) u84 84),(R Z7758 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z4989 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5483,Z2200,Z2200⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4491,Z618,Z618⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5095 u20 20) u84 84),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2449 u107 107),(R Z5603 u96 96),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3449,Z6893,Z3449,Z3449⟩⟩,⟨⟨Z775,(R (R Z4738 u76 76) u96 96),Z775,Z775⟩,⟨Z1845,(R (R Z5166 u20 20) u84 84),Z1845,Z1845⟩,⟨(R Z2664 u116 116),Z5688,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3708,Z7077,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7192 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z5210,Z1903,Z1903⟩,⟨Z2741,(R Z5714 u106 106),Z2741,Z2741⟩⟩,⟨⟨Z269,(R Z4030 u76 76),Z7437,Z269⟩,⟨Z1108,(R Z4894 u76 76),Z1108,Z1108⟩,⟨Z2036,Z5298,Z2036,Z2036⟩,⟨Z2908,Z5821,Z2908,Z2908⟩⟩,⟨⟨Z387,Z4246,Z387,Z387⟩,⟨Z1341,(R Z5014 u106 106),Z1341,Z1341⟩,⟨Z2323,Z5521,Z2323,Z2323⟩,⟨Z3317,Z6779,Z3317,Z3317⟩⟩,⟨⟨Z656,(R (R Z4554 u106 106) u107 107),Z656,Z656⟩,⟨Z1726,(R (R (R (R Z5117 u20 20) u84 84) u96 96) u106 106),Z1726,Z1726⟩,⟨(R u57 Z2521 57),(R Z5628 u96 96),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z6927,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7228 u28 28),(R u1 Z38 1)⟩,⟨(R u90 Z908 90),(R Z4807 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1943,(R (R Z5238 u96 96) u107 107),Z1943,Z1943⟩,⟨(R u62 Z2774 62),Z5739,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z298,Z4112,Z7476,Z298⟩,⟨(R u7 Z1148 7),(R (R Z4917 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2068,(R Z5439 u96 96),Z2068,Z2068⟩,⟨(R u57 Z2944 57),Z5863,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4386 u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1447,Z5039,Z1447,Z1447⟩,⟨(R u62 Z2362 62),(R Z5548 u106 106),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩,⟨⟨(R Z701 u94 94),(R Z4602 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1763 u106 106),(R (R Z5134 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2592,(R Z5653 u106 106),Z2592,Z2592⟩,⟨Z3593,(R Z6996 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,Z7269,(R u65 Z71 65)⟩,⟨Z1032,(R (R Z4836 u76 76) u96 96),Z1032,Z1032⟩,⟨Z1966,Z5256,Z1966,Z1966⟩,⟨(R u126 Z2813 126),(R Z5765 u106 106),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4160 u20 20) u84 84),Z7668,(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),Z4967,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),(R Z5467 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6331,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4448 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1520 62),(R (R Z5067 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2408,(R Z5590 u96 96),Z2408,Z2408⟩,⟨Z3425,Z6864,Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4666,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1817 u107 107),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2633,(R Z5672 u107 107),Z2633,Z2633⟩,⟨Z3649,Z7060,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3947,Z7370,(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R (R Z4861 u76 76) u106 106),Z1075,Z1075⟩,⟨(R u7 Z1993 7),(R Z5274 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2859 127),(R Z5789 u107 107),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4200,Z7818,(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4994,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2213 u44 44),Z5491,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6737,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z626,Z4503,Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R Z5099 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R (R Z5608 u96 96) u106 106) u107 107),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3458,Z6898,Z3458,Z3458⟩⟩,⟨⟨Z788,(R (R Z4742 u76 76) u107 107),Z788,Z788⟩,⟨Z1851,(R (R Z5170 u20 20) u84 84),Z1851,Z1851⟩,⟨(R u52 Z2669 52),Z5693,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3715,Z7104,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7147,(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u108 Z1862 108),(R (R Z5176 u20 20) u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2678 52),Z5699,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1081,(R (R Z4872 u76 76) u107 107),Z1081,Z1081⟩,⟨(R u71 Z2010 71),(R Z5281 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2868 127),(R Z5798 u107 107),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4222,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z4999,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),Z5501,(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,⟨(R u62 Z3191 62),Z6745,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z635,(R Z4518 u107 107),Z635,Z635⟩,⟨(R u65 Z1695 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2485 108),(R (R Z5613 u96 96) u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7201,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z4774 u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z5219,Z1920,Z1920⟩,⟨Z2755,(R Z5722 u107 107),Z2755,Z2755⟩⟩,⟨⟨Z287,(R (R Z4050 u20 20) u84 84),(R Z7446 u28 28),Z287⟩,⟨(R Z1123 u94 94),(R (R Z4906 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,Z5305,Z2052,Z2052⟩,⟨(R Z2928 u128 128),Z5832,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4334 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1372 95),(R Z5019 u106 106),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2342 u125 125),Z5527,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z6786,Z3326,Z3326⟩⟩,⟨⟨Z678,(R Z4568 u106 106),Z678,Z678⟩,⟨Z1739,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z5634 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z6939,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7242,(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4820 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z5244 u96 96),Z1951,Z1951⟩,⟨(R u62 Z2786 62),Z5747,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4136 u20 20) u84 84),Z7541,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z4925,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2073,(R Z5445 u107 107),Z2073,Z2073⟩,⟨(R u121 Z2955 121),Z6111,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4416,Z497,Z497⟩,⟨(R Z1471 u31 31),Z5052,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u126 Z2377 126),Z5564,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z6832,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z5140 u20 20) u84 84),Z1787,Z1787⟩,⟨(R (R Z2608 u116 116) u122 122),Z5659,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3614,Z7016,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,Z7286,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4843 u76 76),Z1049,Z1049⟩,⟨Z1973,Z5262,Z1973,Z1973⟩,⟨Z2825,(R Z5771 u106 106),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4170 u20 20) u84 84),Z7718,(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z4977,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5475 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z3034 57),Z6716,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4474 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5088 u20 20) u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2429,(R Z5595 u96 96),Z2429,Z2429⟩,⟨Z3434,Z6885,Z3434,Z3434⟩⟩,⟨⟨Z758,Z4712,Z758,Z758⟩,⟨(R u52 Z1824 52),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2657,Z5680,Z2657,Z2657⟩,⟨Z3677,Z7069,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7181,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R Z5181 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5705,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4010 u76 76) u106 106),Z7420,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1090,(R Z4881 u76 76),Z1090,Z1090⟩,⟨(R u71 Z2018 71),Z5286,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2884 52),(R Z5805 u107 107),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4236,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1317 90),Z5004,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2310,(R Z5510 u96 96),Z2310,Z2310⟩,⟨(R u126 Z3207 126),(R Z6754 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z649,Z4530,Z649,Z649⟩,⟨(R u65 Z1703 65),(R (R Z5109 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2493 108),(R (R Z5618 u96 96) u107 107),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z7208,(R u65 Z31 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4778 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1924,Z5229,Z1924,Z1924⟩,⟨Z2764,Z5729,Z2764,Z2764⟩⟩,⟨⟨Z291,Z4080,Z7461,Z291⟩,⟨(R Z1128 u94 94),(R (R Z4910 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2057,Z5419,Z2057,Z2057⟩,⟨(R u57 Z2935 57),Z5850,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5029,Z1381,Z1381⟩,⟨(R Z2347 u125 125),Z5536,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩,⟨⟨Z683,(R Z4576 u106 106),Z683,Z683⟩,⟨Z1751,(R (R Z5127 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u121 Z2550 121),(R Z5639 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3555,Z6964,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R Z7250 u28 28),(R u65 Z64 65)⟩,⟨Z961,(R (R (R Z4828 u76 76) u96 96) u106 106),Z961,Z961⟩,⟨Z1955,(R Z5249 u107 107),Z1955,Z1955⟩,⟨(R u62 Z2792 62),(R (R Z5757 u106 106) u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4144 u20 20) u84 84),Z7613,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z4934,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2077,Z5451,Z2077,Z2077⟩,⟨(R u121 Z2962 121),Z6203,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R (R Z4430 u96 96) u106 106),Z514,Z514⟩,⟨(R u95 Z1487 95),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2390 126),Z5577,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z6845 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R (R Z5144 u20 20) u84 84),Z1794,Z1794⟩,⟨Z2613,(R Z5664 u106 106),Z2613,Z2613⟩,⟨Z3619,Z7038,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,Z7300,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z4850 u76 76) u107 107),Z1056,Z1056⟩,⟨Z1977,Z5266,Z1977,Z1977⟩,⟨(R Z2849 u63 63),(R Z5776 u106 106),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4176 u20 20) u84 84),(R Z7751 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z4985 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2160 u44 44),(R Z5479 u107 107),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6720,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z5092 u20 20) u84 84) u106 106),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2437 127),(R Z5600 u96 96),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3443,Z6889,Z3443,Z3443⟩⟩,⟨⟨Z770,(R (R (R Z4733 u20 20) u76 76) u84 84),Z770,Z770⟩,⟨Z1831,(R (R (R Z5162 u20 20) u84 84) u107 107),Z1831,Z1831⟩,⟨(R Z2661 u116 116),Z5684,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3694,Z7074,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7189,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1898,(R (R Z5187 u20 20) u84 84),Z1898,Z1898⟩,⟨Z2729,(R Z5711 u106 106),Z2729,Z2729⟩⟩,⟨⟨Z247,(R Z4020 u76 76),Z7428,Z247⟩,⟨Z1102,(R Z4890 u76 76),Z1102,Z1102⟩,⟨(R u71 Z2023 71),Z5294,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2897 52),(R Z5811 u107 107),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4242,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5009,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2320,(R Z5516 u96 96),Z2320,Z2320⟩,⟨(R u127 (R u95 Z3256 95) 127),Z6761,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z653,Z4542,Z653,Z653⟩,⟨Z1720,(R (R Z5113 u20 20) u84 84),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R (R Z5623 u96 96) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6924,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z7222,Z35⟩,⟨Z897,(R (R Z4800 u76 76) u96 96),Z897,Z897⟩,⟨Z1931,(R Z5235 u96 96),Z1931,Z1931⟩,⟨(R Z2770 u125 125),Z5735,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z295,Z4096,Z7468,Z295⟩,⟨(R u7 Z1139 7),(R (R Z4914 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,(R (R Z5433 u96 96) u106 106),Z2062,Z2062⟩,⟨(R u57 Z2940 57),Z5857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4376,Z440,Z440⟩,⟨Z1391,Z5036,Z1391,Z1391⟩,⟨(R u62 Z2356 62),(R Z5545 u106 106),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨Z691,(R Z4584 u106 106),Z691,Z691⟩,⟨(R Z1760 u106 106),(R (R Z5131 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2572 52),(R Z5647 u96 96),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3579,Z6976,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,Z7265,(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R Z4832 u76 76) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,Z5253,Z1962,Z1962⟩,⟨(R u126 Z2807 126),(R Z5762 u106 106),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7636,(R u71 Z320 71)⟩,⟨Z1196,Z4960,Z1196,Z1196⟩,⟨Z2081,Z5458,Z2081,Z2081⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6307,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4440 u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 Z1510 62),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,(R Z5587 u96 96),Z2402,Z2402⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4644,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1814,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1814,Z1814⟩,⟨(R u52 Z2623 52),(R Z5668 u106 106),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3644,Z7046,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,(R Z3895 u76 76),Z7329,Z163⟩,⟨Z1072,(R Z4857 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R Z5271 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2853 127),(R Z5783 u106 106),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4182 u20 20) u84 84),Z7798,(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),Z4991,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z5484,Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6726,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z620,Z4492,Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5096 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2454,(R Z5604 u96 96),Z2454,Z2454⟩,⟨Z3451,Z6894,Z3451,Z3451⟩⟩,⟨⟨Z777,(R Z4739 u76 76),Z777,Z777⟩,⟨(R u108 Z1846 108),(R (R Z5167 u20 20) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2665,Z5689,Z2665,Z2665⟩,⟨Z3710,Z7083,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7194,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z5212 u106 106),Z1905,Z1905⟩,⟨Z2743,(R Z5715 u106 106),Z2743,Z2743⟩⟩,⟨⟨Z270,(R Z4032 u76 76),Z7439,Z270⟩,⟨Z1109,(R Z4898 u76 76),Z1109,Z1109⟩,⟨Z2041,Z5299,Z2041,Z2041⟩,⟨Z2914,Z5824,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R Z5015 u106 106),Z1361,Z1361⟩,⟨Z2325,(R Z5522 u106 106),Z2325,Z2325⟩,⟨Z3318,Z6780,Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4558 u106 106),Z657,Z657⟩,⟨Z1729,(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),Z1729,Z1729⟩,⟨(R u57 Z2524 57),(R Z5629 u96 96),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,Z6933,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7231,(R u1 Z39 1)⟩,⟨(R u90 Z910 90),(R Z4810 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1945,(R Z5240 u96 96),Z1945,Z1945⟩,⟨(R u62 Z2777 62),Z5740,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4116,Z7480,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z4918 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R Z5440 u96 96),Z2069,Z2069⟩,⟨(R u57 Z2945 57),Z5866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4388 u107 107),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1455,Z5040,Z1455,Z1455⟩,⟨(R u62 Z2364 62),(R Z5549 u106 106),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩,⟨⟨(R Z702 u94 94),(R Z4610 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1764 u106 106),(R (R Z5135 u20 20) u84 84),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2593,(R Z5654 u107 107),Z2593,Z2593⟩,⟨Z3594,(R Z7000 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z87,Z3863,Z7273,Z87⟩,⟨Z1038,(R Z4838 u76 76),Z1038,Z1038⟩,⟨Z1968,(R Z5258 u106 106),Z1968,Z1968⟩,⟨(R u126 Z2815 126),(R Z5766 u106 106),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4162 u20 20) u84 84),(R Z7689 u28 28),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),Z4968,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2089 57),(R Z5468 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6509,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,(R Z4460 u96 96),Z547,Z547⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5068 u20 20) u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2412,(R Z5591 u96 96),Z2412,Z2412⟩,⟨Z3427,Z6866,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4668,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1818,Z1818⟩,⟨Z2651,(R Z5673 u107 107),Z2651,Z2651⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3967,Z7378,(R Z189 u76 76)⟩,⟨Z1076,(R (R Z4862 u76 76) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5275 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2860 127),(R Z5791 u107 107),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4204 u96 96),Z7820,(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4995,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2285 108),Z5494,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z628,Z4504,Z628,Z628⟩,⟨(R u1 Z1672 1),(R (R Z5100 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5609 u96 96) u106 106),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3470,Z6900,Z3470,Z3470⟩⟩,⟨⟨Z799,(R Z4745 u76 76),Z799,Z799⟩,⟨(R u108 Z1853 108),(R (R Z5172 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2671 52),Z5694,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3716,Z7107,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33825 ok33825)
