import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 53328528793625) (lf 1026906483659112476) (lf 53328528793625) (lf 53328528793625)) (node (lf 6778691653) (lf 1053958868151566420) (lf 6778691653) (lf 6778691653)) (node (lf 9076843046387410583718) (lf 1071984264596013076) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 963869285632622644) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 116559775957036) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124496039062568972) (lf 666607513118081032) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811091) (lf 8191291202118238208026) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 981901276059746388) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8634031088580233429044) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 666609712141336588) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 118761215098916) (lf 3326231) (lf 3326231))) (node (node (lf 118757994471572) (lf 116558433779736) (lf 118757994471572) (lf 118757994471572)) (node (lf 1107989974220161190) (lf 117661435084876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1004422578034032798) (lf 1044931879968833548) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375437) (lf 1071975471321563198) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138823) (lf 819738704393715736) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 7527082322370501181480) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 1026938370301657174) (lf 6912860231) (lf 6912860231)) (node (lf 131407411962027) (lf 127554489204758) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7526974222789667537028) (lf 12483354682) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 954857685445673004) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 7010483398720960593928) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 8781442900588476366880) (lf 974903) (lf 974903))) (node (node (lf 46732801155093) (lf 1053962168901124186) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 1035926877858742324) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 47834326425623) (lf 76968230043660) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227941) (lf 8191246172719034187814) (lf 3227941) (lf 3227941))) (node (node (lf 120409073885339) (lf 8486457120597125791768) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024035) (lf 972888579582279692) (lf 6913024035) (lf 6913024035)) (node (lf 3359067) (lf 1044949476047454278) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 85771236016156) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 126455112319016) (lf 55528894275589) (lf 55528894275589)) (node (lf 180325276237892) (lf 126451354222688) (lf 180325276237892) (lf 180325276237892)) (node (lf 7315693613) (lf 127556502716438) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 14630469643) (lf 1187975) (lf 1187975)) (node (lf 8633913991695749628042) (lf 1053936877919010860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 972868788104249352) (lf 1712209) (lf 1712209)) (node (lf 208914994790460) (lf 8781650066171335786528) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117110136348821) (lf 128650377510923) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 7305604284502109274124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522861) (lf 8191210146121038413866) (lf 3522861) (lf 3522861))) (node (node (lf 10478020867438799962132) (lf 7822176177757792567324) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228341815) (lf 128658296356966) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 7010456383720266088468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375461) (lf 1071984268622544976) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79790579942186610048679940) (lf 11543830572) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 92366493712424) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410416439491) (lf 999903578733396030) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407344877742) (lf 972865490777276442) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2214731789) (lf 1138800) (lf 2214731789) (lf 2214731789)) (node (lf 11611226252) (lf 117659824472116) (lf 11611226252) (lf 11611226252)) (node (lf 1728595) (lf 8191237149027105013768) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 891809487940616228) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 774702705234247704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482900) (lf 116560715481146) (lf 1482900) (lf 1482900)) (node (lf 122060489244874) (lf 118756651335692) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162431) (lf 7674728344649111994430) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1053954470105055308) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 127553281228820) (lf 128108608643271) (lf 128108608643271)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 10625473221738958618640) (lf 1026906484464451612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311491) (lf 1026937270790029396) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659625) (lf 936836688792256534) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 42334217805837) (lf 1026919680415924276) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824393) (lf 125355869110316) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 972858892499451912) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 8781650062872800903194) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 117656804655190) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8634040095779488186420) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 6124985642184786214924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293467) (lf 15571025956) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (node (lf 3557105689) (lf 126457528238156) (lf 3557105689) (lf 3557105689)) (node (lf 1004422578034032798) (lf 7674701295563557027852) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490125) (lf 8191246189211708604484) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 954846693215076376) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 810740298346299432) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1026940568519573594) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857656139946) (lf 882809985133166614) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 253969) (lf 1053944574500093963) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 954857686519414828) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 972865489569316872) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 1044939577892519968) (lf 2023655) (lf 2023655))) (node (node (lf 117108257235091) (lf 128649974775819) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457376912) (lf 116560447045686) (lf 97318457376912) (lf 97318457376912)) (node (lf 12618104422856248573974) (lf 882782497342144524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227943) (lf 8781587019075087368230) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 981868288093667352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 14630518874) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789635) (lf 972891878117212172) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 1071975471858434118) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 11275395112) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 918826689403387944) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1053967664647323748) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 127556636950550) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302667) (lf 1138784) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1026915280557473836) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 8191147077034557440008) (lf 6510223437) (lf 6510223437)) (node (lf 210014640521278) (lf 855775192826560548) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7822230220957885309074) (lf 85772107743256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 963870383332311094) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 8781343810401557757964) (lf 14564368537) (lf 14564368537)) (node (lf 3309873) (lf 8781587021274110623786) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397517) (lf 94568469331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228309023) (lf 954875277631717452) (lf 4228309023) (lf 4228309023)) (node (lf 15571132642) (lf 1044919785877618708) (lf 15571132642) (lf 15571132642)) (lf 3506533))) (node (node (node (lf 6198790635083801870468) (lf 918828891312324652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 1053934679298490408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634004080183119200394) (lf 999913474338046032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 972870988335497242) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957257) (lf 112159246516300) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1044943974328483848) (lf 5704933395) (lf 5704933395)) (node (lf 3260685) (lf 999895880608120868) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 7822230218754297856024) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309015) (lf 125356808634426) (lf 4228309015) (lf 4228309015)) (node (lf 999919527894007962) (lf 972868788372684812) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 8781532989073698357310) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 125354795368476) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1026932872743518284) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 972874286467776532) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 6715389554328785485864) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 8412697199984778100822) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 91262015537174) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768366002312) (lf 7822338316140471222316) (lf 96768366002312) (lf 96768366002312)) (node (lf 112713499443340) (lf 882780298318888968) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 1071944679626670112) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 117656804786262) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688749) (lf 8634058110177997701172) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 7231790286609372577804) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 1044931881713664038) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 7822338305145354944536) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 8781505939988143390732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473749) (lf 8191291225207982391364) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 1053925885017407512) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8412535045109425029160) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8634103167064992415834) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194667) (lf 118760006991894) (lf 7584194667) (lf 7584194667))) (node (node (lf 385035) (lf 14228185172) (lf 385035) (lf 385035)) (node (lf 129205167038635) (lf 8634040091381441675308) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 792708304429416456) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 972886381901168672) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 1053967664244621323) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959857203) (lf 125356540198966) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1071933684510277644) (lf 135804250415303) (lf 135804250415303)) (node (lf 3506473) (lf 1044957170481479718) (lf 3506473) (lf 3506473))) (node (node (lf 1286173) (lf 83570400690200) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 14630649946) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007331) (lf 1071975467966119948) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 972891882277961802) (lf 3375457) (lf 3375457)))) (node (node (node (lf 188423) (lf 92368305651752) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 8412670153098246389800) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 936833392740794394) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 122060286967830) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433735) (lf 15301959780) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 7674701293364533772296) (lf 6510223377) (lf 6510223377)) (node (lf 3252619) (lf 855777391849848868) (lf 3252619) (lf 3252619))) (node (node (lf 47830433718291) (lf 702645112269930520) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094074917) (lf 1035927976699232310) (lf 4094074917) (lf 4094074917)) (node (lf 1558297154224275530) (lf 7231844329804901122060) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178809) (lf 972886382974910512) (lf 3178809) (lf 3178809))) (node (node (lf 87971467575444) (lf 98966515908636) (lf 87971467575444) (lf 87971467575444)) (node (lf 860289795624386718) (lf 8043744298613848326220) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (lf 3424615))) (node (node (node (lf 756688309946753158) (lf 1053936879865249836) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1384489) (lf 7822230229749414133804) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1071978764957499486) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171728) (lf 8781442897289941483546) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731940489) (lf 1035940073810214988) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 918833286473154612) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8191291192222633558024) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 999903577189629988) (lf 3260687) (lf 3260687))) (node (node (lf 2214797333) (lf 810731503327019032) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 7822338323837052616762) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338135) (lf 7453250294686092181516) (lf 6510338135) (lf 6510338135)) (node (lf 3293511) (lf 1044943977952362558) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 918820092333621276) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8043744303011894837332) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 1044942875622146068) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 88521290514576) (lf 8633850937998068514856) (lf 88521290514576) (lf 88521290514576)) (node (lf 1026932878448541828) (lf 1026938369496318038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13355938164705535279146) (lf 122052099211286) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112710479093893) (lf 963870384875814966) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044931881915957384) (lf 8486421102795223040044) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 999873890375352328) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 8781415878990712094752) (lf 958549) (lf 958549))) (node (node (lf 945853788618653843) (lf 119856096346202) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 91882494582086001678942224) (lf 1053941275965521972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972894631594852500) (lf 972858892767887372) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785))) (node (node (lf 102815008792731) (lf 918817894384107544) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051498) (lf 128657088397396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7181475939) (lf 972886380558991372) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 1071975471724216388) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 10469212171) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 117659019165736) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436399685) (lf 1035953265466703968) (lf 5436399685) (lf 5436399685)) (node (lf 7584194661) (lf 891820483057057814) (lf 7584194661) (lf 7584194661))) (node (node (lf 647199) (lf 14362402902) (lf 647199) (lf 647199)) (node (lf 6862972516324592599178) (lf 8486484153190006341676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 999873890375467016) (lf 14966972615) (lf 14966972615)) (node (lf 16577798361) (lf 8781587015776552484896) (lf 16577798361) (lf 16577798361))) (node (node (lf 117108257235077) (lf 125353654616164) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 7822338321638029361206) (lf 12148170915) (lf 12148170915)) (node (lf 999917878962176198) (lf 6272586616372495335436) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3309867) (lf 972874287944171562) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 1035911484695953432) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 917600) (lf 4094074925) (lf 4094074925)) (node (lf 55531981545509) (lf 720657306387398676) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490145) (lf 127557846040656) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 92368305782824) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 963862686750916648) (lf 127004935774371) (lf 127004935774371)) (node (lf 129206509478091) (lf 127554087198752) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 720660605190799386) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 15704612970) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 819754095744565300) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791199888) (lf 8781505937789120135176) (lf 114912791199888) (lf 114912791199888)) (node (lf 3482023) (lf 118758664650788) (lf 3482023) (lf 3482023))) (node (node (lf 84022336846697872777953286) (lf 6862963498122637312024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 8634112154473037873206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245066955) (lf 8781370831999322030092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391803) (lf 127557845778480) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 810733702350274588) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 981896875395989580) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400238163494748198) (lf 1044923084412551188) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441003))) (node (node (node (lf 352267) (lf 12080701492) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 100067101294636) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7231754255613330292744) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 8191210137324945391642) (lf 958547) (lf 958547))) (node (node (lf 10805715081) (lf 112159246647372) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 8043735278220454035508) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 127557845450760) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 118760543928356) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394325) (lf 8486322012608304431128) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161190) (lf 1026922976333529146) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105784551419033653416149022) (lf 8781415867995595816972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457353) (lf 1044949475510583358) (lf 3457353) (lf 3457353))) (node (node (lf 14966841503) (lf 8412670146501176623132) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 963886876006727764) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 8191291198819703324692) (lf 135805189808295) (lf 135805189808295)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 1053928081825988636) (lf 53328528777241) (lf 53328528777241)) (node (lf 6778560517) (lf 116555749523540) (lf 6778560517) (lf 6778560517)) (node (lf 9076870068535266164902) (lf 720660604922314774) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 981883684142137396) (lf 1663115) (lf 1663115)) (node (lf 2751766537) (lf 117659287601196) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531337228) (lf 5682263782215928414216) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811059) (lf 1044949473094664218) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 116557561593940) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 954862084565925940) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 5682263784414951669772) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195163) (lf 999913472794427428) (lf 3195163) (lf 3195163))) (node (node (lf 118757524668552) (lf 117657945423896) (lf 118757524668552) (lf 118757524668552)) (node (lf 3691421737) (lf 119860458373196) (lf 3691421737) (lf 3691421737)) (node (lf 122610177982622) (lf 8781442889593360089100) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391821) (lf 1044957172092092478) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 837753102903230488) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 7822230227550390878248) (lf 2885984291) (lf 2885984291)) (node (lf 6912925767) (lf 8634112172065223917654) (lf 6912925767) (lf 6912925767)) (node (lf 131407411765419) (lf 792726996127137814) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046280383705464964) (lf 12482723851) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7674701306558673305632) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 119855828041818) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409704) (lf 1053941276368257076) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232641372183) (lf 765688905285681164) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309861) (lf 972888581327110182) (lf 3309861) (lf 3309861))) (node (node (lf 120409073901723) (lf 954846691403137048) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 126458199326806) (lf 105015911276699) (lf 105015911276699)) (node (lf 106993846205060452603936802) (lf 8191264172823892541452) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391835) (lf 8781587036667273412678) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 774711504212951080) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 180324605132808) (lf 128650377511008) (lf 180324605132808) (lf 180324605132808)) (node (lf 7315497005) (lf 936857579513495574) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 786439) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 94565516967980) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 1044926382142177288) (lf 5436465229) (lf 5436465229)) (node (lf 7449862207) (lf 1071984265401319456) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136283269) (lf 128652189499498) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 954863184077553718) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 7453178237092054122508) (lf 14564384981) (lf 14564384981)) (node (lf 3178801) (lf 1044939578563608618) (lf 3178801) (lf 3178801))) (node (node (lf 10478020867438799962124) (lf 7895963154052764991516) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341807) (lf 15435956326) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382180388) (lf 7231817312605183361044) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391845) (lf 127558248759390) (lf 3391845) (lf 3391845)))) (node (node (node (lf 84122371432581) (lf 11543085067) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338427555) (lf 1026913081534218280) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206509461699) (lf 936857581996605510) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 765696601867190298) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473613) (lf 981896878013235276) (lf 3288473613) (lf 3288473613)) (node (lf 11812577420) (lf 119858847760436) (lf 11812577420) (lf 11812577420)) (node (lf 5839167571) (lf 1044942874816839688) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 909823886718533668) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 8412490000317058220056) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 127552744357900) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244351) (lf 972885284402790462) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 117658213859356) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 112157703012428) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 1071938082556903444) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 8634112140179386712092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 8634112170965712289876) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257833) (lf 118757993480214) (lf 15638257833) (lf 15638257833))) (node (node (lf 80999653353768227677749252) (lf 1053941278180196404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 126455380754476) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362968260804) (lf 720650709317632008) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023635) (lf 747685501624156192) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 117654187327499) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 963869283820683316) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685190164) (lf 6272559594774731063308) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3326235) (lf 130856380121124) (lf 3326235) (lf 3326235))) (node (node (lf 32437673631771) (lf 126454038577176) (lf 32437673631771) (lf 32437673631771)) (node (lf 171527438237736) (lf 128656551526476) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332689952801) (lf 972881982512414732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 1044943978355015748) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 981868290979348504) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 8412526037910170271784) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1053962166686449754) (lf 127008023044291) (lf 127008023044291)) (node (lf 130857655943338) (lf 891817184522125334) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385041) (lf 102263910432826) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 8043744281021662281772) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 8191075019440519381000) (lf 14027448523) (lf 14027448523)) (node (lf 2023639) (lf 8781505950983259668512) (lf 2023639) (lf 2023639))) (node (node (lf 99516339626131) (lf 9060614240) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318323159184) (lf 117659958689846) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311441748167) (lf 909804095509020684) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260711) (lf 999917875672891430) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539944263818) (lf 8412697165899917639704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 125358956118106) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789603) (lf 8191291194421656813580) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 1044957172628963398) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 11274616843) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 8412634124301227360296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 1053968764158951526) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 936859778536783894) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433739) (lf 15301640199) (lf 1433739) (lf 1433739)) (node (lf 33538124898341) (lf 8634112148975479734316) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965261) (lf 1044931879700398088) (lf 7583965261) (lf 7583965261)) (node (lf 210014103650366) (lf 936839987327189028) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7822230218758660702340) (lf 7895909108658213191704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074931) (lf 8486484158687564480566) (lf 4094074931) (lf 4094074931)) (node (lf 119311374647448) (lf 720652908609404940) (lf 119311374647448) (lf 119311374647448)) (node (lf 3424565) (lf 972881984928333872) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 8486457149184428113996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 127558718603460) (lf 720657306655916052) (lf 127558718603460) (lf 127558718603460)) (lf 3539301))) (node (node (node (lf 684626317392527492) (lf 963864887586111532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322021408760414342) (lf 6715425585324827770924) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478226456714) (lf 1071971068376105040) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856946225) (lf 1044928582373425178) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288604689) (lf 112156629106699) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 7674755336560062316552) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 127555160375332) (lf 3162383) (lf 3162383))) (node (node (lf 2214797335) (lf 8043591147639215128600) (lf 2214797335) (lf 2214797335)) (node (lf 3691307031) (lf 126456320278586) (lf 3691307031) (lf 3691307031)) (node (lf 1826911) (lf 8191102043237306908684) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 7674737351848366751806) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 126454307012636) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8634112166567665778764) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 7453367392674450538516) (lf 135805324288199) (lf 135805324288199)) (lf 3506545)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 725166411895472272) (lf 94569274638376) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182341) (lf 8486484176279750525014) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 93461307228182) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479126669) (lf 12214255627) (lf 112710479126669) (lf 112710479126669)) (node (lf 127555161366694) (lf 7896125292435443646508) (lf 127555161366694) (lf 127555161366694)) (node (lf 114362968211596) (lf 891787497707847688) (lf 114362968211596) (lf 114362968211596)) (node (lf 1728691) (lf 6272640670563140157472) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 117655261069323) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 981883682330198068) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 7305577262904345001996) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473693) (lf 7305766428382346068006) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 918817893310365720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399019) (lf 14227865684) (lf 34638710399019) (lf 34638710399019)) (node (lf 193520556703776) (lf 7674728317161321299980) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490133) (lf 1044949475913236548) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 83571944325144) (lf 1597603) (lf 1597603)) (node (lf 1017911383730471075) (lf 102265856147496) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1035945575395639430) (lf 8634112174264247173210) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742821) (lf 999903577189629974) (lf 7315742821) (lf 7315742821))) (node (node (lf 647179) (lf 14227767307) (lf 647179) (lf 647179)) (node (lf 102816082649251) (lf 963864885774172204) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 882780298319003656) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 1044943975939096608) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 1053967666459263076) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 5903651734897633214476) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162411) (lf 8781650069469870669862) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 8634103130781108699160) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 15301640288) (lf 4094124085) (lf 4094124085)) (node (lf 15772442819) (lf 1044957168736649228) (lf 15772442819) (lf 15772442819)) (node (lf 3408225) (lf 8191291228506517274698) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 1026913083346157608) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8486457129393218813992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 936836691275677728) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 15571025942) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (node (lf 59926672416781) (lf 7896026217641687826484) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583965201) (lf 972881982243979272) (lf 7583965201) (lf 7583965201)) (node (lf 3260675) (lf 891806189405683748) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 92369177608216) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074901) (lf 100063075106870) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224275482) (lf 7305631306099873546252) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227961) (lf 972891880533131312) (lf 3227961) (lf 3227961))) (node (node (lf 87971467575436) (lf 8043591149838238384156) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015844192430) (lf 963882476886474828) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029808136231) (lf 7305631310497920057364) (lf 61029808136231) (lf 61029808136231)) (lf 3457383))) (node (node (node (lf 1138699) (lf 1053936880133685292) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 8043591158634331406380) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 5460866824533992112136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171696) (lf 7231979445490303877146) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805715085) (lf 1053954470104891403) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 8412634130898297126964) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1044949471886704648) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 127556100014116) (lf 3293455) (lf 3293455))) (node (node (lf 1677893641) (lf 100065759117336) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 918836586081779770) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338127) (lf 972870987395973132) (lf 6510338127) (lf 6510338127)) (node (lf 3342663) (lf 1044946176975650878) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 8633995046589074866204) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 963886874932985940) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 972886381095862292) (lf 127008828350631) (lf 127008828350631)) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 702645114081869848) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 774711502401011752) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026937276495052932) (lf 1053959967663194198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355929156955920744490) (lf 909818389160312854) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552835717) (lf 100064618610742) (lf 112711552835717) (lf 112711552835717)) (node (lf 127555161366664) (lf 8633995055385167888428) (lf 127555161366664) (lf 127555161366664)) (node (lf 6376005711) (lf 127552475807752) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 7010555469509138186272) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 1035947770391609434) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795094032) (lf 98963563479092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112082825364) (lf 8191020978444014092300) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244321) (lf 1044939578295173158) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 8043735262827291246616) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834534455804051482) (lf 14227996756) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6778806307) (lf 8191246158425383026700) (lf 6778806307) (lf 6778806307)) (node (lf 3424599) (lf 1044957172494745668) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 119858042454056) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294601) (lf 1053967664244621408) (lf 4765294601) (lf 4765294601)) (node (lf 7584194637) (lf 909834881834975254) (lf 7584194637) (lf 7584194637))) (node (node (lf 647215) (lf 14362001419) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 8634058105779951190060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 127552475922440) (lf 16040714439) (lf 16040714439)) (node (lf 1908953) (lf 999917875270238240) (lf 1908953) (lf 1908953))) (node (node (lf 117110136316053) (lf 1053968765970890854) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 8412634131997808754742) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101266) (lf 6493947545257412608012) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3391789) (lf 1044931881982099498) (lf 3391789) (lf 3391789))) (node (node (lf 33537051025429) (lf 1053925883205468184) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 126459138850916) (lf 4094074909) (lf 4094074909)) (node (lf 13134604257418382426180) (lf 855765297221779476) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3514795) (lf 1071975472529522768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 810742500255236140) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 1026913080728879144) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221763) (lf 1071944680097038368) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 7010483408616565243930) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7600842271574581133446) (lf 917511) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634470540) (lf 102266661453876) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 7453367386077380771848) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178761) (lf 127554757672996) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 94568200896536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482930) (lf 1035927977370370102) (lf 1482930) (lf 1482930)) (node (lf 122610245066907) (lf 855760899175383052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 1071975470382039088) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 100066027552796) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 8634058123372137234508) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012120989734) (lf 8781370836397368541204) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457387))) (node (node (node (lf 614411) (lf 12080021515) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 8412535047308448284716) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 7453115184498247565320) (lf 59928820162573) (lf 59928820162573)) (node (lf 958515) (lf 1044939577489866778) (lf 958515) (lf 958515))) (node (node (lf 11879456905) (lf 112157702848523) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 954862083492184116) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1044957168468213768) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 999907975236206628) (lf 3227927) (lf 3227927))) (node (node (lf 119307280490633) (lf 819738702581776408) (lf 119307280490633) (lf 119307280490633)) (node (lf 135252682399922) (lf 1026922977138868282) (lf 135252682399922) (lf 135252682399922)) (node (lf 122610245099727) (lf 7010555458514021908492) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195211) (lf 8781587032269226901566) (lf 3195211) (lf 3195211))) (node (node (lf 999903581619609754) (lf 954848890426392604) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5704818755) (lf 981901273442500692) (lf 5704818755) (lf 5704818755)) (node (lf 9076870068535266394310) (lf 1044949472692011028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 53328528777233) (lf 85769423945756) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 8486529211176512684116) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 855768595756695574) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 98965106982964) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 119858310889516) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 5903624711100845686792) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 8781587012478017601562) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 981902375571374166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 8043744285419708792884) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650685304900) (lf 5903624713299868942348) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244315) (lf 1071971067906097188) (lf 3244315) (lf 3244315))) (node (node (lf 118757994471560) (lf 119856968712216) (lf 118757994471560) (lf 118757994471560)) (node (lf 3691421721) (lf 13690994764) (lf 3691421721) (lf 3691421721)) (node (lf 122610177917086) (lf 7305766414088694906892) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440973) (lf 1071984267414585406) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 7896017203845363302440) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 1035945569556414550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 855780690384781334) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980775231620) (lf 981886982677020730) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 8486457131592242069548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 972881983854592032) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 119856096477274) (lf 86321931657363) (lf 86321931657363)) (node (lf 797232803100295312) (lf 102266795671606) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104422856248672326) (lf 792710503452557324) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162407) (lf 972891879862042662) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 8043744270026546003992) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 128657222615126) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 1044946173620207628) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 999917877820375110) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 810740301231980584) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608580) (lf 11275206696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 180325276237832) (lf 8634112179761805312100) (lf 180325276237832) (lf 180325276237832)) (node (lf 1957999) (lf 118760543928342) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1106016) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 7305703361494888349704) (lf 6510223439) (lf 6510223439)) (node (lf 210014640652382) (lf 765703198936973348) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6641530511650192507012) (lf 6346382606463792283672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 963870382258569270) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 972862191302819852) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211569) (lf 8781505956480817807402) (lf 3211569) (lf 3211569))) (node (node (lf 10478020865789331144716) (lf 756690505747988508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228341791) (lf 15704391786) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425541) (lf 7305604288900155785236) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424613) (lf 1071978771601277022) (lf 3424613) (lf 3424613)))) (node (node (node (lf 92919001325701) (lf 11543863340) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875298467) (lf 8634112146776456478760) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 936859781019861066) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344681134) (lf 792718200034066458) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2214731785) (lf 981896874993221643) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 12080382004) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 972886380290555912) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 936845484885409828) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 8633850929201975492632) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309043) (lf 119859250413626) (lf 4228309043) (lf 4228309043)) (node (lf 122060489179290) (lf 7010510422517748121612) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309887) (lf 8191237178713918963774) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 972868788909555732) (lf 135805726957799) (lf 135805726957799)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 10625756950164884619280) (lf 1035913683719208988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 1035944470044786772) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241449) (lf 999887084514967574) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000833945388945089052676) (lf 98965375549492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104447402121) (lf 128654404042796) (lf 128104447402121) (lf 128104447402121)) (node (lf 936861435992506508) (lf 792708304429301768) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 118757993512992) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 981883681256456244) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 6493920523659648335884) (lf 119311307530437) (lf 119311307530437)) (node (lf 3375389) (lf 130857453862948) (lf 3375389) (lf 3375389))) (node (node (lf 32437539397651) (lf 128653061865496) (lf 32437539397651) (lf 32437539397651)) (node (lf 171527438237720) (lf 13691125836) (lf 171527438237720) (lf 171527438237720)) (node (lf 193520556818512) (lf 8191210129628363997196) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391829) (lf 1044946177378304068) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 83571944194072) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 8633886966795087544360) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 119854284406874) (lf 127008023109831) (lf 127008023109831)) (node (lf 129207784521898) (lf 909831583300042774) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647185) (lf 13691314252) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 963864884700430380) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1044923083607244808) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 7674728328156437577760) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670547) (lf 7516979211) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 936825693675896844) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309863) (lf 127557845696550) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 8634058094784834912280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 126458467762266) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772475619) (lf 8781587004781436207116) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 8781650087062056714310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 11275427880) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 918826690477129768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 666609718516678668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 118761215098902) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695883) (lf 15301927012) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 1035922479812231212) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 7231979435594699227144) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 118758396182564) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 8043483061248158040088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 8634058111277509328950) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 6125039685380314759180) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 8781505959779352690736) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 8486276978811053899804) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 8634031101774372962380) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369781444) (lf 6493974571253223391252) (lf 15369781444) (lf 15369781444)) (lf 3359079))) (node (node (node (lf 756683911430455428) (lf 94567060471852) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707362447494) (lf 98967589650476) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634058123378647646346) (lf 122060287156318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856716849) (lf 972874286870429722) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 112159514951756) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 12080513076) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1044946173351772168) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 936853181466918948) (lf 3211535) (lf 3211535))) (node (node (lf 1677910025) (lf 8412526029114077249560) (lf 1677910025) (lf 1677910025)) (node (lf 7986405399) (lf 128655343566906) (lf 7986405399) (lf 7986405399)) (node (lf 53332690034775) (lf 7010528436916257636364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227975) (lf 972886383914434622) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 128653330300956) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1035940071998275660) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7674728321559367811092) (lf 135805324288167) (lf 135805324288167)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 774711501327269928) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026937276964839618) (lf 8634058128869695373398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13355938164705535475786) (lf 96760244764694) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112711552868493) (lf 12214951990) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957384) (lf 918828888426643500) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695823) (lf 936823494652641288) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 972868789714862112) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 117657073221718) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 1026919677798645812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551708356) (lf 7453151215494289850380) (lf 118761551708356) (lf 118761551708356)) (node (lf 3490077) (lf 7453340380972290916390) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 8412634115505134338072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859683) (lf 972885281047347212) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 999917877686157380) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 810733704162213916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 112161460944936) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575865442438) (lf 1035947768579670106) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315742797) (lf 127556100014102) (lf 7315742797) (lf 7315742797))) (node (node (lf 385031) (lf 14228217940) (lf 385031) (lf 385031)) (node (lf 129205167055019) (lf 981879283209945132) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 936823494652755976) (lf 14966972619) (lf 14966972619)) (node (lf 2023657) (lf 972891879459389472) (lf 2023657) (lf 2023657))) (node (node (lf 117108525703317) (lf 125351842578439) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 128655075131446) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 693631310845132812) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195179) (lf 7010555475006696325162) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 1026904285441196056) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124077) (lf 15435874400) (lf 4094124077) (lf 4094124077)) (node (lf 15772442787) (lf 8781650055176219508748) (lf 15772442787) (lf 15772442787)) (node (lf 3440993) (lf 1044949476315889738) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 1035920282600914984) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 954855487496159272) (lf 96218610196643) (lf 96218610196643)) (node (lf 113813212455107) (lf 118757994176544) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960527) (lf 1071978764487606294) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651596) (lf 8412535051706494795828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027440332) (lf 8191210127429340741640) (lf 14027440332) (lf 14027440332)) (node (lf 3293443) (lf 909820588183601188) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 6641602569237720039448) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557072917) (lf 8634103147273783115830) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 7453205258689818394636) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309881) (lf 8781587024572645507120) (lf 3309881) (lf 3309881))) (node (node (lf 86321998758028) (lf 8412526031313100505116) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015844192414) (lf 8634040108973627719756) (lf 105015844192414) (lf 105015844192414)) (node (lf 13208400242012121219142) (lf 7674566191972782178324) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359083))) (node (node (node (lf 106507) (lf 94567329038380) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 810742497369554988) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 5682227753418909384712) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 7674701303260138422298) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11879456909) (lf 1053954472319729740) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 918833287546896436) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 8781587002582412951560) (lf 14698602707) (lf 14698602707)) (node (lf 3326223) (lf 936856480001851428) (lf 3326223) (lf 3326223))) (node (node (lf 2214797321) (lf 7896026202248525037592) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322663) (lf 8412670162993851039802) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 8191120057635816423436) (lf 6510338079) (lf 6510338079)) (node (lf 3408201) (lf 972891881472655422) (lf 3408201) (lf 3408201))) (node (node (lf 12819095707) (lf 918820093407363100) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8486466160781729382484) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 7674755343157132083220) (lf 135805726941351) (lf 135805726941351)) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 756688302966505483) (lf 1335429) (lf 1335429)) (node (lf 88521156264080) (lf 6715425583125804515368) (lf 88521156264080) (lf 88521156264080)) (node (lf 1026937276964839556) (lf 117655261151318) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13355938164155175485482) (lf 118758396182550) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 918828889500385324) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (node (lf 974951) (lf 972874287273082912) (lf 974951) (lf 974951))) (node (node (lf 29139004497941) (lf 1053962168632688730) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 1026919678603984948) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551593620) (lf 1044916486805815308) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277089) (lf 972885282792177702) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 954846690329395224) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584825526706189451290) (lf 119861129461846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7181492323) (lf 8781541968785162420236) (lf 7181492323) (lf 7181492323)) (node (lf 3473751) (lf 972891882009526342) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 11275075624) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 125351842578528) (lf 5436399625) (lf 5436399625)) (node (lf 7584194605) (lf 936856480001851414) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723245044590002182) (lf 14630469639) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 981879284283686956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 6494001586253917896712) (lf 16040845519) (lf 16040845519)) (node (lf 16510681304) (lf 127557845647392) (lf 16510681304) (lf 16510681304))) (node (node (lf 99516339626117) (lf 126453166243942) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 8486421108292781178934) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 7010456379322219577356) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457325) (lf 7674701312056231444522) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 6715371533333206204444) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 128658162139236) (lf 4094009373) (lf 4094009373)) (node (lf 13134604257418382426148) (lf 118757188091924) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3539297) (lf 1044957173300052048) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 837764098019508268) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 1035920280117837864) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206375243971) (lf 855777395541000234) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 7231844337501482516506) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 1106032) (lf 1187857) (lf 1187857)) (node (lf 11812577450) (lf 112162266251316) (lf 11812577450) (lf 11812577450)) (node (lf 14027440272) (lf 7674728314962298044424) (lf 14027440272) (lf 14027440272)) (node (lf 3227913) (lf 855780690384781348) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 7822194189957278826520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148162708) (lf 1053942375879884854) (lf 12148162708) (lf 12148162708)) (node (lf 122610245001371) (lf 891789696731217932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506491) (lf 8781650074967428808752) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 102265050841116) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 981896876469731404) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 936830091722522644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3285391))) (node (node (node (lf 1155211) (lf 918833289358835764) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 102266124582956) (lf 2751782921) (lf 2751782921)) (node (lf 12249124497688531386436) (lf 7674476113383164837896) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 1044942876024799258) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 112159515082828) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8781650052977196253192) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 1071965570347876388) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394313) (lf 102264782405656) (lf 119307817394313) (lf 119307817394313)) (node (lf 135252212596902) (lf 1053944574903140410) (lf 135252212596902) (lf 135252212596902)) (node (lf 122610245099679) (lf 7305703363693911605260) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244363) (lf 999917877283504190) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 8634040082585348653084) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 8634058127770183745620) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266394278) (lf 8781587009179482718228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 53328528744465) (lf 8486529180390187106332) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111747289283) (lf 8634103163766457532500) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257893) (lf 855771894291628054) (lf 15638257893) (lf 15638257893))) (node (node (lf 42333143965709) (lf 98965375418420) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920688686960707141640) (lf 11543511084) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912724082829) (lf 7010429355525432049672) (lf 114912724082829) (lf 114912724082829)) (node (lf 13651122103079349665842) (lf 999917874867585050) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 981902372551442443) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 963869282746941492) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685304852) (lf 666609713080860684) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3277083) (lf 122060286967844) (lf 3277083) (lf 3277083))) (node (node (lf 972865490711117960) (lf 10201333784) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691323417) (lf 125358016593996) (lf 3691323417) (lf 3691323417)) (node (lf 122609909481630) (lf 7453340366678639755276) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457357) (lf 972886384317087812) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 10200743947) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8043591156435308150824) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 1053959968065929302) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857656139978) (lf 118759067353110) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 139275) (lf 102263910301754) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 7674566185375712411656) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 8191210140623480274976) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 126453166162016) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318457409680) (lf 112162400469046) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672278) (lf 855760899175268364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211559) (lf 1044949473899970598) (lf 3211559) (lf 3211559))) (node (node (lf 6862900449933387776138) (lf 963853889584152600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 14362214486) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772459235) (lf 8781559983183671934988) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 127557845958726) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 837761898996252712) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 7822338313941447966760) (lf 1368103) (lf 1368103)) (node (lf 180325276221448) (lf 1035953266137808996) (lf 180325276221448) (lf 180325276221448)) (node (lf 62129856929895) (lf 999907975236206614) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 786443) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 8634103141776224976940) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 972874285662470152) (lf 62128917192783) (lf 62128917192783)) (node (lf 210014640652350) (lf 792724797103849508) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7822122132367603810436) (lf 6641530511643681980440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 8412679167994082541622) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384921) (lf 8191048000041778364428) (lf 14564384921) (lf 14564384921)) (node (lf 3244337) (lf 972891880130478122) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 6641602571436743295004) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228309039) (lf 7896161338824648720460) (lf 4228309039) (lf 4228309039)) (node (lf 127558718603460) (lf 972862191839690772) (lf 127558718603460) (lf 127558718603460)) (node (lf 3457381) (lf 1071984269562069086) (lf 3457381) (lf 3457381)))) (node (node (node (lf 92919001391241) (lf 918828891043889196) (lf 92919001391241) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 1035920280788975656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8043708269824413548682) (lf 118761215402064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 8191102050933888303130) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 981896878281670732) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 8191246156226359771144) (lf 5704933443) (lf 5704933443)) (node (lf 3244301) (lf 118759067353124) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 98966247473176) (lf 1677910037) (lf 1677910037)) (node (lf 4228309031) (lf 12483035194) (lf 4228309031) (lf 4228309031)) (node (lf 120410617757850) (lf 7453232280287582666764) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 1044942878440718398) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 10469769244) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8634103159368411021388) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 7010528441314304147476) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 1053928082228723740) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747289221) (lf 1053958868554301524) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542568) (lf 127554086502422) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000834017446539126980612) (lf 12214255623) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289417) (lf 11543642156) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968260748) (lf 855758700152012808) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 999887084515000352) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1053959967663112203) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 7010429357724455305228) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391773) (lf 972874287675736102) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 10201464856) (lf 50031738724379) (lf 50031738724379)) (node (lf 171527438139416) (lf 117661971955796) (lf 171527438139416) (lf 171527438139416)) (node (lf 193520556818464) (lf 1044939576550342668) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424597) (lf 972891881875308612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 83572212629528) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 100066832859176) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 8486529214475047567450) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1071985919098699946) (lf 936853181466918934) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 13690830859) (lf 253963) (lf 253963)) (node (lf 129204227498147) (lf 8412679162496524402732) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 747672307484622856) (lf 14966989007) (lf 14966989007)) (node (lf 16577781975) (lf 972885282389524512) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 9329049696) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 12214599734) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 118756651221004) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326247) (lf 1071975469710950438) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539877081226) (lf 1026904284635856920) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 128657491050586) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007363) (lf 999917873928060940) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 1071984267951456326) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 963862685005709323) (lf 73735) (lf 73735)) (node (lf 88859811120682653817520134) (lf 954855486422417448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 114357061681174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 127557308121110) (lf 7584210991) (lf 7584210991))) (node (node (lf 1302663) (lf 15301640203) (lf 1302663) (lf 1302663)) (node (lf 33538393350181) (lf 1053936878321745964) (lf 33538393350181) (lf 33538393350181)) (node (lf 7584096337) (lf 7305766411889671651336) (lf 7584096337) (lf 7584096337)) (node (lf 3227907) (lf 127554489204772) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957885309060) (lf 8412417942723020161048) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187605) (lf 1026920777310273590) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 7010483400919983849484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 972885283463266352) (lf 3424567) (lf 3424567))) (node (node (lf 720662262378037388) (lf 8633850931400998748188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309471) (lf 954875278705459276) (lf 105015911309471) (lf 105015911309471)) (node (lf 15571132612) (lf 7010483405318030360596) (lf 15571132612) (lf 15571132612)) (lf 3408231))) (node (node (node (lf 756688309476966532) (lf 94567328907308) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8486322024707295297670) (lf 7527082324569524437036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 127558247948382) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722499121) (lf 8191147086930162090010) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219409) (lf 1026932874555457612) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 7822338320538517733428) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 972891877848776712) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 118760006991908) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 8633886957998994522136) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 12483166266) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 7305676342096147333132) (lf 6510338139) (lf 6510338139)) (node (lf 3260743) (lf 8191246185913173721150) (lf 3260743) (lf 3260743))) (node (node (lf 10805829787) (lf 10469900316) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1053954470507790412) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 972885281584218132) (lf 128108608413863) (lf 128108608413863)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 88521290514584) (lf 8412490009113151242280) (lf 88521290514584) (lf 88521290514584)) (node (lf 954875284410613892) (lf 981902374027870294) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164705535475754) (lf 104457765683222) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293049477) (lf 954863185621057590) (lf 95118293049477) (lf 95118293049477)) (node (lf 127554691580040) (lf 8412634126500250615852) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436465227) (lf 118756382785544) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 7010528447911373914144) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 119853210615819) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126824) (lf 1035926877187604532) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 118761551708308) (lf 7674512144379207122956) (lf 118761551708308) (lf 118761551708308)) (node (lf 3522845) (lf 972881984257245222) (lf 3522845) (lf 3522845))) (node (node (lf 87421711769747) (lf 8633995044390051610648) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 127557845942340) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 116559507521576) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 1053962167089184858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742765) (lf 1071961172301299734) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 14362001415) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 8412697176895033917484) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 118756382900232) (lf 16040714443) (lf 16040714443)) (node (lf 2023641) (lf 1044949473497317408) (lf 2023641) (lf 2023641))) (node (node (lf 99516071190661) (lf 125351842578443) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 12214730806) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 6125012663782550487052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260715) (lf 7305703380186586021930) (lf 3260715) (lf 3260715))) (node (node (lf 33537319477275) (lf 8634112137980363456536) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124061) (lf 15704342624) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 1071984264059142156) (lf 1876069) (lf 1876069)) (node (lf 3473761) (lf 999917878491463760) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122439) (lf 1053934681110429736) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 963862685677174824) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410416455883) (lf 999887086058979360) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 130857453862934) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695903) (lf 15704342539) (lf 1695903) (lf 1695903)) (node (lf 90673421238057828838834188) (lf 8633895980591412068404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912791199888) (lf 1044939576281907208) (lf 114912791199888) (lf 114912791199888)) (node (lf 3318163) (lf 936842186350477348) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 6715389545532692463640) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661720085) (lf 1026920778115612726) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558295504352788506) (lf 972865489837752332) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 999917876343980080) (lf 3359035) (lf 3359035))) (node (node (lf 87971467526284) (lf 8486313007608072929308) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015844126878) (lf 963882477960216652) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208400242012121219110) (lf 972865490374623252) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391851))) (node (node (node (lf 221195) (lf 837768496066019380) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 810742498443296812) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 5903588682303826657288) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 972881983451938842) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 112157702848519) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 999917873659625480) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 118760409694244) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 819738701508034584) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465887019174) (lf 954865383100809274) (lf 104465887019174) (lf 104465887019174)) (node (lf 6376087639) (lf 1044928581433901068) (lf 6376087639) (lf 6376087639)) (node (lf 3424585) (lf 8191291221909447508030) (lf 3424585) (lf 3424585))) (node (node (lf 14966579355) (lf 8043735265026314502172) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 8634040113371674230868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 972891878654083092) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 810731505138958360) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8634103164865969160278) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 999890383049900054) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 12482723847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 7896161321232462676012) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 1044919785072312328) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 1044931881311010848) (lf 974935) (lf 974935))) (node (node (lf 46731190542357) (lf 1053962166686400523) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390276241) (lf 8634112153373526245428) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (node (lf 3293473) (lf 972886382303821862) (lf 3293473) (lf 3293473))) (node (node (lf 120407060603027) (lf 8412670144302153367576) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 14362083414) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913024067) (lf 7674755338759085572108) (lf 6913024067) (lf 6913024067)) (node (lf 3490135) (lf 8191291226307494019142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 1053928084040663068) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404677) (lf 125355600674856) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436383241) (lf 1053968763756265568) (lf 5436383241) (lf 5436383241)) (node (lf 7315693645) (lf 118760409694230) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 14630838362) (lf 1187979) (lf 1187979)) (node (lf 8633913990596238000266) (lf 1026915279752134700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 7674593206973476683784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 892989) (lf 1071975469308297248) (lf 892989) (lf 892989))) (node (node (lf 117108525670533) (lf 128650377510919) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 918834387058524214) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568621101254) (lf 7231817308207136849932) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3506477) (lf 972881984525680682) (lf 3506477) (lf 3506477))) (node (node (lf 33537319477269) (lf 92369446043676) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 15301738596) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 693635708891643924) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309923) (lf 8781650092559614853200) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2751668233) (lf 11543085063) (lf 2751668233) (lf 2751668233)) (node (lf 127005875314855) (lf 1053934678895755304) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314784459) (lf 936853183950094398) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344877774) (lf 7305631313796454940698) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140957193) (lf 917515) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 116560312827956) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027423888) (lf 972885280778911752) (lf 14027423888) (lf 14027423888)) (node (lf 3260681) (lf 882802288551657508) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 8043555118842196099096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148162708) (lf 112162668904506) (lf 12148162708) (lf 12148162708)) (node (lf 120410684874907) (lf 909804095509135372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 112160655638556) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1026932871938179148) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 118757188206612) (lf 131407277777123) (lf 131407277777123)) (lf 3309935))) (node (node (node (lf 1269899) (lf 954862086377865268) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 112161729380396) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 972854494452875272) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 8191246166121964421146) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 963886877818667092) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 8486457135990288580660) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 1071984263790706696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293463) (lf 936859778536783908) (lf 3293463) (lf 3293463))) (node (node (lf 87971199090824) (lf 112160387203096) (lf 87971199090824) (lf 87971199090824)) (node (lf 135252682399910) (lf 116561923440716) (lf 135252682399910) (lf 135252682399910)) (node (lf 122610177982670) (lf 972874285930905612) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342667) (lf 127557845893182) (lf 3342667) (lf 3342667))) (node (node (lf 53328528793629) (lf 963856089681149980) (lf 53328528793629) (lf 53328528793629)) (node (lf 6778626117) (lf 1026937269984690260) (lf 6778626117) (lf 6778626117)) (node (lf 8781695141208057757862) (lf 999917874464931860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p35625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafa218c05b086101c602b8070814301f4050409f80fa027a7ebc07f1fad06a603f81a8834f01fc0d341ad80fe06b2219c05b086510d602d8434885f016c217500d87da403288dc04704393f4602c8fd0a233010c078806aa1af435c03051178b6600d239ec7e90e7944562d3862ca2270bac07583148e671ccc152470780f207941cb870703251c6e38d8208a1a70794029836f21a544460f98214886f016c21b50e184f643823b1d0930ec51c1e38382a6a21f16142c3873789ea159a383c7370e0d1d963d68764a1c3039c870508586d6421270dc36706d2386a3bfc57115551cb63b3877e8dab005436a872ca21b04240b28158a21701fc0fb90fca21300c400d841aa20f03ec036c05700d9441608780349fdb12f48794fe381023f8a378c0471fd902f637880bca20703ec012801d0ddd440608190ff895a036a87ec1030df712bc06d46ef851e01b2375c04f017a013c37586ef0ff61fdc36d86fb00c20564138836304cd43ee03c90aaa18b016486250f98e360832874c3e321d1423e84780bca0eb0bbc83a47fd820643da3b5c76b0ef71ff43bd50f781020bec06d446b810611aa848c0bd2122056a87ac0f521e511be041846e94d3299c3288a68a1e7016417e80daa1e3079403b810d21df0dbc85550ed818e0ca237ac6f5017943ae027816902b543a63098452a1cf0b1418a50c782d2431a872c6eb0179438e83b824ca1c305b484247ef90061fbc34350df809e09dc01d8060a1bb1b743a350db82d2039413d82e9210b013c3a287ad0e5a092c007800521091d1602786e10dfe1d12847d08f04a11ce63d68738a1b3036426e47738ece1dca376c6ed0179435e8578208a1ab1b7437350d3821a0562868c4eb0ada154a867c2ff07ad4336617844b17c90a8e03c82a2a1970ecc5b650c990221d664018758a18f013c07281dd0412056438dd0930e351cde3ee8736a18b17bc21a46d58f5a1b52861c2fd04cd43063228604a17f20443d1c8030f451bce37980bca0571e7c3dd88168f1b200c3c647338e6640ac18a50bd8d3e15c436450bb83ea0f6a85cc33307820e6a3f3c0f30fcd42de25880daa16b12f42c250b3808a01ba4ebc0f113ad42c611385d304a51ca63fb8728a15f1c6c36ec7f70db942b60b48208a157014405e909102c142a63a1831a8eaf203c3ab50a781ae0f6a838d07106313f9634386c11fca1fb2852c6c9101b1b047f2880ca13f3f643e047358ffa1cd2847d08f0e51281e029909e93af01f4021809e939b27344eb823d140d428e37780bc8edb1fdc3b650a18e5a1eb43b8509f844e093284ec3e30a46109284dc16d20dd408e02290228da304343a446cd80a2039c142816d017a1bac37786cd0da21b6c37d874580c2000c0ac46e581160c5437287fd0e89426604190978956036a84ad09101791d263a480bca1271fdc37d50918df6423e3fb86ee8e931bc480f81588daf1b5c3a447e780fa07343f346f78ff61bda846c051007603940b4906f80c202f483786daa1031f743834725a1021c92845c1e302b101ae02b806aa1131fec392406980ae01a2381c7fd0e05421e10480bd20de1c620d5c07f03551bf637e87dd0e5542160ac806121071bdc840c7fb0db541fe0759072a0fb1b5c396507b86120df283cc8110faf200c3eb50778e5a02f436b86f2a0eb089c1255073862a41c605e874320df1fec37547e78092027a037c05700dd1b6636c87e6a0db011c7f841af80fe06ba1eac4b90b110f4e1ea80d507a541ae115822d0d2941a6101858ea0cf024c24950658d46108c2925063866a0d72830c1f907ae417e06c8586a09f1b042c8904f100141762c7869909c61ed43c78506a0af13b42a19056a0b71a8436450598266415282bc1410a2d415619b835ca0a71634828c78d209f200c3d9504d89da1514807c1350a2d1d2e360900f0e95412e32584231f4541262118fa88fe31fc4343478f8ff21e3a823c78b0f43203c3d050458a4a1e2c3cbc80f0f2d410e1d583ad06860aea820c7f90e9540fe35381570a4d40f618282b8a0770c0c15d5039881a122a81bc45f0915137e3628671101a203c3f044d589aa031c26f50358d32138c2825033803600c420b50319b2a0b447a7453f87da14fa817c08309660fb4237502d8e4a40ae3fd8742a053030c06385848ec31fec3b05027818e035c10a502580b610c4357842ea047015c07c817700d540863b7901f8fba1bf280ec05b0966406e21885eb8bc217ac34a5019866e0d6a80bc0cd01a600d280ac63920271a5c2e190118d821f14807c7f91009403602d84b3085d402e355857ea01312f406d50078d121a3c29d500583e61602801c6a90d79087607c805702fa01aa10bc21d0186085a800c4af09b93ffe06a82189ffb183c35486949ff703fc1934ff98602199a29fc0830966119a29cc53f0d1614e27fbc4af09ba030c2c24feb81060f9c7f54ff5895a160e02d83e5086115fe2c180d70afd3fce25684dc9fe3015c07e806c9fdf07cc25785849fdb015c07e806a9fd7121425584669fd312b42174fe78d821e847f2c80f0ffd3f8e18382bc9fc308a415c4fdf8c6a112c30c47c390061f0a7eec44b0aad3f6e2fb8fd09fb3203c4064fd7822e06a27eac9ef076e2dba7e9c4f109e600d27e8c229060609ba7e7c56d1f9b13ac2a84fcb8c7611f27e4c4230881) (ReplayFast.packedGroup 6 0xcac06283229e8b0a843248f44a47702740eb52399fb21b1291bc04500d948d61b48e1ca467165c2de523189c6141a917c5d70f5a1f02912c4e3244948b640885970f8616f2915c571217a48a62c792278f72205a912d0bd0a0e1e3c409522382660d72910c4f50ac5053e08781a68293053c00d8148a43f1924363521d8d1e171a90dc30507b148662778514a42f150c8ff52158d2e1fca909c4bd0ccd48461f68430a41f16ec906c7c50fb1482e04e82e2883b480c2854415882a007c20e5209899e481e3f986d90ce9481634885cca4071e4c40052018ade163a8ffc4ef0a2d469e31991a6a3e73f648f951fd866e0eba8fdc78d0f8616ec34085048c3318c430c51f989de146a8fbc09d23eb06840ea51f38c8a1b128f8c6b30a8147be3f987d30c3547b634785c8a3d713b428b51e98342479e22f8566a3cb10342e651e38d660dea8f0c2b1075d18663248618a3bf169c31351dd88be15828edc5ab0b8d47663d78780a3af1e342b891d58f6616328e9c3f90a2947460d08562a39f16ac01a51cd8ade15528e5c7a523931e3c28351c7860a0f5a8e2c4cd0c7611fa8e1c13f0a3547062d585a9006946fe3d787f4a37b13042c651bb89de15828dcc14106bd46de09181c4a36b0ac431451b38b4e17228d8c7f506621d5c1ce51af85620ea28d6c2b123570cdc1d451a986620e72716c07b00ea38b28d3c07b00f2469278ac14106c138b6266847e9c3738b470d836b1e2946962cc861a873f0ccc1e0839ea34713942ab50bb860a0e9485d51a180a61dc43b6907d2146002c126519f80f6128c3b4519d80fa03cc06d47bf8f9a1efa8cdc04b014146660f981010df5465e02885230ff240840b051958dee1b8a8c9c2eb079546462d68626a31f0bac8c6c6f30eca0f2a8c5cda70ba6365a8c4c043014138b670d8e2ca30f15ec8c2c4f50ac1460e2d68664a3030da40ac517f822a0cdc0d3516381f6011c8b1517d83be435a8bdc10f03de071c0d35179834e06ac08b8560a2ef12ec1fb51178b6a445a8bac0ff02c6086a8b9c36f224145c617f8326a2df03fc109516d87e20fbc34a516b81fe086a869c36f21a61bf41255169a1c6105a8b3c4ad086145960f883d6a2c70a3c03647258442437c392824a86430b841905161897610c28afc33506b5457608183288e971d2c1ac515b803201b28acc5a70b8d455e1808324a2ab07c410c515387ae45461ec833d075d453e17f81f921f940260fc9008a29b051c0a7811106b5452e3338665229316b4316514781f601aa8a2d0e30835450e25e9128a2830f942175009861a402289fc5ad0c0144f637e8250a15f12bc2c3420ba15e082a89dc36b211544e61b183d0a26f056c00ad01f002944d625684d6a2671ea42a8513187ca44be296842ea25b00cc20c512b8a460582894c30d0ccd449e25d8582a24b19b418d512383e2086a886c30d07ad44061b590f1a0ea1bf484550eb8f3e1a1a874c0f100d91ba60ed86e90e3a0822872c3e508351cce03c82c504461cca871c3eb07d21a5286dc0612106422a858c30d07b1427607c8177008a01a2847c17521ad4236400901d8f721632372c2e904e6038c02082d10dc91c1e3c4880086ff05a4845410b82161c1a1bbc3770d1a0dfa375c0590dd51cce17387328dcb01d4372501b80a6438a7e5c053211d203e02d901a90170114035480983ba4232403c3ed20391c1e1788706900b0bac18d480380f643a23ffc2f521e11fee02a90b08ff3128484e47f783ba4432377c05b0ddd1fc602d91008fd3077487547df83ba436a030c04f00c116fe34b85be8b831a5c2e0419380ee064a125c0530495023e03a808e854b01e4152419580ee0652045c0750115113e03d844e884b0154212424f80a6093a129c05304a50936029824c84a3014c128416180a205820adc05102b50576028815c82bf01440af415980a20562226c07b0899114603d8450811b01d404647db899a3f2a1acc69b06b1142e34c850a8a131a6428445078d32141a153c079054d114e03d84528a0b1a6428245c38d2e170a2ddc6970b7516f634b85bc8fab1fe43f847d18ff21f423cdc7f90f351dde3fc87768e9f1fe43a747c58ff21f123ddc8030ffd1e0e40187828e77200c39d470f90061c3a367c7f70d9d1d4e3fb87528e431fdc39047698ff643923afc7690ebd1d363b4874c8e831da43a047178ed21c5a3dcc7bb0f711ea63dd87a88f3f1eec3cf47938f761e4a3c4c7bb0f111c563dd87148fa71fa43ed47cd8fd21f4a3c3c7e90f0d1de63f487788f8f1fa43e346d3901e1b4a3d7c80f0fa91eb640787cc8ecf1d9c3d745a38f5a168a3eec7ad0fbd1d563d687548e471eb4391471d8fba1c72360c80b0d81200640486c08fff200436047f58ffe1b023f9c8070d811fb640286c08d0f1fd434347bf8fe61a1a369c7ed0d0d168e3df85a2802b1b4c00a46cf8d9e005286bc0e5009e435a890c39703ca0bc41e5507580a641d2845c10d00a2422a862c4ad2189430e02c90c2a077020481d503d810240f27f4c05b1fd1447e07e8ff2a23b040480044678106119a052c07d0149028e03e80a29fb701647ed426780b2099a234c08308d111b6041846c84df0164137426b80b209aa134c05904d109b602c826c8583020416042b981020ae215dc08105750af604082bc9fc302047f042bf8102)) (q (ReplayFast.packedGroup 6 0x14f26a9c77b0e4d180e2cb85ba8bff180c34485fe9a83350472f81b91aa535060de81b31a813ace37b81589c93117c3134c9d86de0bd484a4c85813a124a641c1e324f531de63b8c8518e606d46414c779c9231dc0dc8c9c9c9306f40d98c749b7308f432085c2912f0d542df482d9b721aec44b882d019e03040b1821b1c923eac0b580571935392602d843d1c9205a47594fab80ae32b2416c8971f5636e406980cf0b0e151c41653398c724ae27d5c05b00ae3eac21e8cfa90670484285482d905a133c4194db9912e016c02b8db919ee10f47d2489b8d5a226a790c6ab1e41322e06980cf00b6161c645858487030efc1c0518381a6030426e4f2180b6391e276853c912f225c6dc80d3018213747db4db981a6033c02d85870b0a1aac645c4f50a7932060b58c80921b322c0b38c84921305d40b9816d1b71226612986fd02c1225e44b816301a6033c060821b09ba2262469cf311f56174c7e348978d76225c412489da4721ec244bc5470a924cdc48688d3112e2272469c90d019e034c2a385871c8e234c35284231211243606980d100b6016435486012306180a484c0cf01a6161c02c8909121a16343d88fd90d8a174c7984e4780b60164723836b1e414cde06880cf00b20ddc356837d067a0f5a996d32d207d3826902835a9137016419a837c9133015c44c8c9502d6329a44cc17502da382244bc89b11324cbc44b53358b4a1802999c05926660a141418ec6a667016402b8cbd04fe32ba998d2e523a943ae35190eb20c94cbe27190650b1a4cb63cb87b0a6570a3c0385329803a099a993c6230c4a17ea8c9c1df23254c96174901aa10b05b484253238d1e1a4c1195321867a0eaa98fc221263b0bdc126531b8a2a052a98cc04700dd146600f8027005a00cc7e98518a62f405c21853158cb616b42fd531389124c461f38466a10f077c843455b8ab606ba987d06b04cd4c362a78194a617078c0868160a61301440f586f2a60f03cc0e4809ea60b07a4084816723014c0e27b930187ea1a5297fc0c1017e0f9c0268034a5fb0bbc12952fb809a10628c3c1e902c127e622b918693ab104c2e6499f896e187c1fa846892db25b44cf894f024227e24cfc11d0246267a4b6c96d13aa047c57e52f980b209a401580daa5ef13b497ac6b30d294bae31f92eaa5e71004978c5990b754bbe35992ed89ea15849088540a5d70ffc2dd52e983e24952973c6310ade4b9c340867f0c2a41e436252e78ade18c491e92d6a5cb18e4971c40123f5140e34085030b814b863f18674a5bb0ef496e52df88be124296ec6430112120e3f9878709054b6e3598536a41f18e43248599241e185296cc33b025e0d7a96bc56f0aa14b5638387daa5a7191c2ce8614a5a305d42c952cf813a0b7a8a4c08301024522966c30f0ce54b2e3e287e4a59301f404082e09d930da476452c78f161e5c29352c18ada4b02962c08300fa123a957c699255d4b0e26586709fcb165c34b8fe49a5b020c03f85649a534b0c69684731a514b0e23a84771c793c66719836b1e3124662bb857112314b060ab8e0d02ea326295fc4cf25094af6305826ea577133484652b9a4ae163a95bc16d19b94ad67ec86c69e8b0f047a252b38d0e4ac63c98504a55f0ccc1e088eea55b04ec1b052ab8d220d6a954c11b03a93b766e581b51a0d3b163608717038935ee16682c51af5356e6ad82c91db922264448237047a214a444c84504722222732c5990b7921fe7688e1306de3b1241ec4e50a0d20a6041807f2525207e41e887f103e048c414487f823e047443f483d903620d4090883c8f2b1d343ca4e6380fa020403f8d351cc60b24732529389de159a2efc5df0d294a163f986d90ce11d6e3e9875aa37f1fcc3e385ba9b830f0444a4939a37e185a47ac80d0d8d23be1da928490eb020c04086310c7618e447a911511dd21ce43a89430c7a21ca43ac6310c6e21d2499c9330c7218cc4a14933926618c449c4d4f9b824a4c6e781b91a9d37066e08e5aa54f137424752a58ade154a951ce771d4a06d46c552a1810601fc39b529f80fa01fc0e9529d80fa01fc0ea529b8faa204a94cc6d90fe54a5e2729295a3921fb2901d2030a0937066e081bd1a794a4e0d981b51a1d4a460dc8d56914b15bc452528f860608a4134528da1060562528c04b0145291e52883ff148d4a2e33e86810a494a2627685150a7614f425c8582a50f18dc32887bb102249c2942c63705421fd43ab8398a50708bc1188694a5031a5411883aea4ff161c06184da8ed7127c1f184250ed6114a93ec4a307c6174c212527b821a424293cd22108dd49de03d84a10ed149d609b8360a4e707d41d281a6a4e31a74363526f81fe07c406d526d81fe49ae0f980daa4d312ec21a4ccba4d2332c13e8f10a4d309e41428cc2a4cf18e4919526589ea4742931c5990b81498623a84731a21497e85f8552a4bb016c29c525b820203cc68b52598bee09ba86ac0c50435064e0f1810d0325022e86a808aa4af1ee4400525581020c1406d5253821204346815251822a06ba848c0512121493e2d786b10d29493606380c50cc90a961738223058a0a92925c0d9018e09a4924c01d00d9491e2969245897210d2908c4b3242142560ee909502bd490e1d2903ca483185c91fc3bf053a0ea291ec7a9102e1e9c3e986490c2a0cae33e86c48647) (q (ReplayFast.packedGroup 6 0x522e34f90a4a9130ea40fa81a8a90f16643199485a02216f2a41cd3d1a921b0c6a3548189561372a3fc6a90c0951f6267856f28163efaa3dc56f1f6d51e60418fd30a2a145c1f39477825a00d2a3ac19d03a951ce2bb8550a8e3489c2c6546f88de12ac24953cda79a27a2a36c0d707b1441604185150a2e0f9c88253d1a7a22baaa35c5711821470e20791c29257145428d8549021e0512488c92b0ae22442a34c3b316c1519e1d98b6ea8cb00bc01882c101b211baa1bc0d501ae50daa31c30528c307d41eb545f8f464752a2ec031003e052a617c651185d516e01781aea89f009ca27545989ee00d2a2bc50b0a0a0d5428151a58c664692a2ac20f01b5514e108814aa8a3468c08d818903a9513e069846ea89b0fd4237544b89ba512608081d2a88f1ea440b86c4a7934eec9e454458d5614da7d6c4230ae23eb2a21c2750bad51063c987c8a87f12dc1839436a87b3f9c8d1543b87ce1732a1cc2310b9150de160803308dd504657c94111601501ea038aeca86b048c4f654338d1e1a2429b54318d0a141aa17c10109b950b625b8664a857181c2d2940ca85318e45de54278b2e18e48df54258c1a173a9a4c6072691508e2679256a8433f9c9fc51c9a3921f62a0fc7d7283b1f8c338541b8fae50663f19417899e19c2a02c577280950562b793f9217e504e34e864b0d89504658192e715f5500ea018c0ea81f0f3c1bd540d8d5217eaa05cbc50c962f02a04c3bb13c9501e1dd89eea80b108c7d654038c96302aa00ca4507062cda9ffc6490ca231029fec6490ca230325f8c56f0ae22fc29fdc3f30d5615029dfc649277d4fe627292d6a7ef141429284390b194fd627c8694a08f139482391a2a7e7139496b9047a08e14129f8c4f923e14fbe091812112914fb601280d105814fae26e8c84a7d3035410d53e78846175230ec59d0ca218729f2c40120694f8e2178604a7c33f649ec53dfa44a2e929eec37d07b14f6e20885cca7b3192c93853d783de036a9eac41109254f4e1dd89e6a12b014484a520da41a16f29e8c3bb13d94f3e16082fb05c54f361018988a797080c4c653c995b60edc4e853c795be0eec4f053bd8d2e4ef258fc22906060b02584cb23163e2c24267904a941318c43198a08a78b18c43198c3ca093194482453c3878242e486486c6a78318c43198c08a77b18cc9de4df79bae37dc2c58dfea77f194459051b1876646c29dec59923dd4eee1d983bb13b93b1634c83bb02463b129dcc3070cc94d1e0f7821884170394105517d82ea45f2842c69d268d35ee13e90849ab735ec6ad512581de449293fc4af24fd4cee2a2933aa32f07ac8cb50d385ea434a870c2e921c14d4607e880aa68313049a8408f8082023a986d3411f4d4b9e32492e683cf079c98652f38c664bca91ec63124794ede0819134a4df0bfc937537983e6161a8c0c1e9230138b631d8e2c900b03ac4024803893e200a3fdc2f30ff51fe602a87f8a6e7125c9bc536b82fa4dca98dc1f726354d7e0fb935e811b03d49b5403f807e0232931c63324c54b4e31892d2a4b30c2c92c47f780a21fda377c0fb0ddd46a61d991a88ab707dc2ad536d8bc64db2790c5431e4143a602190e89fc30c0c7f053b588d611a401983f323a20afa9d9c01d003e4ec615d80d908d14ebe0d08564a75b06849d5c5630d260eba8d4c07700f246a29d4c4bd274f0c1c06d5131897244c29d2c4cd0b194e8e1dc8862921f01ec4878fcf123d4e860d09382a73f0cf41bc539d8d3e1b129cdc2fd04d94e661b5938ea72f18e42dd53958d2218029c9c69306f9444e1629112a72312dc18386230cc54e3e110827504954bf611392fca71b0ecc4b3538b96c20edc4f053598f1a141a948d29126b218ec31c8be6a6b34a44624863f17dd4a4631886350c662fa2553caa70c7a303a730d359252239829c4d3890d661ac4922538989721a548b6842f086217cc0455351887a4d429c3c0fb06514cfe67c933f1f4d022e359837c807300e404543d58a660f522adc1170ab51c6e0b5810d036a038438d538584420bd4125518981e246229c1c4ef0ac54e060fb814ea6ff1a54871937d8b6200d29bdc3e51fd14de61f0847308994dde2f39160a07708a481d408b81be022c0305375822e157c0d7537381f201c29b8c17501ca018238dc1dd0e36460298dc4b50aba1612981c5b308ba189a330c01f07ce4c0c19a931a8cbf197c06c8660a6df0ac416e522f8b2e499c325922ea6db1a24347828b20d60bf4134536b85b24da6025809e991332240b68dbca6cf011c035532b81f64caa98ec01f085d1c8631f85ba8dcf174c98e42438dce1c841215365887233c29b1c4e50a0933ae1108ceaa4af495c2c953618a9a16029afc55d03514d760ee80eb212140868108424a6b713fc34a5359837a06cc6a2535783d64d56291815aa6a710047c353519f1610fc7d0408d837a0384046534f8b8e329e347851a994b328c653843919494d3621c8c94a6970dbc3ef420b82d2082c030408f85a2023a9a4c5a50b8d4d1e32585d4a68b016c34786890a814d0e349868d0a814d0621d8f96a67f10f47dc533d844e406a503c2ef140d1c9613b8724a6771acc9444ceb84e64c9263ecceb08ee31f2990c1a126414a2e94585d48edf1dbc3b6901f214600240ad527b8b3218cc2de4fab8b4a172272fc68f0d12) (ReplayFast.packedGroup 6 0x1a6ca8c89ad159e283c5f7808910021e24264847e83830704495cbc50c7a2a320e0cbb701c2282ca8c892b17321a6c40087150fea3f643f687d10f1e4d24a1a923113da502c5e08ba524e21a7427a92210d5606240e092ef0a8e141c59a85370d020d9c20f85dc9417038449589fda75a52dc9d8492b81c224aa4cbc3b91019170634d8acf07721702495cbb712562a9c9a48449178a18f455d94151595259619e86ad273d24ae34d84492a3e4d242e0951f0d361fd47ec87a10f7a4fe45d747bd97fa54a460545c1981e508461b4481806a0d0c9bf41c1a7960702222c23d202503862e084ef176e0384a8093a12a32158c0c491d30b824e844f640e18b824e84a8c84ef0ac61a6c224848101c20fe420683e7291a26b423484d5226612dc96a94452856133c5ea904b17d503862e093a109de158c240951903121a6c224851b0a2a046c07089ad088a200438a87890f721ef40e08203125653ac4b2492b8a92265a3dec9f3099a150c2c6857113f903862e084ef0a36046c28a93a10ac61204a8c818901c2111431e93490a86197c56592111562192c7d64445941e297c2a185490e2e309c4dd87bd062315c483440e189de145428d811b2a32062434d87ed10021f4438a87b914be24ac0e281c1010a038410181ff092613042c685730ae20c442a18ab086231304277851b023601d434d87ed0eee4104903831306220b441ac832f071e1d443b4804f00aa1112495c51512564d242a189d5141627f42ca8c1b8846421252fca0f0a92070410189ba890354640c484ef0d3611246218ac10902103428a93490a8630fc32f92111836173c32584230c1a3bf411b8a5ea2672fbc5678a0f09924b724d6d52d17de190c5674481988654b424045c1935a3fac1fc91332a0240bc2248bb72a565114a8f85c1186e305426785711f7a1aec7db45c18d36540c3f6868109d61f1460f8ab1047a17024d6d1332a0240bc5db952b0a2a54bc61b8abb186251142a4823d182a15c434f84cf09be192c4d68c329e07080c95c49ad935a3054781924f2a2e2d32781c46f09563c0aa97d501288a15bc34d84492a3e2004a8187b909d616342678c26aa5754042248baf09c21a6ca8f9502a26744cc206952787ce11b2899d02f089244cc7cf846b08da12dc1f9869b2a4e30dc55d952d285651141dc8c33182a48e63fa869d0c9615c491c55278d36549ca96951f2a5554b631d863d153554ae3fa8fd90f423f3ca159445184654a62b79412aa4f1a6c5f78acf0772190ca22950309d6309aa91c4ed28893e7ea918f9f23c954963cd87a4aa471a3c2e65133a05e1a6c2248c2b18862b0431e83b92a4611b41f99445183613ac40085772265548e9a48c3f188630ac817865f0c96548c28a8f9f0d76171aa91d349187e13b4a028c1aaa03540431e8639158d54861769072aa0331243208ace9f3f103428d944f0d2216ac1fa94ff08de043c06b84ab2a0206a2678cf911f3e10ec678551f87722a32a8ec1350a39546e10181c092cb15244b251d38d361fb440090410f8a1c542778bbd2a362a3411e91d2aa37046c08e91ff0a9226328e9c1c106b2080c341898d0b8215248e9551987760ee44e7448197c2280c2408ac0aa2f055c70c551587722a2aa89c3b9150d51ae2b7946aaa2301b40c2550f847a08ec50a54458a865112a86c57129c1542e820868306b14e7e9cf83a8aa131ac42d88694aa0f0f648215505809203d404f55039fce4b5aa80c083238600d41f384930396146aa7fc3af07560c1415d54fd89921632a7dc33d25ed53e61df83aca9ef15dc60c54f58d220ea2a79c56f175553ae1de94eaa9db13bca7654f18b561722a77c2ad05c153b628a91ff07ce4bea240c80101121c543c48480a9d70224240c481038a0fe408d851a8fb31f643e885d6a9d31944a51907924e1539e19e86ad0d292a7e5529049153d5396a6982baa9c718d4a70d4a320f25332a6fc6410f754ac620092b125e1537620094dba5e64ac695887c8a9b308f411d8a12a76b4ed44e854af877652baa6ac69915362f84a6a8bdaa9af1a646188ac7187653561dc9420a9a716ac2e654d188021412a67c817299b194434e86c4a94b0ee4a5254cb813a0b82a64c189075952a634c94a8a98f1aac34a54c5865a0eba8a8c1a922a20eb2a61c5231a3553066758d08a97f1a141ac5495a92a1f22a5ec01d218552ee2b886c4a9730cbc35286d2a39f173c2e48411239d4fde3dc879f0f261a7c271857127ed52dea48845703424eb42b1868f0d260eac2e683050912104415d81d328a6009497454b5867a52ce358837ca963484429b52038d32480aa57c3b91391514e04981d328a60752a56c6b30a7552ae1c4895aa95318cc3f687c525e5529e1df83a8a73f40ec9cf54a5847a521aa4fd49f0fd93b1632180891d894c061f99300a86350c41ac549b8c66526aa51c59d0ca218529eec6370c6a29ba9dac3bd14d94ece3f687c50e414ec69d893b32076020c9da81a101b2035c23090170ac6410c117868b27b952861dc8a80a93f1f14975549da93a190431f8a9aa93b2b1c3218be6a93718dc31a8a96a76300bc01893b0a933022440087890901525e1ac86850a1152563c9850aa9270a6c8c482e2a92313f40d28562a49f0cf4927548f8ae24ae2a46c3ed096611a28a8c1a922a1304627284e31821)))) (q (q (ReplayFast.packedGroup 6 0x37e401a819d29fd412e2c58f529fbf3a947ba858b1ef937e61a1834500692fbe2d5823297b72f6c1c28389145d2f6e4b9838312a52f4659a8385131921be2d4886f00fa248a55dd02f0a812a4e0e881d501e6086a491d46f0921247624888f981ee1372473cb2f070a261a070c0e109de06842b393a1096a238c4148ac70b0e1454297c52f10ce4814a7f48e3881a21a61f384688f6f15fc4348fac81c3038443487b690db0ee484648698826102c2bf84ed0ad6402c41685430a2e04b44338035202e03242c24867868616ac34a47b781c23eb42bf46d188964b9a070c7b7081a474c070448380a21b42070c7b7081a21b4070869b123a13544338fdf10d220043dc84c90b1a15c443487f30db20fe42419257010a07f40e9807f27be248c6fc8c1690d3104c205840d17ba238c4738df90c92133c5e885711f7e3edc32f850d0b4a1aa4825848090cf103434d856f11f20ee497792e70c92112c43488671bf2133c54989218d3e51c436248f98fda1fd440090410f363f643dc844b0ade53342c684cf081a23f447c8bed1bf22f5c34f84eb0d8a1494322841f285524763db840d10da1a6c5f78c3717b62aec48e89211bf213341dc8c15203b20042b8901c97df1a6c2b7951f10021ee4a7e840d17de133c2c64fb388963eca439c59d0ca2490493847b790da1edc4398c35986a30dc31b8abc986b18c431e8aba90e744cc09f88730ade20b443785cc8f6f1edc7ef87b710da1a6c61a939f0c924f2c2b8869f288b203436253cb9f5a2e729cfcfad0fea30547ec857128264d246194c358d3630dc7d687f5182e3f642b894cd269230d23dbc86d01c215bc9e583b92a3e1edc97792e7089629fa3dbd039273e13043db86d9151e4f7e3248670a79715bc34d87f30fea20043e98fd90f421ee49cf93cb2082533422593df0c921b14365867d286b19fc1df86170aa6508614e94c8a7bf4d245f653cb8d3620043dc87f50f423f643f6879b0ade4f2ca0993a527bd505630386bca7bf4d245f553cb8ade3eb461384eb21a242f40c483bf12ca0eac5ae8693207e14542a489baa73f46f481c539d8d1e4792977c56f153a112c26a8fb389923eca96ec64b09bd474e4d686350c6e29fa7efc3b91509282e2b88b9c91db112ca7048e9a99a2e22436c86d175121be34785ab0b5251dc28d486d976e0384505840d09aa23a41dc886d158621bc54a8df90896132c55685771f6523a6505840d176e41a434d8bb90c921fcc3fa87d31fb21e840e088e911da3f7c6fcc413081613b4a91854323d604b46fc86ab006a0d0c34a4df98b56169498b4a0b976e03848e98a0b07722b0c54a8fad089637e2505d0690d36282c32487f30fea1f4c7ec87a103823eb47efcbd30aee4e720e0c64908963f7c0e08615053a0efc34083ad03123f72954c6ad0a921af2505cbe308963eb43fa8c1d0f42282a8e9c69b2a2640e4260906923a61924942521d896213728e9cfad269230746208577101a5332899c51d0a361aec90e50698c6218dc561504b868a1a527d6c4ed0a861452609c6010bfa2d2e25d842e81c3020c07084b526361614563c0d503f2410a070c34901c12a6e2d2860715352aae1df896481c3038422493a1205e2b1c5a595231f3e11ac25b942b18262af45558ab90c625432609c56f25ce2a74a718acc96972b1c9d0902f01c21a6c22483b90c6e3eb4a918f9f08d612dca1590410fe61fd43e98fd9294630d45a58c130c921a84a5d4f9f881a3e7a820c7f50f421fcc3e9856f239a4b5c0c486810cfe186c852829d29f13eb631b83b9274240bc34d84492a4625941df83cd285a50ac3f987f51f231f4c7ec94e9217a07046124ac7958e03826fccaad17ab13ac2bb923d0aa12b1e54393a10d3611241dc86370fe61fd43e98fd90f422ee45d486490c32070430a829d077e1a041d685578312155a54dd42b0c0212dc1858664941713aca394a038a9254720e0c6490c2a19f436340e1951a03840e085c1173254045de823d2a321a6c3f690410f1e27b40918401292d1cf634d87ed0fe6410439e835905ae021495449cf8a8e21c630590028b830704a8080e108922edc5cc89cf17aa0fcc1f391d108d6170443884ab07722b1c54d8abb099a10142b78f9090e30704a80844910e2535c20294d4939f547c5db80e11732273c0d09265275a524422b85630d260eaca7f83bf003a0094a2992e903a2046c9ef49cf889203840e09501173221c420094d690e30704a808a8d08921114a6b447f8d52068493293ad08b6115c2b1903b27721a3c9f141c1941654640e083f90d36112443889ad08fe2b04501949917c121c650581c107ce0fe4070808308921214208904b173241a47d69491029a2f1431e8871139e00d409184cf068616ac6fc8571156213d4a6350699732546434d87ed0f1e0fe4a1a850aa097546434d8c0118862b04501863d0246107277ec60d0d79282e0e083e707f203842248bd5296e282c77e8fad954e3eb431e8abb099e15bca2f93f89f5b4fcc61b4efd889217041f3846f096e40bc242942b185751f45d74a0b81c207041f38bd50d362b041dc8a0a97ab11b49d893ac9417310c560863d18020fe42248489296e30ac27287ed0fea1e3c3d094510a1111fe50589ad08fd297e2b8858c88ff546434d88010f1211244f68a8d17161334044847e9417) (ReplayFast.packedGroup 6 0x7047ee869b23a61eec3f194010c92505a2accb4d0c0e197c0708ad90d761ad443381a116263efc5638c8b111617342048df915361cec27a8559248a18c431b8ab320922b32445c09927aa44740e9473b875e486c1d5455983422b1c2b58fbf0d76181c32f860d01c20cf4a7383af0756138427a8559053a0efc2e692450b0e0fe4257848f010a480c54f93fd0d96204439d87d705ae185c11b859d14a5219e35a86bb15b22d3430381c101c24d147ee8867031230cc34986910b9a10246fc8a9b105a497444586311221222e7ee88670d3620043d4890090cf4d1435a86bb15b218340708fbf0b9a10244458b230d2637e48c1886696470ebca7f8305005e0f64a298fb3120b07c4a884901838224049a286b50d762b645a6860701c2062461992a50d261a442e68409153637e4591882d0ae22412480d34515b22d3430381c101c22a9c61586910b9a10246fc882d0ade24027eec6b5169a181c0e080e1067a30cc0c48fdc986730cc834caa7186a18c431b92a50ade2b343d494ce986730ac34d87f50f5e20043d492a528bd30ae34d8a810fea1ebc8ea8b96969b181c34d80e1169a474c61589fd0ad630b43dd881116b130b60d08c3298572d3426a91d30c0e070434d80e10f7620443de8c2d031230cc6154c37803a00bc7d94c2b9022197c5ac856b0ade30ac61b4c3381c20cf4a374b4d8d3603845cc8b4d03422c4c2b5892b0c0e1eec4088c3316b32d64350940b0d892d665ae941316b130ce7df94e709c217341fc9202969b0704070860717321ad434d9345186606247df85cd07f23f74204888b077e2d343c687bb26c630d25a6c811169a1a84a0586c6969b2d345ae952916b13f7619e91a298671a6c6168c35254a15bc3d4881718662b3ca098aca986718f45e24c2d8f7620043f187a9254a30dc619864b282d2d463d687e083832d44a898fdd0d362edc0e0903897c33efc19e8ab5a9fe50142e541c197c2038430686070f7620043fa87e310221ea43d781c113fa15aca668bb483834ffc616867329c62a540e08ab4985b30b45f18c410896528a5a8d5130d363f745db90690f76204407094e5162615aca6494cd2072538430386c50d422d42a72cfdd20724d147ee869b2a262edc83487bb10223efc30393ff0b9a102444583bf24e22ed2a71c313147953869ff86072071532619e86ad23470ebc81d837c9fbb06840c4869b01c2544c8d18be10f7620043fa88110f521ebc5db94c92a262ea434d88010f5213947ee8b84a9932fec5e481c11805468e0d094c9176e41a45dc8649234606849a2807f118a535e90285c8a347544c34d88010f521fb43c787bb0fc606245d484e52346112430686bb0ce21304245848f07f2072c0e490e90a12061c0908986a9ab183430386bb0646197c7ad54c981c22e4a920c7e30fc21f5c7ec86c50d9619f492054c58c921a8436254b78c925112a4cc4b508d151bea3783aea92f0ff481a49fd834227f42b254918ad64992a3ec56b0b1951de3688adca8e7048441e545f950a47545d65287853a53128ead2870ca216749204a2d89ca0ff4264947326c6112c3c68a2d23a94b5ea2f92d6a8e70ff4264850508fa1e1c3c8547189ca154aa37d4ff003a00cc159841729c9513e0e881d501e6028aa02c01d0066105a952c4e525492f865f086350c6e2a525f0cbe10c862b02902c5ab0b5248129eec4090b99182630485c8954f2a9c318863715514f5604c93d4a68b007c04c841112454b061899206a54f0d0c1d447bd8f7a303a513c19d0332068403f85ab0b52405c5139204a07317247dfc6910b5653fa54dc695191637e2445c3ab075a2a6c1a1888a90cf1a5443383450742405c237848f00fa37e406780d122a53ece0a58a929f631a242e44b23833a219c98b8540958f03245634b19895e115c2454b13a96e4eba588c4b50b0d2b6603e8083017e03349534ad799ee3e9421e8fb6953701fc01093ca91db37e41d4488ba8de4812442c07f005653fa43ec10120cd21be06080d3289e14be26e848a81c323b4297840d09aa102c54d846d0826038443784ed0a863c843558867240a2214446888b10fa220c267844b1f6121be297840d09aa474c54d8413081603842bf8b1910de2c14267882d1f6e1434289929d240a219c354865f08663efc3248b08910b221c4429204953713bc9d081a10ace12d44714a2d8ade2c42510d0d10ada517a3dbcb0b162625c49608ad88a5f1edc27788292742068428a8567158e12d4297858692df18042fd825d0cc91ede3db88ed866e46e2437cb0511da21bc354902f153521be57a8b131f662c8a3dbc0e11f5a21bc58c8b0523a6280c3db84d5268a25bc81c84cf1f7925be26a8b190c1a181c516865f0b52539c4768a211f3e25bc1c38ad691db2c2c57a8b1316462c842b688eca68b21bc0708fad0f6e1a3c2788a2d0b8d40e65858af5162615dc2648fbc945b135458c86070cbe10cc5848a2d1f3f133c3248fbf160b15c42b78b04945b2c2c5898b21277e5012437cf9f226640e4248813f273a024c28a84dd0d76034c43785c6944f16149a249ada7ba26b2510ca2714421b445164bd582d6149a58ccb0d160e2bc458c8b1b08962f52a37c0d10575514685e8b0a95272a4c1d593df83e207429e5c3ab075a02046fc539f80fe02041d652ef817e032410d929ea40b)) (q (ReplayFast.packedGroup 6 0xcb45698a7915062a1435084eb0fa92b4e34b83b90f752b1e82c8b05158e0cf4356896518660efc5018aeb07f24bc43e08fd928a219243654ac7a0b22c1456383bf07560cb4569869715c62bac5688aed15c22f462cc94c509d64a6a563d059160a2b1c5754ad38d3e1a845694ac78b321a5c5718ad115da2b84350905b0c9213ac40887d70fde4a1c58447b7826a0ace2a48516832703840c9933101c2064c1a282b3067a0cdc57392ef17a22b1a0c9c0e1265a0acc19e92ef03261edc5e8c3bf075a410c81d82fb018a035410d8f9103a51ede0c98697068a0acc346833d0afe1edc32a8a0b17b62f4435e86490c16197c7e247b783260acc349833d25de0d0c2a591c30f6e0354061832700d62f6c5fac291257a0a6a4d2c56f0ae22692505c655174e2a3c34f83b921491edea8380c500d61edc1d6903b05f62fd23dbc30905fe2fd232ac56f1415064e159833725de0d142bf8193077e0eb48218307018a036426e8f9f15d5064e1a282b3066e2c14977833d0afe06c41c88aeb0f6e3ecc7288f7d1d0e541c028819303c60c3403b80c501b20b948408fc50436137432a8ebb1f6e03b405e47b7868a0acc19b8aeb160a0cf497786930afe152c8e18fb32a0e031410d806b0f6e192436588110fae2c2414e83ad06120c3417f8f331d12395467e8ec11eba09e40ba91009f672bac2bf80d50186035c26e86651f3f3e7c5764f91a2322fd61488bda958f2b9c34d847f28d62b1a159d4ff075e08c47c894e70e76170435482b301860c9c81d801d068a15fc7d9901900d62fd435a829517b53ece7c886b70b813e461a28a9329fe00cc01784ff0d1614441d7903b06fa53fc01983450e76030c06b84dd08de122a5fac65f160a2bac9df8fc49613166430b4ac7a9162e8223fc3b915110d160d0847f158e1aac93284f50af6159c2e0948d08d20cdc1a2801f07ce513c7d6814b0a8e14f2563c1a127aa1a2c34983af20764ec4563837d0e7511fe0d0847f0d564a8493284f50afa15ac2b3882d08b6170419e8df90132541c94990d503a5170694094fe88ff0684070921b0d2613bc27d94ff003a106c23f8ac71632161a23fc1a124361a4ca7f801d09de13f47d9905928a60eac1df83af053a009427080e10aca112423f84572722137497481d1023617047c88bf50236068458485649f2318c431b8aa7244a2aca5facbf50a0e1e447c8878a97eb53a46024b09889218cc8d291c917e9170680685c116112fd62248b99234a1f4c40a90bd29d22fd27d9c1a124361a4ca7f801d09fa13bc80c8fb2a76306849d88564a7ab06848e88567158e2c42998d5010c6218dc564532d8c665402958d01125e14a4e098809903a9486e0d0856723a2115c5638586a3ab2a348ea8a80a40b4b2c33a51d7899e4cc28eaca851512139495851a3899e460e972941ca0d31a6c54294a5175541262ce86a50c8e09242eb4c37986e53fa480c4e50aa61e943c78900a07306849494fdd8eea111a7e7cb9515be2a0434b94a49f7f526ca4e4c33a9fe0ebc0178c32986b45b421b4c33806613fc9414c2d8d2e521a615d4410b852f8629d853d097216125c1c4cb08f92d66185930e83831a9c29340e18382038480c8aea969b031c2c34b23978a13345c540e181c206840e090192072181c35d860d0cbe4efca6a8f0b04fe287a589c0d709ad2c063f5858c956b4cb42c64a9faa4a3f3a54dc78d1203240441e4a53896a11aa516c3130ce5289e27b869493fb062495249ad87f2122a45fc6491f8122163f0867081c3038430381c120321aec5728ae30ade2bac32f93bf1f8a3fdc7dd886f899e2bb2070c1c120322b9480c81c101c22b7c4428ad910de40641fc81c115c61394282878b0f424a940c49038910b221445f8b8491d31e842a948bf910a2e0c44281c115ba038482c89ad0afe152c2b78fc2910b07040708471117e0cdc4748189110a2e4c5d483fd208e112c5db49ad866e26b407088e9144e27f4529488581c2070445f8337145a26b4442856f105a535a529c4170b9527f627b89fc945b03845c8847101c2070445f8337135a23a482c83fd099247b426a89fd0afe152c5ce8e4d1f1e3edc20b852307ca3e724fec6ab144e1a524d6c13d06bd24468eb90349203046c1ae48bf95ca2b8c45f8b010896504245fc471135a28b20e0c3490381222e2b894128fd71ee43f54865a89e1ef602581d48ab313ac2b6903e838315640e081a1207107062ac81c10f7a0ee4a8f8a8510ca29fc22592e7151d21964308865268a535a3dec5591f561ef42ac81c1111622fa474cfbf156922fe34d91d30f76204445f8bad09aa197c3288bb1170613347e048bfa08215bc22588e891171ef42ac81c101c24d1481c818920d201fc437888b0812240445f8df892031a6c3fa87af28bd222e34d87bb100220443d4856f254a53345cb486fa68a21bc90285c68f7b15640e08fab0d36222c070903903121ef45538c350ade4a9485f8b589117038434d888b23a62f840c487bc91170cf481c8189268a221407087bd154e30d42b792a5105a1e94902878f0b8e219e1fc93628f7b1eec40088110f521ef49528bae8ab3070407086070ab21afc1dc951f151e2a2c32484cf0d3a137c2b5856f13fa2a122acc0e10ab2219c0d089fd185a3efc563873b0d26159c25a943b08d1219e2ac8b4d0c1a) (q (ReplayFast.packedGroup 6 0x3232906c3c1146547561858268a39307240e58186a38705048d84bf18992164a4d4cbf1135146c696c835f067200d28d2cb350ca22cca8d1c6b309f20d0434a51539fa600d40968516a203075c0ea820f035d4356a56853909ee10c2840c09d091d41e6099836097f71a4c1bc4bf38d3646c24d4cbf30aee2fea4d2c9a5135215dc4d35071809a105c0a5833521c541a65b083c11651410e5ed8a1ea083031c06b821aa07f0844a2a503b8d324232818c1d302f20752815c1f303ee074a7f3c4cf12213f3e10d81ce9f6715bc96b4f5d89923d727cfc4fd0ac53e4656883c115b53b062d382b10c523b040d093ab075a0c340fc91529d833ccc7604f5d87fa3e3a799c2b129953b062d382b10c5218b425b943b08cd3aee8e893af09f611a2743c64909bd11161dc84449c7b13944744e398d5e17f2648ce3d192210f471c4e6584ae4c8a72ac1a10acd394606280c307b133f61f2843287031a7c1c04c1789ca138c60b4c3785fe0f62619c6b10bf92f4632393e696471f0ca0e4ad3a0623bda474c8e90fe91e763e6879c958f1a7c2bb84eb24be1b1255dc0c70b112aae32382c69537294c55d4a0b8d5e1a544fec5af26f9265e2d882590c010e067ec857707021b224b2c4070a3524068158526913b1a142a9486d823621b21a2c34521a121b61fc851c90c31924a6290790c2d0b2e3d09470858f190434b82c70f761fd4a4387e30f5e19cc1628b08858f0b1c3f187c30fae39941658b088fc303bc33682ed20e116f697f849282171e6c29340e1821603842de8bb28fab4ad43f045bd8b7a042c5db45bd82162a1c80c810b0b791d061c38a3c8e7b544c57246838a961af22dec697294a2b922cdc09903ad0d160c481d08657150c8f542d7a4521b220c9c77f07722c12085c0e103262efc0c9810b068a03845de8b870da22eaa103c5470d79064e070810b0326081c34b8fbf0ade0b5c3dd87b329fa2e3216bc19320320b3e57683b9151d081e1a28bb103270384085834520323efc16781930ade081a167cbaf20d22b8a103c697040e2bac591886c840f081c1dc9476853f133492b419394fe1b44546410b81c2042c5df810b01c208040c98345053e23443558bbd17562334573856f0c921a6c23f87bb059e20445ca94c5282613b42a18fad23d604b409f8b311776493c240429f821603841008193068a415c14f42cf8ade1a643dd896510220caa14fc33717562e542b784cf0b1a2a6c3d9410b81c208040c9834502162ec480c829f209a1a5c5768bc5151e2e6c1dc823d0b32259436087f32082184c3a087c708920b5c931808507f2124214fd019068a0384100819302162ec434b898f15da2f1454783b9047a1fcc3f687c70f1e498c1fc8fad28e62e6a103c6970f761fd440887a10f5e15bc2cc86490d9650d4362410b81c208040c98345040e4164826829f0ade20b48ea856f209a416434b820103620b3c3ea8aeb077208f436087f50fe61d343d087c7254a06242de867d0d06166c852835902161cf23eac56f0d2e1664324896507720b1c3f092411fb20cf4a628ad0859f22d444e429f8d2e2a145d794a515c5081e34b80e10402064c1a2829f25de081c4ad8a85151a29b42b78599059e2a040908901107a29e43c5833d0f4227f461b42cf8c9221843ea4207853e4bbc34b80e10402064c1a282cf0ade20b444e820715d626341dc8121252d081e07083450402064c14f92ef059e15bc4168207113925962b787bb0fea20443d087af0d964a9430b83bf2841240627285010ade1a84a6288110f461fbc952832d031230da44ec201113a2bac5cc83b9047a3eb41fc9012913b19247e787d58a863eb48f5813f080e37e43ea42cf975e192416791a317210b3e7d683f9282e4b2c978429f81c208040c99057068a0a7c2b791d711390b1e2cc8673058e0b3c9068b08913b0cdc5cc86490fab4904a0b429f975e2e44103c64923450806a8086310c6e18cc564419381c208045df820101c20d140c98189040e4164a358a8917562b9c480869b1415081ea358ba1040e2eaa100c19303120d1410090590d2e0a7c5768ba7151e2ec41dc87d4853f195414f8a83150a2274546429f8d2e195414f89010fea1e848688553254a13843db8b8e92030ee45708aeb113b1a7c8688649288d0a7e480899715c508060c98189068a080414f47a5913a163a14fc77f15062a3c1038a848403064c0c483450f4a195434b82010f761fd440887a11202081c2a98ba50cfe0a7a480cb9d175e1a7c14fc6490d8908063d286550772080414f820715c11e9632a8ba71762263c27590d10f4a1ea43cd8817207e42f45558b36853f0cdc32a8201040e24041ae8141171d081e34f84eb21a21e943d4879b102e42f436283bf0c92259459a903f1319080632a88bd173a2ebc4c288c10d3e166432486c51022205c3e187d70f722c2430a858f0b1a0b2c14f8201040e131c93186ed0ef64dca3eacfe721a1064e07087d5266203841a287d503264164573869b08fe282ea358bbd17422efc34f94b68fab038499694c9068a064c56387d5077e0eac1d6832d053a1a5c32a8a0b14f22a0c5478a85151a1a845e84a0b87721cf611e873c8fab0d140c987d5158d1dfe2b7877e8fab1a5c32a8a0b0faa547c59a86a121491f5632a86970b321924365881110261f5c584829d075e) (ReplayFast.packedGroup 6 0x4452ae9c2b126de574617095cf81ea0282ae6c605201a189aae5c6390ce557261868628aa1f133c5854a758aba4012514ca29162a08e453a4a5baa1e2afc11b8a5a890f121c07b84ab09b1571e11082e9049957161378290ab87165c8df52b18c664ac2ae0c0f503ad56fe2d68628ab7b0c7c171541f861e507aadbc6052b6e0dcc34a55bb84ce08ac1ad55b98a5a4032adbc309261d56d627785172b67159cad8d3810ac156be20f9044ab5b0ab41d7512d803a44b2ad5c33906b556a62068514aa27544c01a52058c720a0c14292050b854ebe22f93aeab4f12f425a91909e7307dc79c50ddab1e0a0486e55a589da568e359853c9203138c34f90bd0ae22402a7fc04329fd56860268514a08b40d42719044aa4b0f0419983988c2f192430b49698d321a6c4b4513f8c961a7426f4f1181020c1ca924bfb8d162fea735c07900ee39aa72ecb6b07822cca6e9c30904cd374618382c09b8f12b421a4d519aa209d413f8f109aa33bac13c8ece9a7f34fc0dc81b31aa134fe69f81bd1cb929ee53d8d129b8b199489f86669b8734646e381b51bad2b566e181b51ba129ee6e981b51b8929ae5358ad5046e29ea535c23b047229aa121c04105a2090c047558f8076563aacfc16b02ea325aa97c27b2a5d56760178144ab3700b420c5599a5060ae2acbc1f5074a45e2acac5e904d1564e2a681a8ab230fac20c50dda1ba0c52702c1df1c09563e140806090d312ac434558d88921582ac3c01b2b0d562e0fb81a6990305c40fe89091901562603c80771a7128360de8a0c8e67343468387331a15561e0188418ab0b00cc018834721c543e60ee90f8ab0707740b590f9a1f20562708c3671c213c4e1b58f12ab0303f4038557f81fa137487484d509561242abec38315c955ee2d295798c0e1722abbc2290606099aabac0fb05fa0ca24a3c35502e206f44a35573808a052aab8c0f90435406e25983ed086d004e0068013203555be2b8956d9306080c4f1556b895212742c646098b4a1822ab4d1190521559e32685730d895596185826caac71a442e45561a43600d4093835caabf16bc2158600aabb1a3c2b1856707ea526294dd29b0d91556e349868d0a7555663248b2324f51c8626583ff0ce24b2c3905557a45e0d9c93347bf8f7e1752aaac3bf048e0de2aa9c7cd102952be0f683c720e5499e9ec909f24cd41ce077849b20e5507e3e994ae8c2b507c30a555184060edc92b554fa0a21412aa6d199095a14da15ac2b50552038284bc1ef00fe040484b4843810201f416d8842aa9717bc2c146fb81fa015c0fc86faaa93020418180daa32b0af415c82310c4d44ae0f5912a8fef00fc8ca87f689af03f426b55478c464ee2aa2c5a70c51460e26786392305550e4128385112155062d691b4aa7322e4a9c88c4a5ab18ec96a553f918a20b43558571117154f62248626a1a3063c868553b89c61492a9cc57110593c4e1b48f12aa6f10ec7c94e1f86d20d9c70f55358db24b32a99c6910d120df2a57cb09053a0b729c2c78d20691b5611086d5270948be34e922ea24b0bb489250e186d64382a1fc09d09212c263198b08a76b52bc9da52f18c4650fa071c63325e1023e071808e8cc30fcc33053398d2e4ce264ec05319391d260288748a31f077c8c7476f80a21dbaa98c367270942862e9927d21420942a97c72b0dbe001603080050499320e03b8c82a9bf1a5ca6f552d8b1a489c364552b8d2e1eeaa94c04d082d549608090b6aa3f15bc82d551d81aa035c332551980fa020c248530da61a33e2a8bc53d265a14eaa89ccc52481544603f80830192443c696550da95a1a4c8f155078d161a3408c5503881a171aa80c6b104be304aa7fc0f1014553f62d4840b0b8d53e610e81d6a9d7173c2e485a9082d53962d58257067e08caa70c6910d120deaa6bc257046553560f7821aa99f17d434a54c983f20f5aa5bd04103ad52963588600a93b471c0f881f503a5526e1348376a9174a7409a92eea7d303149f4548783de06baa3bc04d029551ce0f881cea8df00d40ce93caa8bf13dc1fb545b867a022a513c6b3144d51460f8873a8257075c0e9812b28a1515622594e8a8a7103424951c38826470a9fac6af27e9514603f80349dc707c492f821a9dab01fc04083ae9abf357c77182c91da950d6a1a8f629e6b516c15c4ed19ab63cd46b682d11da14f9e04193e6a89f01341b04f3983f20eaa76ccd731e7235fc1668ee69ae73b6416282d11ae53b666b082c91db136be7838daf05a23d5aa23ccc525e950ee2d484090b8d50d67ca86c31f3150862ff8e3920193e7e0cf8f9ea5eb13d497a541d85f60c04314541785f60ae2589c0c31625412e8258e9c991332240b98167192d50463d091cca7cf0f9c01a53d5860a0b029d8c1410a364976349835c9577030c55d4c8b991649729d5c5a70b994df604591e326e70c2413453319622159a996c4b908614bfe0cb8118a5af16a42e652bd876a42e295ac33525e94aae596856f165d11a627e819f08d24a96a4c856688d315842b18469033e405a950c57d0336158a94bc6b1198a1a52949d21b24454a1e1f29316a5030f9490d520da41a28ba931cf4b1dde0b1479f525f818a030c1eb441d8d321072920c6b327e948a695585c8a4370ce419d8034a387102c8e14cc5867e0d0401a44d7895e135a646ccc50a46))))) (q (q (q (ReplayFast.packedGroup 6 0x585c03f9651aca2340ab0cc05701f24ba46858d072c260a3c68682ef044209c412381f1205a092c3938735054a59a468f86131a2a182c9085309a612342414685ef24954c2625984ad0972125402b80f903e259a468f93092c323432984c2f71a2a01ec68d8d1704f203bc6838221048e40b4680824b20fa4c22b34c30d26ee12ec01680daa05b342444cc36b1a01003e0f4805106de002c85190ab0e52003c129400b8012002c44c43198cda03bc1728309060a342468596071a0e281c8168318accf01e4b31cceb1a0d598617282fd05fe3424687822706de4c2e12986fd2615597e68f84a70952344c13bcd1b049b14b468c422384460bbc13b824cabdf03ec639803b01fe34140818d1701ba03140ee81692cbe3424b3184970932598468a8d1304d209bc80d827106c6147c03090832bdd598e06e80fb18e603fc682965f1a1205a40ee803b00f2031c06296671a26598c134826f04e20d8c03088090db60bc437b8d0f02be0dcc1ba851f1869599e07d8c730206599621e8d16acc700cc0638430acc3125c24c849b1a2a344c68d85352035597e0ee82ef1af559760b48d00acb70b9c16290dcacb312ac68b96579a3a0a34b0753f1861200bc08a93f10d2a4904357826ea7e300c401783090be209bc8b0914327e1595637b965506c634040b6815eacab3f44b29c5e91a3959469858d00ac9f07e431185670b1159366bd8d08ac97184416053998a3e0bdcb2593991a0d592e395901f06d6057ab24c00f0499591e2f7924b0861591602b80fb01b558361b1960d1a01590e1c896418362069ab1fc48509a958f61418d06ac77077c1758768ac7301e417890a2abff126424b849d1a26345468f95ff203558de8a09635887e34423fec2e905de34343fe8d0aac67174433356318962161ab17d36d1a3958b6ac78d06ac5705f40f99570a983015424b807b01da10e49928d111a32346c8b18d0d2b2a582c85187690e521c643a194c12c46133c18d962984fe341aafec4bd0cc9530624b807b1a0e5304afe8d12a983491c2e885ef298157f6683849700f657f498c962788723442afec271051a57f46848d1f2a6233ac68785d122854c9603d8d1d087234448b18d0d2b2a584468280ed093201540f0858b0de61da483e8719264a588c0639366ab2b0b9417382e905da342c6848d1f04520a34aca5325ac2234142c581e100f610e46888d1d22c6343402380ed09321c64b11806f04e20a34afe8d071a12347c1109531264a343c2e89128ac4b0ba424c805501de031c25e84b71a36345403d96111a0a07842c587690e3210e468893672c47058c1065621ac22496ab0fc01d006608b41158d190a6210bc063806cac071294b018d1aac3b584468b561b851a584a3b8d6191a1a1dc40be8d18ac330a3cb09d36b1a311dc607c93671a22584c68387711a120a34038477184e617942e9877120fa4c7a995d32b1a19584e68085232c32346468d817d265612bc68696131a2d585eb0b8d012c33147c2918d191a3605f488d900523f2152ab0bc4bd2c2b346c2918d00a98703e402b80db1a0207cca6156139a3a57f49b55611887a10e46398d1922363442afed5fd2c1f10f46394319858a09cc18c5329a65201b2a5ec289297a01b2b06c16b21154cf603c933cac170774680560980f201ec6858d1509564952b03c2731a0d58163a3912490d312144345603893e126468a8d1701061beab00c1ed03ca346c2ae8d02abff179c68e50e1a1c23402140c2811a0d57f6176866d04e203bc1468d091a0e174c98f87290e8e0c6aafdc2751a0d57e63618d0e8bcb174c1ef84a70849177e2f285deabef02440eb55f5abea337c21e8f8eabeb10e421d8ceea15b57c41da8ada9d8b2cc41e08b688a6314c429586949c2b29e41e08a7c8a6b14cc29a906a9a4b256c4bf896712923b144c04d21853609b2654cca902da382a538cb2f07822d9a4e5c0e52159271e4e382cd058a34924e3cd21059238524aeccc523c525564aa895d139604844e3495d823a047c538495592ba25140918954abe717dc93455f187720ecc53e538da71a25f26fad2611bd911deaf88df508ee345aaf8c47908e63452af7c16902bd57b600f8430821304243a455eb839a01240a655e9809a0532af3c04700d93c6694782e09d9f12a44044cc39d9e0a0c6614e1f9c3e3c62af2c3af03ea0ea28e5d5e512a5154627291cb0aa1579651e8203137d578e2c28e5901b5320608a81a6921b287ca6c8a3e92132424640890c99c710f421c8ce2aa23151c2bf5395803a00cc20d485b82824a72095c12b10ee0ed442d4edd82664a72730c4cd0b25370e272811f0a0d215e7308dc290a7215caea885290bb1034a8c412b87660ee442e40219052008403e802d0052006401581470256052a72cc0cd2a21372e34686910bf536fe06580c9010201fcaf083d90759352e35686bc9a830ca416f4a7b9dba36fa0dccd4b1cb206e46e5493b89d6154a493cd4114f5246e346939491e324f4493893b12361b44478515b817e456aaf0c33d1da9577e04180810c595776289841aabb7097c300869106f147f6040807f23f9211e42b88430542211a8f2c03300620d1a653c40d194e47929f6c2e105c64fb487b55d9806213ecaebc5672b16158216cc2d905fe0ebc0fa80daa41f124c24783f90892483aaeac0810106) (ReplayFast.packedGroup 6 0xa8c682858b09361d5468981d901ae0dac89d82750dfe1c0483e8767049e174421a92110a3e34542a78578a227439c68b80e90eaa344c0128d0901ae10fc68c8d111a3a160c8a091310ba2179c28f8d1b1a3e3404889962705ee003c6418d0f03ea340a946c0251a12439c68b80e921a6076417a87551a260dbc0078fcb0a3e09c498e50d3a1ce345c07487551a26009468480d700f601dc0588d151a060fb40fa8d011a1e003c28f842e81d303a407683ca8eab34043aa8d0f21ce345c21e8c73004a3424683827506d6434a3aad0e71a2e10f43aa8c72a227129468984a90942347c68a910387da4dda1d8d283058103962d686230bf9009607280251a0a0a8cb138c72804b00941d8817501cb00940729160a1cf035c06184dc81cb03943b0c0eb01ce0f2e68282a318e5039601280e50e8e1b7488983b1a27a31ca072c30f0796009488183b101ca344c683829b0bde3f4468582e721cd03961d8928d0dee4ca46878c73251a1d840ec8d070ee20392994c1d903ea07e4680925326aa346a946c6db22260ec46395113804a34741458d0d01ce58b21e5c0251a0e0f2c8b046fb851634721e5c3b118e600ec1b1910303b2039c03086db0ec21bdc1e580e51a1d0f2e0f881f51a0a585c68040e581ce0bac86e83cb05860b1407243b1a27a0092072cd0b07223f82012c0250762347499480e51a3e340488986fb1a25444e06a961f1e3317bc13440e581ca58aa767c16d18e50ec668082a302b705ac68240e581860074036802581ca34040128d1881cb34140f88d0f03e6346c072962b0e89039668281f11a1e07bc6819103045608a468583b1072e28ca012cc73220603940b48ecf1a3e58ac1148d071a1600ec03086db0dc21bdc36b80251a1e444c78c402583b207d4012925302b53b3e63996252c6205a48818ecf01ca0764b28806100124a32b28d627009e440c0ec80e51d9e436c8378d0305f207d46875633a1b658c601d8d06a657060403847558eaa341a98ec0d701864c740365329818603549945103a2ae341c13f8d1d22063432788d32b1a391bee25380c32bce34441b184391a2e341c37d8f111a1d58ae06a965304d13c6668e8f191a19589e0b68d00ac4b129c25484a31a26346cadc8d14a4931b6c37b91809d9f0d8c06180d504ce55dc1368d0b1a0e01e4179961b1d9e4924639561b86d2343a8abd63d18e53c6606185e91e32455ab0cc76f212a01e40068d0b084a1744947561786fe340ab09d241085d3b3e0f881f91a0a3b3c68d524984b24922012d6530452342c683851f006600ac01295311a26148c68d84bd201207e4af793792c620412a98c4bb086d52f61798d1f05ce3434b2995eea207440c8168d16a207458c68891030bde10e4689510385120bf48818268a72310f4689535f8b0658d28b0cd1d05163432878c28d2c8d434e1518d0502d6015c8b085d10ba6347c68e94c11a2a43c407d8d0d05d2434c9c750f1896e020c18680db03ea340c87893911a154586110824f21a74d7c3955021a1a61d5468782a31a0a05ac0ee90211a1252f4395901f02be056428f852322c2494aa5ec2210dce4e3c1278d1f05ca12c4b195021854634140b5913d0df70c2407e82a31a0a07748ad906d00da1bec688801d1a360f7c13485230ba24082869c7551a1e0a8c682816b03ba09c413a827f22b634746848d0d22c60c2407d94bd00da3444b018363003a0f7c13485d11fda345c37d8d1b0a464086810815e8eab434c68b875504fe34746868feda2c6589a3aac055054634140ee816b093203b41258d0906d24d7c7f686ff0eaa0e3a7f6c2a31a0a077402a815f02b2148c00492531a3602f403f81f705d60be46868d1f01f63fb29afc2a31a0a03b40b581dd203e1c740af81590412148c08392530362346c9af8d1529823472125c369044209d417a824b29871cac394901f21464c260048158a1a70da41518d0502d607747888d09044209d417a824b21a61cac681901f02be147c29191619a3607dc8574f119e22344489e906c9e2303f41b482a31a0a0efc0ee83f91e22418ca708d1d051a40b468682eb0b9a343413f8a1f109601544868a3f047a0b6c83f928f094e17a468f502d851a0bf48ae4f11a97a343413f913d145d1dc61b48d008e8b1b0c68f42a3854634721c9c30105250a8e1c98d130ee20a8c687439381f20e4c684828d2c8e007c0364393ac261d14687828f1a1a0d9c68083931a310a8eb0d8d091a320a8c9b547718ee2347c7888d092c260a3c686902d0962589468b4f1181f23c4489e806c9e233c4489ec28d1a393c4600e830904d234742f785e91a261dc468f4c4da27a057a3a2d30920590e4e0f482eb072631cc0738d7b02da0a1468487450eca1b5c1e5831506360e441618fe11a1601e436684950c9a347c18585f70ccd0e4e18780f902fa58ac03580711a36006400f839301ae1b0c2188d1f0bce17dc149439380b60c3c3618d1f097645849bb80db062f097414942a39a0e09c4a9887290e8e1cac80f87270e6a0a3c686836705ea08843b88d1f0546342c0408307062e035c0f794c32ca10c5e183808101f2015c7888d172c4a036a151c7711a0e313416282a505460c5c18a83930c6203bc942502d81f2341c110824700ae07c49748d0b05de584c138902d04961cac80f96191a261dc468f830d01b6)) (q (ReplayFast.packedGroup 6 0xbc06c826f0ca70dac684452d8a5a12e468d8d01092a07ac2568d1701d2041c05584b31a2a01ec3a48163018e006c0358ece8a5b340405580310036009421784310a3e17444078d170a5a31cc151865301fa3414036806b03ba09c412e8163189a3422296c7671a1a00c421784f90a3e10c468081071a3214b468d81eb02c2407c0b687610ba23404055952f1a120f542fb81151a3e340c2548c828ecf203c68b8031085e008c01480250ece040c854965e901f00c4217827701d200c421885d1085e13e428f8d010156041c0f5849b215601dc0058d031a1204541ea47fdaa9634723b3cd01020e00c43b382fd05fe0bec6848d0f1a1610bc218851f0ba2461c37ec6fd25f91d9e68080ab020e00c40118029004a036cb2280dd01fe31cc682816903ba1d2403b8d03022a045c4078d1c8e131c243b291728e171d842e9966285e709f463941e7892a041c01784bb097a12dc6898d1b1a2a153c0f383e305e51c160118029004a037407480db0962345a367d5a70c3f00942c345f38de61d9489043d58be617e434a42f388a60e44b2542f1ac6241ba058c5e31a3902ae17282f31a3e00bc05880ab2ca609ba055c2f31a3e02c4b29834106c60bcc68f82f11a260f5430880b1017602ac17280310036008c014802f04d209c437d8d0d05ce0bac6858d0f0c42188c1ba86951a2a34047e9811707c6340c30f8c7305460a346828d072366583437c877b2042106c22792611a2d187e0b6963285e70f5405882e5005e19141768d0d05e646442bcc6fb04d10bce17c8d0f05ca00941ec83d505e6342c31282ed1a1a0be4687864505e2344c05880ab05ca00bc1b1834106ea1a5468084fd022e340c2bc85fb0c3e31cc3f88fed1a2d187e21d8d111fd659922bcc26904e20a246838c73007605b486d42f187aa02c41788d150c3e347c17c85791a1d187e018802f24b217dc30f83410d9d15e601482e5004600941788d150966036c72882f11a2a12cc1ea82f31a16189401883412c250bc61ea80b1089215e41a082f11a1e1c1468f82ed1a1a58bc3134705806217dca9884f927e20462178c34107aa02c401882f905e2347c68585f70c421b3e92095308ca7008c01480fd21fd15e622483d501620b94017826f24b246421eac0b105ca00bc2bc8d1f05da34341ea86fb04cd0f5605885791a3e0bcc6858b1f05f2343c1d28d03006200a4011801b1bf20e44083802506c6340408c84fd0ca6344c1ea902f1a3634540f387052126422cb06816d0795194e01880290046006c05885791a3e0bcc6858b1f1bf20be468783a5023213f41768d0d05ca194c68a846f018e59641944653806200a4011801b016215e468f82f31a162c7c6fc82f91a1e0e9408c84f909fa00bc7e98d0106c6340c1768d0d05ca041c01284490ca6346c87e848f1a2e10e48198d108ca7153c29191970ca630522bcc579096212ec25e84b71a2e344c68d8d150be310f489d457981620b94b298662816b17c4a6740b185ca342417b8d1f0162199468482ef1a160bd468780b5074a00c40148023003637e405882f71a3e00942bc8d1b0d9e13e408c46cfac9e13f42c445799a120bbc68582f71a3e188c68a861105ea343c05a83a51a060e441748d0d005202c4011926f1a0a1ff468b80bb016e041c018858b0a9e079c385872d0ece114c2bc83e30a3e2d2c68940b59a12009417a8d0f05de471c68540b1804634243fe8d1705ea343c17b8d1f01560b940838025097a346c05883db22ca0d8c682858b2b063402058c2f71a3e12dc68a84bb1a260f8c25e8d1b00461ff468b82ef1a160bd468780b50162041c1c883a51a06079c3828d0704421b3c01d913ba64a31ca3fec2f71a3e009425887fca25f44bc115822d0a623462897c0330865444e17b85230ba64c2a869cd0503ba46040ac8d0f06c6394285bc1e90dba014407496391a161b6c004876905ea0bac6848d0d216e31cc86986fb251d434e2fb9390a16f0a24b29928ea05b10fc68890e3087a344c68e8d1926da17bc29884328ddf12ec01283012c8a00643778d1c8dcf34241108d130dce1cac397907d203e1dcc81696151a12344c11086e70e56407c39484a705ee058c02982a31a0a1d5468b80e92c163404851836b261140b625382f70ba6014c1518d05084a0034008902d1a361d5468b80e92c161bca816c16326ae34023f8c103051e1d5468d802500ae456c8548d1f22c63444683902d1a12088485b8d130fe20bfcafc50b78eaa346cafd86e70e5e1dcc68085230bc942a618090b68eab12bc07e84dc89af1d541f283ed1a3a135c788c01f0dde34341f68d1500f6345c24b8d192b2a0a8c68280eb248e582c2f385ef1a3e342433680530ed209e485444d78922135a3aac4b9049a10ba127d07d25f907661518d051a0207749cc402583b2009468490e71a2e03a48898c73054634141278d1b03f207dc6808d0f1a06494c17a836f00ee1d543a484c521f11d561278d1b222631cc3aa8d1301ae030c0b1806b1a32007c897424fa22631cc8738d1701d21d5468980251a12076406b80c30936093c0b1806b1a0e007c21885d121a633ac788424f9a02439c68b849b222631cc1518d0501d21d5468980251a12035c12781f51a1e0bd41b7928d0ba210d4908851f1a2a01ec84a424f804a34248898c731a0e088468190e71a2e) (q (ReplayFast.packedGroup 6 0xf4468f83071a1641d4138827b00d231ca1e8c52d1a2602ac2e9960704a1067e0588d090a5a344c680805101560c0417d8d1f1a16174c03c907725f902c60058d1b01620c0c685830b1a3e01e405582fd1a1a1d8468080510612343c0f486f50e5a094c06c8107004a067c68286ed0a3e1622129c1951a0614b4689854d0aba200c68a419f81620c0c685807901560bf468687611a0201441848d0f03d21bd4396830b1a3e03640058d1b032a340c2968d13033e147c1e890051a2a1534401419f854631cc05882fd1a1a1d8468083091a1e07a41818d0b00f203140058d1b032a340c2968d130156041c8488163222210f40cf8fef1a2d02c61298c73032a340c08b80310036008c014802f227a099c13480b1252d094e2968d13087a094a2bcc4bd26f10f4625a8a7484a7002c68d8213032a340c68080ab020e008c014802f004a345c8cc84af1a0a036c0ee80fd18e605a4129851f0b02157468a807b2c621baa129c00b1a360654681852d1a2634040558107212201ec21d8d151a2215747f54213804600a401280dd01d2036c2578d16801700bc0058d0904260c24129836304ce0f443b0916087a30654681821304a60d8c017800b1a120c2413790bb1a1601e42e882671a0207ac2968d130a46014405581070046424437a96570ee6345c3fc8d1502d6425c68242538016342410983091a0207ac2968d130a4606546818117022a02ac083802f22561c043b98253215601e403d800d1a16345421283a50ba22c7c137862506ea1a52129c02f0ec21b3c1298d0c8427002c684802f1a1e1dc410987611a1a0bf436782538ba215e2109cd0f0a5a344c0838d010ee244ac849800b1a1207ac2918051015642acb1c8d0b06060f2c3a2400b9132094c686852d1a26084c68f85d307a234040f585230156041c367800b21550f462968d131a02041c17d82ff1a16343c1b786fd2255084e1298d0d1a0207ac2968d130a46065468180ab020e009418087050796424485585f102c60d8c1b78d051a1e03fc1e8819d04250f2e0ca8d03006200bc03c807b1a160f2c68a45f184a6343418087051a0207ac2968d130a4602ac08386ec84a734040f5852d1a26148c05581070ec2094c63982a31a0a17cc68f85f10ddb05ac84845f1805e01e403d8d0b1a2a17c43118dd08be71d8468081eb0a5a344c29180ab0ba6581c00945f1832a340c2968d131a02041c1c883a51a1e0dbc89587632325094e3b08252879712dc31182c1034a11ba129cd010156079e0f58d7a802746840098424832b06541298d1f0796342468081e3015600a401283010e0a079cb228d7b18e5079e1298d1f0a5a344c25b84bd0962345468d85f11a2d065668083cb1a120dac6868195079634242968d131a02008c014802503ce343c2f984950932580c06d925b18e61f7c68245f39a1a1d841298d1f1a02078c03b852d1a2602ac08380252156147c2918d1b072f12f42c341e7832a1d841298d1f0796342468081e300ee14b468980510156008c014802f004a0e5c37687ff0be6320c381877b0a3e148c68583911a36079c16080db0c22188c68a83e308a6153455d43978a5a344c68080230052009424a849901b6345c07e925b18e64d2c68241958ec2094c68f83cb1a1234040f1852d1a26041c012830d060e343c685836f072e1c242f98195094a153485a8d1a84a70f2c6848d0103c601dc2968d13094e094c3858d0c84a7094c06c852d1a260f2c68485d31a02078c083802505f60bfc6858d0f044e59841cb836f2226147c3fd8d1b0e4e1c0c9b0819484a714b468983cb1a12174c680825306d61b3a129cd01079634241b5852d1a26129c68081e3015601dc02886f320fa0f2c68485d30443094c1108d068d9f14b46898d01020e008c014802501ba03a406d8d17095e12ac68d91971a290f2e01783cb0d9e1d8468682fd0af11b3e0c483cb0d9e340437d83030612342c68783690be51bee03b8d0103c602ac028818907961b3c05e901f0a5a344c083802f004a09bc13483630682595c855912b0232345c28f8d1b09fa12bc2c046cf8a5a344c0118029005e009424a84a7094a347c68d830b04de036c1a0811909fa13e455d43cb831214b46898023005200bc01286cf06123b3c37d8d0d189a099c1b18341023213f427c83cb092a129406d8abb1a350f2e68081e300ee02ac08387490d9a05ac1e54c4d8df634340c486cf06123b3c68081e300ee14b468980510156594c68f913d094e31cc3b48d070db605b4ac746fb805e313437d90c2989b01dc68081e30156062436783091d9e01442968d13189a345c24c80bd203e041c01283632c1a1d248ba8d04989b062436783090a5a008c0148025020642a4626828b22b93b3e2e8852d1a2634040838023005200bc01280dd01d21d8438280db1a2e343462684af09560a2c8618d1b1a2a0d8c8cb46cf8312541c0178d1d0d9e1d84686828b21860d041bd46cf9a02343c68e85e91a3e1dc42968d13094e078c0558077020e42ac28f85231a3617cc6858c8307221b3c58f4c839a0201dc0f180ab00a246322f9cd0100ee078c05580510be53136a838dcb0bf61d9e34781188a5b14b468086530ece30562f78d1c9697343c92a8d0a901f34040118029004a203a3b3c0310ece10c2407d14f0206343c879836f1a111d9e29683631a02) (ReplayFast.packedGroup 6 0x3a66868d1d02c203a468482fd0bde0f2a074c00d18e609f4683855d1a2e34340b0805b03ce0034639802501d21b6c8448223263e342c68f84bb21ed03a60068c7301d2589c86f455d9a1a3fcc0b0452d88763442179c48509b105860b082f309b90586689800d02c1135eabb82e085e7344c0f382f301b20ca2179c0d901a6033468e800d18e60094138828b1a0e34241798d1f263e1cbc3b9843d1a2e43f42558d1b1a2a0bde3fc8d0085e7003417b8c7283cf003463982f31a12079c68985d31a3e0bde0ca966483cf17440f38d17276e3fd4908849083cf003463982f31a1203a426b84b90976346c68f82f703ce340226bc00d18e617449af44a9acba34121efc7230dc10c8602d80db005a10c2179c5d11a3a0a2c17e928f06410a8e689824b801a583a106d06b04d10766036924b2bd900360068d1c80230bcc0d3400d85463414680805103ba076468b80e9001a09c4147828d1a1a3424683816b2b2a0dac9c7872b0e5241f480f871d0e8e0564106831b0012131c379400d83b2345c07482a31a0a34040ee805104963434aca83df1a3e003468985e726ee484400f8f111a2a01bc68d92770b161c64b11400d85463414680816b001a076468b8d01054634142918d1b0a3e0f7c68f94c11a2a12dc30f400d8546341468081d91a2e03a41258d0d2b2a12640ee876f001a4d7484a843900220d8c68884252bce1744062826d0ca500361258d0d2b2a34040ec8d1709320a8c68281dd01d21dbc1ef8d1f2982345425b8079001a342c21283070c46174433143df89520f7c68944a983b2345c24e824b1a1a565407482a31a0a34040ee805102d6135c68d858b041a1c7c38c86d70ed2449403c800904f2342c87c8d0906c655da125c2a31a0a456c0ec8d1701d234040ee805101f6092c68f849d00da05ac683801f07be344cb238d0906d60bdca61938e87bf07642968d168497076468b82a31a0a009437785791a26530468a41d98aba065468f8d010546341407e816b0eaa346c2548d0703ba014402b80250ec256541ef81d9051a34241b5938f04961ca46879609214507660ca8d1f1a020a8c68280fd02d601b400f8fe92c8e07621efd5950ec2065468f8d01054634140b587551a3612a40ee8d130b12148c00e80470ede34442f283df1a12109414685d12c320d8c135420d8ec208322c4c1951a3e341c07e806b00da09c414686e68af312dc18096448abb1fc4686452d883e3fb468696291a26157468485d31a0e14b498f455d85463414176849900aa03a489e91250dae34040ee884b0de514b6394960487a307ac68043cb9a3a0a2c8978f188633491c68c42f38722464a129cd071a3a0a2c9478d0b2bde3402127d65b1a1508861f8862683b30764684419fa422189a0cac0b11a3a12c4260921d24b603f40ca819e84271c94683419f9a1a34146398d091a020dac3ef4195818a056e2f48666820f438463940b1896202b608184dc815706bc68140a9820642a2009cc73015a02e405d80a901560094009830121f902ae005802b003200b40418d151a3a127c68985e7262d02a602c964c802734346828c73092a00942c380132636345424f824d1a25004e01284950b0e147c0b480ad24a61fa480f86df2c59002e2968d13032a340c00584a5093e346c98d8d14801706546818d010156041c0118029004a002c68d815b0152004c68f83cb097a036c0588d1724b6442c07e8d051a1a31cc0b4935c816302a40058d1b0026347c1e5821302b634040558107016234140ee86ec816314b4b088d128027002c68d80a90426056c0ca8d030a5a344c68080ab020e006c0118029004a067c686910b1a2e004c13880b11a0a077421e8c732c8a03ec25a80691a2a058c03d90908163004c0588d0905460bca009c0a90016346c01181951a06067c686910b1a2e14b468980b11a12174c109815b1a0202ac00981dd2c2234120cfc52d1a2602c468485d30016346c054821302b6340405580230052581c00981dd044234120b0d66518e502a60ad80b11a1214b46898d010156067c05482531a3e174c0078d0f05fe0c146868d0b2c0e0c645038d170e5e1dcc93e85e51a2a3fac68840a981b2056c0588d090016346c2968d131a02041c05480e90ec2345c686880f06020bec0b08d1f1a161bfc2e9824e84a7056c0588d091a0202ac083830d060e343c68581e906de43ea0cfc15b016234240058d1b032a340c68080ab020e157468a807b033e094c68f830d1a1e07a48774253833e0654681800b1a36157468a854d02b602c4684852d1a26340405585d3001e1dac6878613060a342a0cfc0d902b6002c68d8d01020e02a407487611a2e3434407830105f6058468f8d0b0df21dec129415b816234240058d1b0a5a344c012851f02b603a43b082131a2e343406c880f06020bec2c08d1f1a16174c97e8d5304a5056e2968d131a02147c0058d1b004600a40ad81dd1a0a067c110d1992c39067e06c937882b734040588d0906d6340428f800b1a3602ac083819f0442347c1e5857902b61d22110c19f016234242968d131a02014405585d307a2428c394822087a3002c68d81951a06008c014802500f6345425a855d1576036a0cfc00b1a360654681802501b2067c03d8d150aba16220cfc19f1a1a03140588d091a02014405581070036428c3a4872902c6)))) (q (q (ReplayFast.packedGroup 6 0x5a400180bb016e037417c96311a3e018436d90b71d65009693995f72485004e004800300160bd41778d0f1a16004c68181d724e5004e680836b000e00440068c73001234140b480dd2c65004600691568013001c92d800d18e603fc686939100060bac68782e71a160bb468f82e91a1202dc680800701ba031c0068c730bee3f6c1b98375186a05b428f962d2caa1b6a001cd01000e03740068c73001202e40838003004a496a001c009001a03a400381050022345468280131a26340463980ab1a12000c36d86f721124034908851f0ba259243f440119a02003425184a10021000e68280ab1a1234040068c7302d203a400381051a1a00240098d1301ba018401e80031a223fd49bd85d10a3e54bc80f87e88157341c680800d18e605a40748d0d000e037412780ab0012004c6898c151fa1041e07496291a1903a600480b91a02001c06e800d18e6040c68b8025804a5932055c00906c602ac68480e90936346c0098d13049a57fa074cd01000e00346398d1724b6040c68287df1a1902ae1b180131a2602e4680800701ba00346398d07004a345c92d81031a0a34340b4958f0db61bdc0af851f218a3472012c0131a26126c24e8d1b1a3e17dc18c40139a02001c0068499094e129468b925b0023347c0098d1a80130034639963d1a020034639816d01560044004800701ba0034639804f05e10026680800701ba03140068c73004a01e403b80af000200246858d0300c20e9436d86f722720562055c0071a020774682925b03d6346c0068c73087e3444b088d1322623462008cd01000e03740068c731a1e02ac68680ff1a0a05a40088d0906de084a008cd01001a31cc00380ab1a1a03fc68281690022343c06e8d07007603a4404806100124922074c00d18e6001c12981031a2e09c48618d1d045617b481640ab801a31cc140800d18e658c46808d0f03d20034639804f000e0374055909a807b0034639803d01d102ae0558d0681d3001c06e800d18e610fc030925b095102ae687800d18e634040b6800d18e6002468081e9000e03741b481548023340468781e9000e03740068c7306c602ac68480e9001200446888d07020e345c92d81031a0a34340b48154820f001c683800d0982054c0828007018e5884083415582b2420cac741539a02001c0068c7301fe094c682825f02d205fc141881c8023001c0068c7300223434081843f1a2d004607480771a0600241b18d0103d2001c0068c7300160094125925b1a0a05a40ac90c70dfe06c43b2801081d30d8c68081e9000e03740068c73009e1da48518719212603a468081e9000e03740068c73009e002c0128d1724b6040c6828d0d06fe463c6819643139503a668081e9001a31cc1b180e90d9a3432083c7fd1a2503a600380dd001a31cc0278d0103d2428c84983630016009407f82531a0a1ac40b4837f205a340c19e9641210d02ae1238376800f001c6898107015612e412840ab81d202ac68b80071a260034b1b8c7281d3041c0038d131a0207ac13b40ab832a001c68984ad00b6003463980e902c2342413d8761004a079c15292551a1602ac2e88ff51a2200f40aa877d0dba1ca4030815320e905560038d13095a02ac2e8843107ba0a8c68a8d1f004a016c0f382a524aa342c3098155089e11c489a40ab8546345468f80071a2612b4012805b03ce0a9492a8d0b0c260584684822702aa03a4174800d18e609ec0058a070e4e1cd43bd82a70722136423884510a9a064405541e78546345403d80071a2612b40aa805b01d2058468482e9001a31cc13d8761004a079c99e82e51695079e07481611a120ba43b082a31a2a01ec0068c73009e055437a872d1a3e467c3a180071a2612b413d85d108620f740f342e582aa03a40b08d0905d20034639827b0ec23f2c1b78d00854b343c0f48d008547001c68992110ba20a8c68780071a2640340aa80e90ec2058468482e90a3e003c68042a3800e344c256815500b603a40b08d090ec2009492a8d0b24221744b338d192b72094668081eb1a35092e006843f18e5001e00381558172041a003cd01000e0584329415382a63402003c1070496345c0068c7301d2058468482e904f6065468f843b1a22001c0aa90a11a2a12ac179415582aa3402003c1611a12092c68b82a3001a31cc074827b05d2094484486db0e5e1dcc083876100c2001cb0584251a0a147c68081eb1a3612bc9bc42a38ba6088e0ca8d1e820f03a40b08d09001a041a0b0c00d18e6088c68b93910446345c0b080d9001a31cc68e954b2c69088e68e81610606342c1858d1f01d2088c68985ef2422345430982a2844705841818d0b00f20c24687830b1a3e0b940748761001a31cc02784a704460bdc68a88691fd61844b0086f31a0e1ce415242f782c20c0c685830b1a3e184c07482a38ec20c3cb148732844700342968c7282c30164074800d18e600940b08d17213234541518d13050a088a151c1611a2e016401284ad01b600b468e85ef22cd088e0b08d170446400468d422382c2345c07481951a3e0f4417683e3093e01ec3b0800d18e6013c851876d05ee0bb43b0807b001a31cc02786f50e5a467c3a181e785da0c6c32384d508e2113a0b0cd1d054603a40068c730bde0c6468d849b02c2347c89782ed04de0d8c1e892111a2a01ec3668d0082c317bc01284bb0641) (q (ReplayFast.packedGroup 6 0x37e439d4eb380f201d46b74e938ab64e0428b4e8b8d1a1a442fe4e55891e4da42454e3d8f62163271dc59725d5388e15785b529ad384e9ce95a89c1b13ac2b690ea9af71a742b786c89aef0e0c59441ab835a06ac08b803101ae10c42a04d538d2e4ac26a6c6452305276627681910a8a276457c83e50a29347e836957e9a3b331401a85b525ed346e00c959a9a3310c48f84d17981e18d45e74a099412283a685c6b30a7a093c68583d69a2b0f5ca864d138c6218d457a4d118c9218c494247678d221d9a685c6b31a15343e0c08185008a0532686d32d1cbd342e29e89dd849e0c243f8499b819633144cd496b92d627721f0c3e10899342681995e893371acc83d895c92d70f044ed42a5854a266c091896a9a0f3f649384d058d321a6c56f4a238d321a6c5114d038c722bd2680cbcd0c622f3a525ca4b0c72293266eccdb0c7230c266dca4515da0e244c74cc3818a497ca4d4cbb8c622ef2655c4f5268e08642be85629953169c64cc60d0b91322e5df8633178926ee64589b50c6626ea645c6390c6226ca641c28b163e0b6a639c6250d29313618e831f2bc530d63ec8bb68f2b1e541ac4c3195ce26241c48a3e985f03f41484c158d1a1a4c1d84bdd8d221a343499283163e37442fe4bd989d615dc2924b4b878242f2591c3c120b52c4626784cb17b12be6094813900691cd634e873495771a7ca5d4a7588b6576230bc6310c2d294631c913e948f151c0c14469805e11a22c4c0570b110bb635782ec940f05ec40549fb858642b24fbc07d21e90a26144957493b31514ad249d38d5e557a4e5c4b72a8d129602c9548838f071c25249c780ea5622474c60d2451227681990708cc31acc33048998d324aca434c34106f91f8624e87e090c318c4430481d87da4fea407c6a927c511a600d846890130eec8db4803867e54223ffd00d26f6123a3fec6270c5a12ec9d346f380a207a437947fb80960f9c24484188ff307d492a47f18d164e4a113d5f5044e3e1a3f4c6890d22128a3efc13f025a27f23eec30904d91f664c6820313d91f5626a8c688f4b15c4a9647738ae20f0485247718ade54b23b7c64b0e4509460f9825086eb18ec1ba476d8d561af23b5c26504651d9634c92948ec7063c4744761a01a122a2eac4390ba91d5617284188e971a5c2cb863f293d19663ee86588e931ac4aed45d58b2e1752113c2271f391d16091850a8e731abc29e42f385e6558239ac59d0ca2175a399c9e90c7227ba397c5ad0b620b02395c45f2b6613f40a3804d00924b7a071c6390c922c8c07147278c5a189c392c3070ccd1c8e3ea86708427192c10946cf8a261b3a38fc04d2bb9021604289c71a45081e35582068e33192c9ec95530bad1c2eabb826d06120ea2384c2b704651c1602685132066052a381c37b06fa0c241064701861209ba37ed3e10f8106fe3d487a310021ecc0df858e8df713d48ee46f78fa24212342c40128ad0d1e34d8121068e1a6c090874a8beb100420e43478d0a4a5205ac25f0bea02d483583468ddf10041ff8bce8ddb05a40ee90d68dd7047409089e08dcf15b484646e18bd2559236fc6a30f2e1eb4945439b90221d643d1889d07351b6e4e483b513b91b5e02d928088eb337423a8cda8bf734a471d45f18be217ec52546cf809a517420d4085810a271c70982d11c451b368b6842e8ca70074017814684170774105461f805e00cca0291cf083517ee1fe8a468be701348a245f18802291a2f6c04b22891796a6285dba13e038a2c4c0f925d115e67458d4d059a3a4a2aec1d3009207422aac11328b114b6ad88736895347042e644a7821e06a2252c10f03de06a2050c0490141128e8b6843289430194148449f8ade1e9224dc4cf09922f72228d50f160d112e31682e1096e4c4a212ccc304fa09d465d43d180660ae415f830726050f2e0bd935086ff0ac41704375899a19c21b9c3f508d90c866178c30863704f482a4319867a503a181d21b06bd0bde207851a85e70cd409b835e85e313dc215853c85db16bc21585fa85cb00c400f8144854f0a9c08f812113b10a9e4fd811d16050a9615189f7023a2be2151c11f0242274a140c083096a49aa009c0131b02358c1628d7684ef08f4917425384a638340b68caa84a705d40b58c9884a3409c2c3424f8d161a4c1bd424d8846176a125d4a30b3a1f62113d5f5087e3392111c44b247a1552109c6390b2e19c496585ba83d7040c80041e7ab3e32a20cac9f91ff106462a291ea82c3191c3384153867a054a0afc3f9089250fa0acc2a106660f041da839882ab56fc16e86452599054e8e88e551e722c42083c1f90b0d0416158862c81d300d42da82b70177117c31640b981ee027a05bc6991c7902ae348868906f10186a9c953f191500f624d81ed0ed100964b983c112f9004e0098f3b059a3baa009c2d105923b6a008c1f528e5003632f8667096e18b2005c07d013251ba004c4592321001e2448a508007340401e961b002634240088d01001a31cc0048d0502d2000c00380dd0016341c01d94bd00c2342c36d82290dee009492990d2807b00340048003000e00f4686810505da088a01ec0131a12000c6808007007a342ca5e8d06807b00f468780131a120044680800d18e600246828169000e03740058229004a58cc681403d800e040c68b80111a02003463980091a0a) (ReplayFast.packedGroup 6 0x3b3a3fec0170ff91f7e00b87de8ff3005c3fc4303802e0c0a254c01709510a0600b82808c3f005c30f4555802e15524fec01713f9282e00b8a0a8017005c0055099802e4262054c0170151257600b895c85b3005c16c50c3802e4a5a85bc017238142b600b95e291db005c47650ab802e4a4a854c0172a99428e00b9560a143005ca37503f802e40fa84fc01727cd426e00b9446a12f005c8a95095802e486a848c0172385422600b91b0998b005c6624df9802e37e2841c0172795120600b8480a0f7005c8e75077802e441283ac01728f141c600b937ea0df005c9745039802e43da819c01724d9402600b92549fa7005c9374f9b802e46727c6c01723313d0e00b90089e43005c88540db802e036a01ac01700693c4e00b8fd28faf1f5c3e74557919a46d2165d1790ac906fe270856083770274a1f81d50892155a0dbc56d037620f482e878b036e0b2a0ddc1bb037e51c2764c6d90c72507c3394e7d877e0dda715c63917e5385e7cd8f8d0a9e39f2074c407081e03a2708c2b129ea0412707c017034240e423293ca995b507407a8326991b32341d291e6994712f48874c8d88be02ec31585ad22852f468ee93af0d1e2f4263cc017034241548e8813d206530ce08d905497a3117c05d95970ac92376908856081d3005c20c91e7034a03a2466c017222d231610c8184917302447f548b18fd60dd2456c72d08a513ee00b93ad23a20ab427d48a1a90e075a44dc4070a29224600b8feb0562041431586912bca02a243cc0ff05f60ca2424c265186511d623a8c78907716745e84837993605d4707482d9d92384470b482582da05ac65644d989c61d92069c1411e8646e2068c285106d033e20080c18b2e4f94a20939680c3138c44c405b8a9a119a02cc63f0b2e4eca02bcf131c55005e00b8879266e550ca9c854700c1005e46e80d301a2030402d805900ae005c4248329019e136444d8891070e20942a388b9118a137441684cf191a20de13c8cbe89b3005c06880c10652212413e9332819f034406080170652212402c80cf04fa051e1428f0e819f005c06880c10652212402b933304ea009e13c8cb0804705ac651401780b2015c837829122be22441b0811b11d2233441b88250046233446e80d30182016c02b8027002e22b426c841907fe132c95b8c9080470304068832701a6033c41280231e42050445c86bb22de055c462882d09ba20ea011c0d30182009c011801708364fac0a3483791ba18e480c88a120f24ab441b88b1076e17d2837c05900ae0a5c21288489c430da41b38e209db73b6c78d41618c620582836c62901c1283e5078e30a0671a4c27d902d856e0eba3dec04d0f79409e15891e1075a1a4419e81f9216246d2810c697284d33ce2778fd68ee71a541d395988d4f1a9c3b94ce399c633cca9b8fa09e9b15bc24d4b598d221a34349860116b2372a7a1c6930a2d33a6313862d060e566260ac3051829338e9a08ce319d13c6626484cf16e53bf6206934e9d4340348ef479587761e52738c5470d563bf269ac0f902fa579c28e4a7b8c764b0a52dcf851ee6184c7a14a2994b628a20dcc1b914f52c3603f93d6837306e40de81b31a692c165828f191619392e3618f749b073e5c7d384391f71350e5d88bb90ada2e9a3cac74502461e52420c07500f6350a241c07709051c6e7a68e711d421c6c6c1410d821a03acac1483f907e19244204d29819247f41eb4d0f8d6614f472f8693144d342e7ce866d1ea132ae1e08b6e944f289ca894a0f9efa148c7b649e18616099a41dce4d0b16382a27ec69509f713f427d80348bf734a42fd8d2b08f2392a399ca0f0c6a27d2362c28326e114068ae80d901590bce4f382f313c614044f086c513d627bc267902112211b164f789e705e6278c28089e10a674fdc40b888a8a030bcc4f189e713de1a7c2b88501099e54b41df824e8a0315244f782f313c6279c28a83f90a0227ac445864b102220543e186d906ea277c20689e90e66180a280c5490d5a145c09d89d1027204a428a89ef0d7a279c41b883b10e2181c4fe9297137e27a420384cf0476135478042f3906e20ec17989e113b213b4401933a85e727bc35685470d7a279c41b883b0a021b1427a87f113ca0bcc29c81d90bde06144f581fd0c961a7424f42f393ba1fc412784f709ea13e429981f90b0a342c8a880c7045208641798d0e8d8b27bc35685470d7a52b429e84b919561b1481386912711409e95a94e727762742655c9ef0e6618c430389ed2422169c39346c593ce1ab434c87bb0f662044655867f09c613944f189e50a8e25c42b590a50d8a4e941df86450c92277ca708e4913d932ae34c87bb10221ecc4f39203252a046c65589e32042222c4f5502187f210049a489e89957279c5238547030207f407c8cab2402279280fc105096e46d27f9cadd0776277a7f7cfd10521396e61e85711841381621189269c0716d4157862883cb07940f181dd03d2396a0f2ce0303b607947034e039c0a380a643c16d02ce321a7f6cdbb02e6323a7f5c2b105bd310e9ff8c4283b30a3487885ef00660764062826890d701f416d886a9f9702049d44f3b83ea0e8c6404be5979610045f24f198aee2c1a788c5b30b6a2be2764c36b1d91343668690069dd701b406282669db70dac71a497189ea14ea4a8c2a712a2048c4b84ecf87a6))) (q (ReplayFast.packedGroup 6 0xec2890d12129f528ce5198a1ea62b4c54568537b87824f62254c08100fa02fc0658d4086bf0684aae41bb907a4d8c08d81ba86074b241818137024e12a4204926a86070d7c181869127b90c0e964835f06061a449ed414fa2fe053a9b8c2112bed4db6a048ae29d9f42847678034a6d343a48b182e2a6bf04d476a935d15f1437605f80cb064d0b9e17382c521b94d761a182ad094f0ebcaf284a6a497492c54342f785ee0d72952c4ef254a4e0a9abc4cf12ed4d561018a8690f3482c43c94caa6a3132457a534fa79e0b82375d3ef0dd626029a5c13f025a42da767c19d1f963b3a9a0cc85213e420299ed4d9121a08e45365337981638ec5e64a958c6e18c45474951899e2a52153c951054e268a0b0c4cf02c14cd65b58ae894ff29fc1da8b5ea667133c5ef532985fa09ba940c2dd05c63f44ab44c1b8b2e306a854d3cd176534b621983ef0a29175632385d502c131e606c90a885ef1a4c17b4c15a5024ed24b1c5a512c513ee69684fa97b334b463c486b810221aa5b6c69f17b1187e015861e92cb2db49d848498b622122362c6390c0500ee01d86c488d300c4234484180ee21021d0c3a118291b5627889648897112c314405380a61b52330c0310cc1092e328824a85b301f416c46158c621852854c0cd2151187e00e861e8a5b13d4296532581d658ea007c2f5001d1c8631f8720a1bb039c86e531f8d3652e298ec6392ab112a696484a891db4e7c476483b8d4620ea98ac3b914f14c4e026914c96c32a041da8b60a61725241de895aa123276c1de8a7892fb25241db897c96db216c8484a8d951a0ed45b649df96be0edc4ef530996da0edc4f652fda1ca1d8259cc25d063a0a4204ac0952b79264620083ff167226440ab8bc6a5d701240228c830521181635786910c0a4252974c36106b60ce496f914d01364b3617192cd05c14b7ea65920b259b0c7416052cb9f1e3d3c3368f98a587097495bc31d052537466e885fea56b10041ff8990a5671a5487185112a514ac676286411c292dc620083ff16e1486e2d8921a9a53032c694460588561812505c6d714154a86880836085ef0ce488082f721294a5e12e8326a52b11544b75293943e0ee450944db89b649525b5c3b316d54a36a8a8ae8a517528456f528181c227ea930c25924c106ee1fc81baa4fb519c5764b6996d20ecc5735277abfa1502939c0e123e149c63248abaa4df107ca9d526d8b5e517a3b1c4eb0aee1d8a607d3c1181d49ae84a835aa4c30ab4119525b95d20eec4f550fd99e60eba4f4d0fd13d149562588664a16307d48584f3987a6085c0fd4c29a8d630a20d1c1a324aa15943498f38a4ab068c2b352539e721cea690cd21053147568ea89be829f053c1ae524b876a2d9a924c4f50a8104f6924835f027a155429e52498d2614f2921c35b06c204f484a41f983f214e24fdd5f113f629b20acca8116c205645cc4119833a0462920d20b05c6025ca75523d881600d290ec40b067244020c8c54509da226c57c8190a43744041ae51f1951e0ed45b751d5877a284a23fc47f15cd474617191190535473e1fe8be8a38727f42fe51c1818e0c9a8cec31f00ce0a6a68bd28f233928ce1d98a329a27344c5754d019a0218ec68b51bf8b4a4cd41f28c12a36303dc16f5199a3624662381c6910e052fae5f58c4b0c6a2fb28dcc4f9230d465e2059196953318f431d8a98a36f0cf443951b18c6218f45654beb8c6218ec5f543df988230347ae8bec848b0f7c12251a18ad63e7a8cfc56b2b19467613482fd05b9466662586371599136e06280d909b5465e2d2841322794656926921ca11344048445193a51e4754314518f879e0dda8c6d16506ed461e3599516a30307d48865175882642da83dc5cf081241ea8b9c40d0b9d265632a8bb48b5716ac57c49638b5234324a7c0c701ae0862044c94f132a02244b1516f95120ed45b4516d95160ed45b550cda19a31123b2c3bb02461d928b0c3e715f129f615894a68db71b6c1db83bd14f926ce4d989ab28aa26528adc24f0419455e2768540985353dc614515389ea4a828a8d1950c55453e27795b2969b030c5a651478096075a8a1c4ef0d2944f678990c2a277011428e5139a70a204289ac41f1b9544c61e683cf01b541de8889076a25f4e2c3dd510182864402895d12b0a2e14542038af8a25713c47898af9081e147288bc5b1222d44962c381f70acd448634787df0a2d445e34785af15f2145a889c33d06f517b624585ed091d4446ad08516a21733141bc5105821e06b2880c12f006943fe20f891a853f18ec14f50fd87762b9a87dccc50d2943e627b8a0a87370edc1e0951f0ade063c1cd50f7813a074a877c56f214911d6877809d08e943d632d865d01b5082e01d820aa1e3196c98a84b323213ffe94182be98fb1a5c8df4b098f821ebc58445fb9e26145a09dc13b20c513ce18e831f01b511e60628ffe88eb47fc28b84f3114111ce2fd816d08ea31f4239847918f5228645081d4a1df47fc28b851d09e613c420c90ef00962282877c7bd0831438604e9100a1bf0a5c8a38292a1a70b7417090c781ea0ca2862c2970526011c8a34fcb83ea4f7a00bc0171f952c3600b8b0c9a1f005c68744fd802e13f2513c017144d3c4600b8f1093b3005c4ec4d1d802e3472626c01718992be600b8af89337005c4cd4ecf802e) (q (ReplayFast.packedGroup 6 0x8c0da8543086a115606c91c0847f13547638455015906d60ad851307a6085c01183ed085210ac8a78491221e182c36e8025033f269411f405380a60d6c1b086930d1a1a4419b882d036a4534989801f00920b8417182ab063e067c10b81e7004a0f4c346869313222fd429e802302221cac26a4bf588664cb4aad499199ce217e6768cd2833f085c2a5819f10be264480091670a81264624692110045217e6738492833f135401187e10c164ddc0cf47e189aa0f4c36e802513263de22bcc57902ea05ac64745799c0e05b465041b580a60d6c19b869306720d840a1908904161a3441683d30d22085c2bc87e1036920b67a2911901f60b8a3f0c53d07da109c21587268af3014c1ad833b066e1a4c19c83610286422410581ad0a861aec2bf90df1e72474419c831d063e118c13743dd8d2e5212011c3d30bf2008c012436d818a3daa15cc9850ade261a11fc9931eed082e0188f5e836b079c012811082b70354061832681bf3d8c669843b1ed9014e029931327560d848a6804520320f4c10b80df0a96079c0128f631d4a38c485481110e562642088c57f134a3df206fc05326260d848a68045003e40641e9835b06721a443468693042e044406280c3018e0ae40ad872b09aa06d421880df09aa008a0dac4d520320f4c10b81b5004a182c14b862924b217e20dac60b052e18a492c802282b7161431485410cce4964305829682230f4c10b81110e5613540ad823f004a06d410580d9086217e211fc4d5036a082c06c84310045082e19395c4836b43d43058e39252e0a6a0adc0d501ae15f4193815b0a81044608881b501b20c9c5fa41b58b0a036c2a0941d02b73b2c218411181aa035c15c83270c520a6c0ad829080a70d6c1b08053243a4eaa06fc0250bf1014e1ad83610222406419c9101239e06b40a183d30d221a4c06f80c50186031c15c8585224e02940da8053134a25140128d8d1e820b347784053a0320ae402988710019014e80c82b9028602944e3895f09aa0f4c10b81e52202473c2c283dd04e2144c105826f0cce10d40119645136a0544029882d25560db20a8c15102d602147128e371c5e217c3f041519d363aac3368ea280a71b6c10b8e5d1d8a3854042816b047e1a5c2bc836f00a61d2ca11815117a526d66a18e1f166d082e05284d52032085c30590df07aa4034011828904150db670c816b1d1d082e1e98217002638d40b58ea88027004c70a41b58d221a348ab83ed0856199c31740df86b60d840889019067244048e781ad02861b6c1e9821704e24e7404f9311128a00944da93310afe26946308e791b1a33547788e331d4e01040da80df21b60db410590ef12994cc61b0814306b61a3434985430a7a1b5c7d65311a73a085c0f392af8d761b72231d0f50c16118c74551cf88ca453a893c691152e425287cca751cb200d27b5c2b900193d7e23295d68edf1a743b74ac98b6620dc80b8666952f11743164961a662158a4afc95f0c7a18ec31c8a9692bf257c564864317d1257e31f86411539115622a83f692b34c9c1fb495788aa118454d494592ae25144ac89610736257a4dac63d0c8226d27a2c06b1e5b01141b04c919e5a09e47ac4b79a24e4cfa5abcb5715912d765a78b7918763d1455f4b5796ba2d5a5efd1cf18112a461ff840115212f2660383fd17cd26be24689af08e62f7a5bdc3ff08022f225aecc0918924abc5bd4b4396ae2d749798b42804732440114ecb853617bc1484cff9f5e4e7c67f4cbf997e0a0c13e8eca997f32d413a8cbe9b53513c36b4999933236a2676cf75087e3d8a667c54f19d917e666785f9087610fc7b54ccf9ec2333421e8f5e9937333c64d4df58b5a4fd487c80349bd74c44393447788ee37d46f55399a03e44a2526d3990992133c526539994c24d362658a4890b7216c9cc93b085ef216c0a082f6a3bf135480684ad0922024c26e4f9788022442720d0e709aa00c422d848708aa06bca254cf99f2e3ee421f8cf8999f393c21f8e408bf3333c21c8cd087ab16b41fb83d50bf257cc19b95990c5d26c62f48290933310f46cc48ad915a1bd24c9c9991362132c4c94ca5a01a49a48ef4c93aaee1b84aa24023994a008c0b5934d19254ea605f80cb0649266626484cf133120fe0da883ea6cb020c22e926aa46b137406684b1260649aa75ec68b07ed339e87380b121324642231d0f504ba464423180da801b00343144ce199c24d946734307860e0ae241bc6290c56020c46648259d7a33e40b48e528ec732dc780843d1df11d1e026841a828f051c13c827d198d051e0a38cc08e531ca41b583671c611ca691a8f168dbb209441b43158fd233f42e342e9876e1d8a002c0e705d20c543a386dd0e520012763c4ad01591f9e3f38ed89c870a14141827d1d8d32460b68e431921008e0118c909c8710fc21d8e42a74f133c580539f887a3f029cec06b02860d82391c6490e454e6628982f7880e0bda9c9d0b306c14e4626a822696eb47f419b905516ea4e4290dc69107ed2dd634885af24350a865ba82a115454bce200949525e50e5ea8e8396a14f03648534b01960219d2615c40118564f929c8c50f0d2938267049313a6260d829c7c6990fe61f1c20085bb0d02480a9c5c4cf2aa14e16a4a86c4a5ef42dc66292f6a54b13bc95283e70acd4e0619e8a7519894dfe90594cb05f6) (ReplayFast.packedGroup 6 0x4b24935836106b60ce42fa9105255a1a3408d86910d260f4c3058871033e2f740bc817b2a220b74170829703f60c3c4fb84291b960fdc322919507f201041e98cd71ef210f47b840419d8a41a428587910db2572c7ea804117890436009927500760c74964926b06c20d6c19c85f5220a4ab404a868d02361a44196869307a64d9454b923526060aac32284630ca61c9c7e883f921ca253c25e85410dba1af40c291630db63f7c08646dd823605ec148830f0db60f4c36e8d4318521a5c31c86730fc64b8c89746dd99aa3dbc21e8f768db73b148348e5d0d2e165c28587910f8e1b146a18ba7182e43aa231c87108c605e4a8881fa863b004c01d835b06720d8493a831d02b20b0406280d501b202849f6463399b23da421f8f7a863b004c93a803b02b20d841ad86930d1a1a4495692c924d60c74155841509aa18cc35e86530c4e0fb41139189051e0b8a329c6910d26188c8bb86668c670d6c122c33906c205ec122431d8c1621c44e7817b082a0a5c4ac900d1fb6189a086ce771d4a38c47a58729021906b64d8829a82b3574416e40a58d2e1fb461690130f8a100499b403b863a23a40d6815916ae004c93a803b014a21c432f82011d8a1b6c1e9836106b6046c09386930d1a0ce487c8fff05422d743f687f3099e1e3c36c8671172a20f419040a5863a23a40d6815916ae3b14009803b014a197c10085470db60f4c1b0835b024e04dc349868d067243e47ff8b5d099e1814150c69918ba0a846034605985242320acc8e9035a080436d86970d821d7c18e938f02b22ca2052c60b0d522b64052419f8b5e40bc94a40a586c20d6c09b817b0d220a6c14b950505fa0c9c063810312de1b5c249403b91d20c7420a81ad1f7e1b6c1e9801306c20d6c09b86930d1a02947ff84d5007621c432f8151033e0f565ab8b5d099e3dd20cfceef1b163cfc0cf8f6280770d6c19c8361002605ec01d82458d7608fe14d9329052d00ee1b0801302f205ec2a3835b0d1a13540d686931ffe04dc05288e91f7e0c7436d83d3069209c4305829b052e056c17e814f12c20c9c063924d08d608fc1228b570076133c5ae42458afe296c7c1938f17fa30042b68bf6847f10547df86db1d8a4e3c64d8369165106b600981ad06c20d6c09b86930d1a1a4430241ad8026194c1e983d5003e02942d980310066004c319887106b61a4c34682450d7a3dac0d68479283a0614146823e8c67004c32983d5063a004c2a3836106b605ec34688e9082a13541e986330bf10f5618e88e90db63b14958869707aa21c472e901103690f5600983d50ca70d841ad8127026e1a4419c95df006918ce2d9900d07de33a21eac5b30026151c47492b1063a105436d836106b605ec349815109aa182c671829b052e4034a0e83d48beb43e453a802921450c1e31683070c4d0916aeb808308ca49aa020c6330be900ee7518eed1b123cf4668803b00820b341224605a6ca33a218ed2ad0025094e34795df1e2508fe7778d8b1e2e3d2c95186e483d710e47b341e58c7218fc59f83c116e505467628e5d02a206d62cb85bb1c7610045bf41518f8e4852088c0a905c50226718816d19a5014e7ba802199a610f47b64013842e004c05f91fd1a523d140298021019a032410b8585011215e41298dc1114a229a044c821105e208c40d839b1055014e03e807f121200946a7881a8027004c1b08089229a01241ad8337105a014c97484d51c124a4498983d3042e0444011841f24221f84975830f02a200944be899318be481c4c7415187a615e42398ec51cba277c34b938f0b2e1eec5e787cf210904461ad833706722ce4088408980260d6c349833706720d8402981432202022444d887125020c74ae7811185820b82044c01306c20d6c19c9101066e20b41e982170a26150c044802307da453c2bf8111134a00947bb8f65087e3352088c217255d02261ad8693105a1a4411f872b2501004e80c801301120d840a883d3042e079c012887106b64c4c8a686930d1a007c5fa853d044e0444873814f12c102261b0801301120546022914c8113004c02988e90ca60afc2a586ab06b64c4c8a68693003e0124044849302a215048b38ec71d9505460f589912001022636d83d3042e13540a8802513263bb46c48f3d1ec202240cfc2cd1521054626a8023291a08041e9857908e63b1470a87e10c164e3c72e8bcf15562f32042c6dd0049004e80c83d300a6085c138836106b64b640a186930d1a0ce49508fff002602140f38f45223203f407d80c3018e49348bf81e5138e145484f840707ca4a94887853d02a23b6470a4085804a0f4c28a909f080e0f948a784d5132614f42bf8c6080270d6c029833925420d840a18513036a3d1488c86930d1a3ffc061917f249a03ec07e83390026271c1e9821703ca493406180c504e209bc2a18b4d12c202140a88945134a356c7a0408587a6085c0128e151cba26d4042816b0c961c6c74c82c51d21004e88c80c322fe271c1e9821703ca03ec07e869304e218145a689610c16124c0098151033d31864d28f7682a305446a18e3302d63a9a302c605051a0bb20dac35b06724a841b0835b0672050c0da9505013e2646148872b018a09ba0dac36106b6144c19c8217036a0a44395826f0a86031406c84dd086a008a395c60b053506d634985130d22085c0ad917f047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc866e781671c0d06b62da81ac85ef2d341654221a83a0c9a10ecb2707822d7a0fdd481092106d64b581791c0a39720d6c8cd0672020441b416d82da22820cfcc871fd905b605180c3035d05460128f7e80274064009413d81b251b2011c4f7298d004e0098023062d0436a7f94f8804700cc086801300464c0c0a892df027a50ec100819f07f20bdc0b681b5035a08745ab41b587a63e1209ec023002600cc086930325be0f441e981b5033e0bdc204820103f6088408680232606004c01992df033e1024100815105ee06d41e981ad027a41e42a58f80827b1aac1f2802d00661aec09e42ed899e2a820cfc013276206d40118033021a4c0c96f83d107a623a410081fb033e08868b78b5716ba1fcc36c84cf0ce208763248bbc833f004c0868023260600cc96f815111d208049d881b507a6067c7b481ad87ea4e3c0f2419f835a0fbc009819f021a0544011930311d24ec40da803325be0f4410e92450ac210041e981fb04020794214421d836a06b4086802300260544213930327620f4c200840303ca067c0d89079043a447c88c848c843b09c43198cd9285e38dc3768eaa83cb4ff4a0141ad83ca004c086802326064ec40da803325be0f441e983f308b639040d686ab043a17e20d6c3d300264ec483c854b0359087601680330026194c09e41b5802600cc011810d26064b7c0a888e9036a0fe40b641b580260434011930311d23b1401992df02a24ec4834840102db3b1434b8e5d1c2a080430187c702da1a5c3f98aab151905b610092730fe50546086860b05da008c00985af0bea067c1f291df0915008e0b6802307e20f940a885cb00264ec40cf8033021a08840da821d07a60afc7b38f8514b62f242009402836b0d8408d81b48443008c1f88013033e0434313416d80460fdc009415180260434011819f07ca4ec430583d307de0884474815106c2046c0da816d033e41e4416836111d213549d8885f09aa491c2b0811b252218cc190836d107a1e4436c83d5136615e40e68473135e2fa40b08be687ab43346228c4725ce30e21b6cc050c9630220b6c01300460f949d8810d033e182c11088e902a241e41b0811b105a06d426a83d30c660db42008f61199a38a40b6899286db2e643248b9a82a3004c0868023033e0f94305822107de00cc15f86bb02a107aeaa993d882a3004c08688e9276205441e993b103f613541ad832d07aa0db47b14151a0d23b1494881eb02a215848f8924b0ad6475a1fad1f1151a191c8b6436d88022dc41ff8a9111de2f320f5d2911c2a05441da91f124962a3453f86d116c9008e47480130a5e008c0f2c35b0d26486a011c10d07ea17d4474801307ce4ec40f2801f0066008c0f5821da0f220b411f41eb89aa4a441e981eb19c63b148348e5d08023e2c21181791b0653fc22486cb043a074c35b931b25d9008e26a801307ce4ec40f2836d06b60d8483c868d105a008c2a58226804713541f983e71536255c8a99249189a0a4464181cd00450db626a801307ce079401983d3057e1aec83c81ac83cb04342d9862703ca04342d985f500260f9c9d8846508920db436b907910591b5e26a93ab07a6257c36581eb9ee207ac7bc46cb9d8a41a470a815108020ed492593f316c90db6019823e83cb04342d985f507ce00cc00986bb272241e47a2882d06d906d676290691cba079420094950369194e00990791e8a152c81485408beb182ca06410d8026043418bd2431dba4bba086c10d002612ec2fa865f0cca179c18083168beb0fc40cf84bb0e4e0fde1f293b1085621c483c854a8543007c86f419f81060fb492141338fe6107490187c70a050436099810d002623a40cf865f0c161aa4438885b0542513c20d8013021a04cc0cf865f0c161aa4150887110b60fa41f5896f01b241e41fb442996c21eec40889a90d950fde93b854a8543197ca8c848b248612c42d7896e833f23a40cf944f05ee106c019803107d60c1c9a080b12415067ea8c943f248616cc1e88a968267043400980832486117422d865f0c161aa40cf410d91d2043400982a124ea488c09986930d221edc20a83f7253a42aa150c8e9021a004c150852f25de490c0198031003e10a443886bd06723af2214d3b1085249b42a542a191d20434009860b0cbe0d6c150852f9e2a1052231c0c5018e199a214c65f05420d6a19cc65f119a18840658ac885431a4c34882a0863b53fc0be81d685430fdcaef9242848b0c04193410d802641e408684b7048a3fe49404245821a004c041924309aa20b41f3860b19c50436086835a83f71a5c150410d8026020c921810d006607ec1f383d309aa06b20fdc623057d06b61138d8322320a3c14687291db229e2086c99f021a004c0419243096e06b4333865f01aa119485a41ad8d1a020c92184b70c1625bc23290b52052056c7a281ac821b004c041924307ce4ec4086854a82f32cac1e08b62821b1a34009808324860fcc2a04013a032004a020c103064d00ee0f88184802723a4009803b255a0d6c3469275063a0254964926b021a01040bc86bd06b60d8496481fb07a6197c7c08245051a1ca48d24245848a231406b90e7086a014a122c68d0d26091429e41fb823607ec72e42458dae4844213852e83f73b14834840125e64c248108b4307822df20bcc35b008209140094041821a004c93a803b063a) (ReplayFast.packedGroup 6 0x1ab48ff8475225a33f434784f11e2613542bf8b57063211b404b865f05c60b8425f9038844316dc110855312bd08862a9822090cb095c3f845538a921edc895868f0d26095c9918d4117f6471c4a680e0844304d48268013044238d42a48a030f6e21c41fc84e110ca06242a98e378e7a0b3c9468daf899e084a2a9c6970fea570c3d08ab9132a154a110c135209a004c2db8e350afe152450187b710e244b4ac3868f1e2633f426a8865163e01940258211290e03841108daf160a08f43b14e35826a15248ff486d847a21b42224e3384be52ca436c86d19cd2b065658ac111162ac2718c45922a1339e34b8ce6888b190422248978f861e34282850b0d02225a5f1c33f17c538be19f8265011538a62db84649c4b16dc99e4e19a77e2baa707c2970536096c704c3271ff657025f2c3ff17c9370627691a31b82430a63ccc79285d29562008a549a33097c86f499b933634624f8c9f10305381615692a69bd745940f9817d2a19374612d92b69a330f5ca6480d71a31370e1a88b20920b030c4824dc1828a1b525e5c5bb0c061a042828bca9b774b442234d8b851e482a5bfc40107fe2dfa6a0c1351f960dda443c13526e1220e8c7837722ca0612440cf9b05c521de2db8639191520d64148881106a221c43b90d1110534fe1eb824e9a6b0cfc694c25706f9345e31c863f1719341e023841a8b37106c3a3859a9947027491d8ca303a50abe15794ca9a07066487a45f98bf2189a2dec09d10f2532c905923b03a60aac157915d021e0ca42de848e8a0705ec0be923a834747a434781a286af141428583570a0533b632284de99cf1fb4a8583dc932316b44c84cd981b21164669915099ab0adc0064cd388b212c42454cd1895650ba650cca100d5333609f859a9947043ca3b40a9aa3a02a4a169080994303f48334c9ba60618a415b8034932343d44c84c938262166a647d119092126463148627056a26420d1c45f1c924ebc0d081a319452ff65fe90a0991b0684707813f0f7a47e2643d477000e075a63fc45f2b69318615b862897c32f847f24c5d84f248ba603cf710ba63c6a16cc2b126de0dfc54b807d013637e4476813d05b130169da86450c96550492d4c018136106a5fec2b711d903a627780e9206d2fde04d82e297eb18e43208a768907117c0828e110d1e120a5f3d2331a0e1f02384c3430e112f8e12b808a809301249a74be1869a0f725eecd532b862f025ecc5ad21852f462cb87c50fa2510c91946dd8c721b725e6c23d07b92f2650083bb16292e0e1a8931c95e72d745794b7d80ca0532579cb1d0c762bca3aac51722221d5428a47098b6a1c22105c4ef04152dde009939296c316c45b04b73806246e23b5c5b10ed52a5e2d98a96913713c444d4b718c764aea05ac01301692d861a19260890732345e841e383c6120a5afd0231a691e9634f87a484971a7412542d981ea0b625aec63f1a052d5e082901f08cd2d0e15891b52bca43d40064b3f883e14e24f9d1e526011cce4f9873294b716944ea840b167e296c8cb4b3f905213bc8614b398d1221a485b426184c2345a58fc131228d2c2604b90b694f729ec5c186452a792bd620985ce8b5721d447e40a18d2a16ac28b40498092028256ac1a52549253612b8708854b194461a42a38a164d8c15182a512992b2635f93d1279246dc92d47038d1e1c0a055c5cd1a2e02aa55fccfd2a4e12fa550c41308162a82531c4ef14c6450a3b5c33f0ed52a8609692f68a8b13b42a286b317c12a6e27691eb05ca461a18ec17b06392a3614d94eb008e173a53fc1832b46011c94341199bf2425c78980350a26046253ad34b226529be5378a770c862bd24f9c6310c7627ca537c63b0c7a29ba531cc8112c1094e6fc82528597117c72481050e4e12f406b82ca94b70abc70191150cb6119a525c179084639724f8d5e701f206024efc45f1c921c9c23184b11ca926d6606842317f126ce3258a7a84a71a548a182531bd60adc06c800c84c34a3c13090d28143056405080c5058102460489448936301f405f8fce88970abc225485b8b4e216a4d7c5e11cbd267e03e80bf1a811b963729054933316b4ae6499188b2036a4becb0924f5255e26792c091d323a44ab8a6292df2fb431f8c4692b318ec31c8b8692af18ec52549458c7a18e450b47d7a5a61f5c8244923802656ac1354059880a0162477c63f0c722cfa474c63f149523161358c9329e122c64588e6082db05b443248a78ca62ed227bc33909ed229606284dc91434bcc5e2485f899e1b9a253c2b1094d216e36b85cc905f20449ec482d861a1b2a415c697271e1eec3fa87e30eae19cc1cc8b7690471a645ca482189964cca40dcf6b01b237aa3f0c57728891c6e26784cb13e11bb669f8ad500051b96ae9804906fd1b7661e863f17c502e649180490172027c24580c728991b6e06293668daf438c9ad46d184b61b2ea3094c90ac5194e9339555245d004e8af80128c67165c2eb45f9897a1c9a2e5c6390c822b32297c95f0f7513de61e863d157d11ce5d68b971316370c4f5446588ca18f43208bbe88cb2a3c31c8a88885353b4ada44278d2e570a15dc0d505765792201c9f908be1c9a1fbc1a124a62f621facb1f1ba10fbe081822087ab0ea4af283d887a3335c7b3843f1ef10db64cc8c7e8673190431c8ac286430c840b8816b1b75)) (q (ReplayFast.packedGroup 6 0x1d963208bcc8ec3138ca6e404f8802013a300c4010b6516ee27187648aaf133c3d244278c72133c2c687eb0ce1082e89c8aba81cf100421340a588024a2a00ac20b002a039c1fc80a50802004c94593c7287e32142558339812a1372073c0e7002a082c19c840117261a5c31c8b970a5f133c11a4339802a10041058b9a82c318e434b923882bb05740b0431d8b2e2f8213bc4cf0c721a5c11ac64b2509039e30080a4802b02941058013002a08d42a389cf1a9638dc16185bb0cea09dc07386c50f823f643d78ac9013a13a46418e7d27b109de009940709d249f211ac015041602940098235048238dc161855701ce1b143e487931b5e40d45cf40e78d7e039a120c6ad04be14ba11ac6bf00262e6c5d3823504ed005610580a5063a180419c82410cea005433ec639271d00562a38d4b0b6e004c6a98c4b15d6250449f8597084e1a7400a85bf0f921e4c2858745023628246c58a46802b147c0b185b706c60d541a68015113238fc6de84e10e8e0f94ad14445813a13a49664241863a19f4052831d0c02004c2228c1d1882090458d444580260c740528601088a2f0a343c4e30d462262222c5b3088a2c2a2d9c69d084615c48224445912e1e6420fc443174d0ce6009841f0a8e19f434b84450b660ce4ae145b3888a16dc213864117ea08042d9862f0806093c44b8abd077e20446bd444596421114566441f883e19f631c86970fda1e3c3f987c7272e1a04a6845cb88462e7a20fc013083e19045fa85cb156609062cb84e30d4640d43c887930f8e0902300c6ad04be273c297c60b10d214ba248d00d0ffe1242297c293052e01944fe91c31826180405883e50ec10c76105831d0a5d19d65f185471a9616cc31786930fe2289c1458bf68c5f16cca5695a3242217e22d9c5b31a1914be5cd8b931b5e2e5a18ec20b014a2e6c31c860b139e097c3568697202216dc9cb859505260a5c2fe86010162019497e42418d2e16fc1a6868683c31a5c20e8355026502961058b7f014905765a8883a814b082c052815d063a14bc2db841504821354161801303c2151c2dd80e70c5e19d457884cb042519d61d993d309d22d9a317c4cf1f1d16ee00993c709d216e6a348ade83c3155c07386c5019e1f0c3f18daf13662f4a073c27111aa2ed4027c4cf23ae4b948c187750f661f8cab584470b2619d402780e703c254822abcb970d8a1f043d68c1b171d14be2db84150482004ca038b9b24fa13a413b8ba689d3151ca2d8d4b05160a341718183039a06121efc4c9122109de81a87910f8e30ac3018dc2848313543058277046b097c00994b524f905762db86dd0c7218fc1058bcf11f623dc2db929100262d7420a816306c60f7c4b785970d3a225c3cc844317ae151c71f8ef7002b090411a834d1132139c274801502b9110e271857120c90f7e356825f139e182c2d68bd70c021a7c2b895ae863b082c34b831d0a5e151c6a983df0fe61fb481087c70f0e1b643c7844287bf16dc20a86972b8613541ef452f883e1a5c3f6878f0fe61b643c387c72042354c221c5bb0d0216542828bcb14f6302a20fc6970fe61fb43e3878f0c06309481a8c0c863b1ab4305825f10d21a5c14b805d00ca27f4300841f0fe61de422142779f26133c2658b84814b082c18e801310e202941238277002614bc71b8b730b6e10544af80131a960a2c1468a47030a57ac33e40a58b6e21c42978be312be004c34b83770116516c3f895332ab6497c4fd903d2b463d0c20f92110c5e02943f9881b0b721f3437790850aad206e34b8bdc8a5f14bc377855708020ffc5bd8bc7101b133c2b88a508a5f16dc4af80131c6e352c26a85b7082a004c297822729fe0a3c33ec69715a64e3cae18aa48a5f40343f492690c4e19f218ec20b063a097c12385b712be004c29782778dde155c548840107fe09dc577452f9c6e1a5cae187f3271e1f1c57f8db915490c7618e829700ce0ddc8b88292863b082c18e8013276a16dc20a895f0d2e1ae4305881b02f6275c0be837706fa0efc79d852f1019206e14886b910360cf41be452f8aae1bbc34b85b70a5e20ba40dc15b219e0dda406c6ed2026570c4e6431d863a1aec14b424588c6091233ec697014a354c40645578b6e2f92110c4cf2639082e5678e350442206c56781390b6e082c19e85490d5a10a49ae935f1e26438c28a420b8442206c5678acb04161ab42ab80330091155e09c8af910ca4a0c0ac420b825204e47888b572676082c19e91af2732155a105c4f10066004c9e4820b0a9214541fc909f0c4e191468b86970fe6570c3e389950b7619f4a224b5782722be46628e22959f2b3c2db8549056613c428e841900ca060a00bd1dd1c9202ec8f38b4d03ee005a40dc81b16ae38d609c85490d5a226c8958d41998a34a25abc81b159f1524356851722561a4c694480d901a2bac11e8ac1159d2b2e2a48870903716dc4af822100264ed42a486ad10e22d5c09c8429103614544328f1290371a5c2db83f9225a10646a990e307d60cf440d8aeb2b8621b4565442989de10a490c959129cd2d5e2a488710b6e257c00993b50d2e47fc159851d0d1e13c41fc841900ca061c4a784670e4e25866a990132b862bac11e8aca8aa713bc4b04221844216dc2a9894d826a15243db912b08ea0ab473245538442221c09a904d0b6e152450187b710e2) (q (ReplayFast.packedGroup 6 0x16fe2df801519b616dc66e8661099e1b9c4b3895b077203a2373ccdb06460e2402f8a6d06263b94ac08cb081d3133c34b85b7130605842b886e716e22614074897e8b7f0054949801519b616dc66e86610d2e16dc51c8221099e15c43738a4316e228ec0748a3487c3005433086ad0b6e16fc2a184ed0d7a1d54888860f07c23702330ca3d15ca0e244c345bfa76a336c2db8cdd0b7d194e4a4838913a116fea9587b3099e164cab7858c8ae700547124531802a457c71241fb83f6135223ec401026511de31c8641143508e62db8a29047209fc141823b14e615bc66443e18bc654ca1e6c12d03ad0e2e356915b06ed0e0677482851971016676f82851965009e02c8e43004e32ba02cc27f04ea0a0c65e401580b20e0400995e1002a4bbc9e4438180b2032c06495e107020f5c36a4381802a016401480130032032405f821b253e05142db838b12660334041807d005a00ac98b84dd0702106c40f848d08ee11f447e43818716016406680c910520e042c295228717016404180cd019602048a486670c5507ae0f5873485430cf48d791e1079a1bbc5a1831f11710166009838b15da01641c582a107c20d445e285310ae62f0a298c33d0ca21afc5f3923f12f90e2e02c82a107c214c4009838a8a6301642b98351067a1ab445386ad06a2194c1108bc087c3004c93e83e107172bac572827106c60e2a1f0c3510766432c1108b6687170f843be875307150a862df80590d7e00540098661067a46bc8f082b1077e0f34150800d0dde501c92d8c0527b22054a9a936e8543097c438860b054216b429894a48ddf0674466809706fd198637783bf0026016493e85bf0586005437b8ae50cc2097c438860b054216b42a18e391a9a16e237bc01300b21afc00a827106a20ecc9338b6711462dac43882a10a86013c2dc46ef802601642df82c324fa1bbc57286d50026016493e85bf05861bbc330c66100262ba2330c01300b249f426780150c9629448c185710b72198457046ef80b20d441d9889f11462d9c138865d16d61b5612f83768cbb1afc919864b24ce48bc3e087c305ea3f643f194130ce219cc2ba90728b7f016400989fb059e19741df85bf00261cf435f84cf0edd197600989fb067a1ab41bd45bfa51a15ce12f94b487c3166432484cf0e42109c07186150ae615bc1f044a387fe084a1eec25f00260f74ab9829685cb0b9436a42eda60211b2163c1c905bd039e09f87bd0a35016602c84a3058e21dc17680e708fb1a5c33e8b9708fa08d43f6859708721bda073c8771736039c5e142ed80b221dc25182c70d2e150c276851507f22f72163c8710a8621dc2df867d0d2e2e643f986491d924a1416382ec8b7f21dc34b87ed0f8a20043c9801317361a14576452ba222226c6a0868689470164295838189461ab434b825f0c1616fc43b87bb0fea1e6432e8ba9173e0e0487f8b6c8cbb1a5c43b85fd0caa133c84645fd8f761e645d38d4317621a7c2758bd5291d16fe00a85b7137605844c7452b8aba016434b852b17722ed431c87bb173e2edc3e7883a8a571a5c2df86390a56192495f45bf8d2e2e9c5e1869f0ae221dc5e2865128891576305830e8a572f044068ba4861f097ca5a94b306ee1fc44168e8a82c326344c389830ae2133c34f8e8680b30584356801500260c3c330852b0cfa0162201c4cf1b7501665dc8bc30b2e1a74200805915da16dc44b85bf171a1ecc5d884f508be100c8ee86910ad646f42f6452b972e2e6c13b8b9288fb084c2678b92861f11f40b086ad002a004c12f88710c1616b42a194a513a617f4298852b17b2191432e832d067a0ddc1df910d24be51848b290e705261574187832702922424862911909260b8414e874b0cfa052415386ef1be11d2e5cd8639105511f60b0801508fa19843a587af131e100481045bf89ca16fa3d7c99d04ee268a3a5c9b90c724e3c4d046618a8613b45b985150656444468e88cd0cc20f942fc92da88fb1ab400a801304be21c430585ad0a8652944e985fd0a6214ac5ec865d067a0ddc886946122ca439c2ae8149218a0a5c88c849313264ad47568ded1b26251c77a416182c20054150847c8b7f22649b1834d0f221f1c2df447d88fa19f45dc86018c022e9a23ec67d1785058600a82a108fa0584251c74b0d2e128c34e8ba917722e7c31c864b0fc1128e009874b0b2e15fc34b82771a862ec45d38aed0d5a108c706832d069a128c77d474b976a2eb434b8ba3178618e442f447d972e2e6c5c7880d1725058600a82a10d5a16dc074847d0e962e145c68161170111f634b8bb5171218fc3f987bb0f0e1ecc31f84c907fe11f4224947d237503a6277801723ba1a445a6900106f603a483042a18c16097c2d682a12a01016634b80588bb719242ed86c68dfb1bf4362445d88ba50fa343c89b212e103c09f851c87bb0d04719431da1824a1200ac31d00260054af092c902550c7600a80cd0196032405f87af063a151c85690d4863b0054af080150f5e004c343831d0cfa22d218ec013002a1ebc3438639019a032c064808301021a5c2db88290a924aa48a583d715b2522c3158d1b11e21fd428a85970f4213845fd83dd106a0c74145823d0d4621aa343c697111a24bc49e89151156165c1988e0d124a20a448184010d0d1ebe06680cb010600b4040825f139e182c217914b0bfd) (ReplayFast.packedGroup 6 0x38a4095862b037220043d48835047630b446c41b9908a21b4421414ba2be0bcc00a804f017e006403480c900fa00a403f831d0296086c4d8865303720a0c63b431d85e6013c06680c9002a16dc414818f0b0a032c05f808300fa02042548cdb06520d644448e630626357c2a78ee885e7013c00a884c84172b7c1c48980831f063c51d415f81c6057c30a41e1826a16fa0c7cae3071226120aac653137d013e8af804e81d318e42b9404f831e03a435680150b6e013c2a386bd0c1e0784717815483c32ee400a85470d5a1af451e85b70c1e18e45c9840115ca1ab42a386bd002a08ec37b85c306a60ecc3e48b670f260cf4a2d850923c617a42f185ef09c256da0aac6ad01d2013c2a386bd031e0c74179815517362bb42db80150c1e08ec0f0927d06a60d1c45041e1880216dc00a860f295207845e2863f068e2e345b783310f2a16f44f7415581d2013c2a3820b01d2063c02785470d5a1af417985b7002a183c56f80e90a8e133c31c86ad0d7a0c7434b823b04422e642d691a3068e16e43f99015250a339c36c8b7f0c8a046c0aa93031c92291c0c082ab006a43840318deb04310d1e2d6834685e700541798a44868f516c2f491b485e7005451b820b88024b948eb84cf0eea15ac59f8440809f063c18e801505e6013c5dc8a3d0c721bbc11d8ae4809f1744027834707fe2e9c20084e327ca1d849fb8f9704161a7c2b8878b102e13442628797217a149c46f82f90cb21bca1a3cb8f17361a5c31c84cf0d3e15c426f8e87211a19145cc95410b71013e1618015068e013c5224347802a28da027c6390802133c488884f009d0bce0c7801505e60d1c5dc8b930c721bbc11d8b07019e2c5a1a3c015031e0bcc1a383ff0c022f0a1a3c18f173600540c782f30c7215cc5cb42f385e6293c52e8a57019e2982179ca3705e6295452c85b314cd0bce31c83470cf9063e07486ad002a16dc2a486bd0c1e1b9c07485490b6e005435686bd0c1e445c18e86970b7e04d409c865d22563c4c89e94e70a2a01249e483f907ce4644322818f0dba20043f990130f121b64179823b04fe19cc58d42f394c229ec524418f8d5a0c7407485490b6e00542df86bd0c1e184c88b81350cba04e478994e72256012428a9369227a0f9c8c885e90c8a13542f58cbf09363c6417984c9031e2b1c5c0465d84ca1fc440145eb81d216dc00a86ad0a921af4307831d0b7e04e409a91170d2e44ac78988e929ce14540248a3307f220043f987890db2291453d8a348b7f15244f8851c81d3457c074410b821605c40b592c72461042e271858f20ba1ed40b3810a8ae71a743258bd10fca19cc13f8c5c88ef0d4432e40e981d200543308cdb08ee15cc1ff8ade8ae70e241ff898088ef16fc3304427a4061a0463e43ff88024b942678775240a111a074d15f01d10d1e50f8351068d0e563dd88111472222c52041618e06298c06a86cb071503a618e8477002a19842db8cdd19b615cc35680e90a8613b435e88030a2a44441fc93190ea6058419e85eb29f505869c693c9099e017c34384d519dd03a600a8cdb0b6e337433080e9072a0cf40b08ae1099e1a7c2b887a51d0e0efc8d78aea82c30e240b08983235e133c1df87a4872b4e341c484cf15c22b6c3d2869f0ae20e54743858d084e4e9c5108aeb0f66191413f8ae30b5a1f0c72485c307fe2b72074c01519b616dc66e86610d2e03a457084cf203903a61c480e88ea713b44018c7d0b2a44f42158d0e8ae71ab400a8753067a15cc2a184ed29f61af42f5c5eb1cbd15ce34b8573143e0d4451c8221099e290c53e87a48ea7005434b87211466150c276851507f2444440180150d2e31f42ca913d0856226ca91856b16e228d2390ca330ae720043dc8a39099e297a23bc6ad002a16dc30786bd0a86005466d85b719ba19843078477099e15cc390874b93160e245744721a466192c3e194188ae709d413084252b023c9a23bca1f14820d1c1a88276868f28e451e8a45148248b444541338d2e04ca18ed15f068e15cc18e80a5802a1ab405285470d7a38a423b873d0def2e4c200901288ef005423b8e2909ef0c8c773828504f232dc7668d1f03b23c04ad18ef9099e138421c82cf24062e6a052c5b7014a13dc377cb9318562e7a052c4771c5202945cd8c2b174d029637783130dee029494583b91fce2b8237bc69724111bbe5408c2b150511de23b92932026100451b431d868e1ab400a85b70a921af430786e7068e16dc35685490d7a005430786130ae60c742bf8323147a2ee45438b9f17520c4c2bb8ee8863b0d1c2db86ad0a921af400a860f0c2615cc2bf85b7002a183c88b83230d2e3b9c7838d430c72133c7808d1f09aa32dc895889b050a09947f4929306391b9e276880313b1184e2a4911709de48648ff900f1006539c8b095b28b7f254c51b8a450a631004201d2e50eea1ecc2014347a2be0d1a23ec98f12b64c2c4ab43e1a39628f4a118a4486b352ac5364347802a14c42db8cdd06b20d1c66d8661099e1b9c1f089670772256a1f0ccdb0cc2133c2db8cdd0d2e1b9c23e8980868f4a4c4a98a1f068e28da1acc01519b616dc66e86610a621ab41f085bf0a863eb4276832b0d7a0fe4026811b025a183c2e1907113fa448440187cb0f860cb44fd868720ea1d343f1835909aa133c67486711dfe3ffc57586131dad)))) (q (q (ReplayFast.packedGroup 6 0x1dfc2c687b30f621e347ec941315822ae4552886722b1064e085860d01724aa468280b9021639c4306957b0326082c0d4c4cf0351082e4fd93b523da054a0d4c235211a15c45d141938afe05b434d8b0518dd05b6267816d251a064c89f416d846a2654846410b802a2ecc00a80b90216151c4e7933b029611fc00a8bbf002a133c0b682010c7a18bc56284f5049e1a7455b83bf0ee105b626792850c92133c00a908d0ad6435429c9007177a031c06b84b30ff9042e00a810b176600540b6855d177e00540d4863d15462b142998aae8353005423f814b099e42342b88ba082db00545df80150296133c2328160821700545d980b90a921ab408584ef0f6e4444214912b270234a2085c015177e133c00a810a82c311fc302410d8afe1a6c5828c6c8217119423f8ae70d36181205cc015021630c405c810d02da55ec33081a902c2336c15d8c1504150aee0d48cdb099e058431e80151862169c15d92f5031e15bc580908d06264a4a15dc161067a27ec0d48cdb0417133c31e8957035708d4520416d9f5a2a84195410d8216058400a8c3119b6198405c816d0352043460a80e104150436356854b0d7a181c2d38ca5021a06ac349833f067a33a47b580c501aa0364038821b09ba321c113420b8c7a255c39041ab8b4e0434356837d251e464c42d93ab017650120b6c015021630c4356816d0c0e169435e8239269105b605c810b002a30c40b681ab0d5a042c05c80151862094c105801518620aec349833f0a2a444491e42bb8cc2336c26780151862450c709818f0afe1354a3d4253a2ea29d2105c2390b9906ae60a866119b6133c0b0863d025a329c26a8469031e15fc2b78c69211905b635685a7021a4eac209840d081633141299143256605b2086c6ad005e464c434410b81721ab4085860d2af604340d58ca901c200c42e490b70b9e41ec44e80471c1d00c600d803109f2266c4ae41ab8172042c08686ad0c1a1a0a0aaca9512550436356860d0d7a151453a8413081a1c140868e0e821702e400a847f08ca2ecc085860b10e205542a1814b07ba126c0fe81d72232383a0aac60b002a0c3c5d086d518521a7c1df90a50d362b9a085c015177e2ecc232847f0216052c0d58ae702aa162c11a8bba835713845d9410b821600545df846508fe02e4356854309da3eb4888852b08322b9c1f295230ad6055634d87bb1022504c5dd410b802a2efc5d9846508fe2b9c34d8bbb24722e8205cc3312af60cc410b80b90cc22ed43068d4b1772192c0858543029232a432f8ec31c0205c44c3410b81721984198860d1a96152c5dc8bb50c96198430685450b4e1fa432f85cb1f5d02e69da80b902aa336c0b0863d02160e040d4942307c2080c23e41a98d32082c511416186b2284a085c0b902aa336c9da810b02c255b468282032472262a0b0c0b919b6042c1918149276a085c2a58dd718aa3a744aa83130729042e356810b09de058438194e682174ed410b818f021615bc8e5835906264e9a0b0c6ad09de0582085c18f0afe15bc28440b98662085c3068d4b0356150c2e481490b4e02e42b985b91bb102e619880b90d5a0cf430694f1035617242d3868f0b82062415d8d4b0a8605249da82170216341461a84730fe61eec0d287d3102221cc83d89eb04063492085c5a70b521a3c62c810b034a42dc2e7907b008e24244c99256821706a400d9257257213042b58541086240bc063806b1caa042a0d5c3310c1a352c0d5854b0c1a15142d3917323a506ae198860d1a96152c05c833d066218349da86ad0a8a1a3c2d385c10b02069457a90b681730cc43068d4b042e02e42a18149035615cc6ec8ca90b732a5461a41ab866218346a580b90a864ed435681ab1a0a1eec40885b925da15ac6548c35299a27ac101898a8b7318346a58543195230d4239c8010f761e4c4088473299a15bc15c820313c906ae198860d01724ed410b86ad03564bb42b5858f0f72316440041ab866218346a580b90a864ed410b86ad195216e40d585c88b73197c34c81e518b506ae92b92b90ad606ac0a4876720f63d3205cc3310c1a352c9da85b90172152a2b9c9550c7a0a9a05cc60d29fa15142d3857323a6103405c8efc8b7318346a5854b0a8a169c2b985818afe197c2c08c352ade16e434d8e1918e116e6ab6869f2ade511432485fd131d16062bf82170b021a6c5828c568b034ae4a118d428ae71a3ca7086d12a6515163068d4b0472171a198d3b5002a11945d98331002a30c44388bb3215215142a184e08a8b0054618860b176642a410b830f0afe30a4284cc5725710cc600a846521524ed4198838109c3052c24dd423177d0e062a18a9a868f197c6ed433188ca005485493b515ce1a6c95c94231cb50c7634d8a2a82bb1a6434d8af715d62bec581815d15fd0bce2048411198908e635684130a1a102c87d414b8d321a6c57e412ba13e123a085c9091325029631c952a80b3138c34f85710215013e642908107f211249f94015a2be0294027814b037204ac00a84a91cb201620dcc0cd01960324041807f0a8e443caf08d14814b04ac2db8015009e052c06580bf065212a442188890149016606480cd0b0216dc00c802d083602fc03693a9047201641c08919080223fa095c015009e052c06680cb019202fc04180810d2e20a42a492c90a8a452caf0948b0652) (ReplayFast.packedGroup 6 0x2ecc5c38821062a0c640a5834f06962eea1a7c60b1a320f7404b81d503ae0b8c1a6c1ef22d50d2e31d82bb0ad615bc5d5926516d214ba18cc015177e2e1c31d84ed0a863eb4888887108320f945dd92db0c961a742b584de862b00545d98217215227a4629829e82bb028401e815302ba2f8c2a389cf0cea1114150cb73054211e44a790d503e640cc44042a1830a2df40c0415d8d6600545d98b9502ba02741299041285e124c027908117560a8427a845f26fd0a8619e85f323ed094e04e8ca3190a02540fd415d829605244b6815c8483414441e419599762efa0aed0a9042e2ecc5df89e9093605746e681950c1637620cacbbf1776192c34e8ddb093e06545d5415d8cd619bc6ed8dd51bb212c4305846309b9054e35984ed0a860cac4388b7322224cec2958144807b028401e860904a61ab43069425195253c42e492a9062a46746e8865f0d1e16542d4815d29d61354a94806500960a5c96682e106320a74252841f02a60fe41209407174e1a7c5cd84e31132480c689834f069a3782120c4d50cbe0fe41208b8f0d320a846118beb24b6192449c42a18c9633fa120c4d50cbe1a7c12084e3206a22643c887d30c2e2bac1a7834d069610746f186691bb9090626a865f03ca33fa0aec5950d1e0fe418a907b29c20efc4348247014205741208c25184e2c2c5fc869d0ca21b1c408878d0a0a142c3a28c17023627fc8fb86ca84831a7c12090350f163f6485e8c430d8d090634f8c0303ca30344da90bd2aa617720aec3bf10d2091c0ae824084bf18c43dd42419746058634e871882bb0efc4348247048220443c6903502ba0582120c69f217a4f6490f8c3e82c31a7c32f81e50d8e3ebc7868e571022204c29087ef0fa20d342eb8afe807b00f400a8241054200545d080151766090401e81610c16097a0b0c24102c10a8661e8c2117d22f7c1ef8c0884bf1a7c00a857110421e942c683bf0f6a1d243cd926f1729090601e825301421ab4565854909aa090409a8a030f6e11d48ff912d19fa13c478982a1063215fc23680970cbe0b8c25f84f28483005412f84d504822efa12fc4ef222210a2120c57f185220847db403d802a2e8400a8bb3014200f4129894d0482058600a825302c605b201ec01504a6058c138825f0482058400a80a106c60d6401e816d174100f65e48c3918764f1401e4359974205b458a8a0117fe30e409184e30c96108c28387910f161f3436f908518521654165425f8d5a094c2a48d352255058661e8c21181224dc49a8b1d02c2311a129c0a104be0e3c356860d284a0e5469a85c92ac61af46e885a90d1e1c142a582530826538497f811907ad097e00a825f17662efc5c384cd002a2ecc5d08bbf0ae21e9415d83bf06b1097e00a80a1071e2ecc5d08bbf013a1244356825f17760e044458b9527ee205a12fc6ad04be182c48d837c87030e3c69a8687002a2eec00a8ba1176615c45df80a1071e02741c082bb03fa13040eb851319090e3e1f0838f0142135430486ad0c1a50946548d350b921af432f94930b52152c18f8413233600d4966911315aa44c420fc57f157d0f861c783958d5a1834a1286bd081a152a1c7c01521520e0600a8ba10d3e2ecc2b88bbf05ae163c1df87b11fb2222c1acc6d517750cc651c8ae10712260a187c74b14810b4e68783e50b990b362d3800c8417117caeb41a9886a3e92086c6e72675042e1668f368173169c72440a1821a2ee405c810b021a02840d483232af6058c3568a4517862e6c5768a8f11be236c11b8161174e151c35e8ee7050a13dc65b82d321d235820d4c015177d05b657388cb119e2eec5ca81618ae24fdc221932f102e1e643cd84d1098a2aec85e878d0f6a195c918858f0246421a050c10d021602e435680150a922efcabd80a12676350c2bf8a4515da2a3c11b8f06821b042c00a810d176655ec0b08b930d321cf451e8bb5150e192c31e92991459058600a8bb301721ab42a486bd0c0e028499d873d15ca2ed45cf8a8717521a6c34e864b0c7a1f82086c161021602e4356810d02da151c35e89630c0e17341fc89f10236013418784cf041618f40d4430f8d5a13d484d83e50a79082e26783230352082c18984f71ea60a0c68f8cc684174a4c20e8a3683532a2c542856f057505b60868161099e55ec0b6863d041505b6682816d099e06a44fd93b5251a4c841df876e84172a045418a8b0ae24cba086c16101721ab42a486bd0c0e4cec050810c832715c415d410d899e043431e8a8b0efe0aea086c10d02d9028627792192222102c66280a082c30054085846508fe02e435681610a8e1af430786e70296064c5444161802a042c232847f099e2a240b0814b0327255c51f4161802a042c23280b90d5a152435e860f0c2604340b0410b8172042c738860d2af6064c18a8bb9176a2e7c32584231f5e46cc32f403d8c961a745c98699046a511447a87f309a61b6433988c3118e0e3c175803d0ea1064e05c810b1ce21834abd92a90326082c5e1830f066215c42d993f707f2205c8ac8abb299a502a198cab30c6e46cc613430fa3662a9a105cbc3061e0b3c105430f8d321a6c581420b90021e7c20f8b9a8327042c30680b9255255ec73881930c6218f4267820b061e15c43d282bb077e466454c85a7049e005a187d1b315610aee2c692272825082e318863d099e)) (q (ReplayFast.packedGroup 6 0x13d4814428793de080c5dc42698c923e12132c04b269d090607082bc847333e48b3930c842b0b2c4ef4105a3c21a4408241e18d360eec3f941db815a0b8a0dcc3a324a1065606a80c30651057606c90ec82af075c1a681d4815751441d540a1a602119a040d041285d01f65178157147100c60eb81d503de55c2014c0290992132c561402992a22a7200cc69712c100560148015037200c200ac031019a032c016801511a2575421782a1006236fc0188015005201f446895d5017e032c00c806d0102267c0ae407d80fa0284018802d00322b6420b942480fb028430692a880d319fcaa74029a2be0284abd80310142575406680cb019202fc03e8073005a00a400c8081005601fc00a866301564be4034830f0652336c330821b09ba4c5c26781950c8e20c4575838910a506567d18f291e9233d47428f551b5a3ae402a842105de09f40ed82c920fd02ae01880a12baa032c06686630052006430692ef1cb22b64af08145279202ac0ca832b0b0223220cac8750b5618d44a1415d817e033426e80cb0cc6032497c808102ba0c94429885510b221444238651099e3d220aec325004d02ae06480bf00fa01fc10a881f1bb2000c700883f1b910286018801511a1022e75b8ec30cda3a7a018d15f00610126156876a80630574abd803101561acc35e8547050d00c6055815d0d66028402480310c0e06542a38703011609a49be813105a633120cac15d0c0e0a1a0b6c4b50b0902ae0ae957b02ba02ac2e780ab02da057401891ed009206540f0823905fe0ca4108925f163e2ce4a73423981420574055816d0d5a1af42a49241009107860ca815d01561ab4ab18378832b02840188260815706540b680a102ba012401886ad0d7602ac0f082ff065245749c380c7086a089a0f0c16d0d5a00c40ca80a102ba012435d80ab29a64dcc43485cd16120b8a055c5c504c24da443480ab05fe0ca444183d7110e08445a6833d0dae2c7c27d40aba4160b8c16e8097060a24141eb833d055a02ac8b44195814200c4130837682db0574356816d0b4a4d24a0a82390a9505b6018830f0482336a0aec16d009200c40508015176630c48268547172a057420a8b8709aa3d720aec015176630c45df84cf0d66151c35e860f209a2e540a5815d175616f427a8971032a568c2b5908d0bc2539c5b4416d809200c40508015176630c45d081e1172a05b45c383fd07bd05b62718bb3177e133c618809d0ae224442c683f90f6632143c681fb0a0e084408d95f68157102c209816c81171acc19f94f10c0e02aa024c049067e022c358826506f9022e024833f014200c435680aa80930124abd808a85431994a154269a6fa0cf41a08693148e151c8748a7f27564d3a045c0310d5a022c02487030b99022e05080310d5a022c19e80ab84c20df2045c03100920a8404580ab1a1209a40bf8cc32bcd09a623c8269231902ae050803100921ab415180ab25ae05b2055c09b01560b8c24982ff22b904360868cf082db33140b642a388120bcc208816c8117022c2a482b30a2a102c57c42a1850e55ec024428780620c3c3308cdb048200c466d8031099e0c3c35682bb0ad615bc976818e848319842678193066102aea6980aa844b1c6c502416d806a21a49b9837a821b338421e843f1f11022e34789d51e250126018801500921acc4f48bb318622efc2a3810d02962e54267808b09ea25c4ad193890ad615ec2be833d19024234887819508be2562045c015175630c45df8bb3099e022c4ac815d8a8e13947d981530892046c52389f11a3e43a424641538ade414c41e408b899e53cc8464049802a00c45d98bbf099e2e84356808b0ba230c44f480490c26052c5ca85710d3e054c3d284e327ee24442c68631077e205c39883fb0f661ed43d88abb0f1a1e6c33592310a4e1494982843b0dfe0ddc1bd8247065a1b4c2d18225050e28fa024c01517662efc2678ba113d201240a58b950c0a51ac34f87a518224fdc488863b0c62163440b83fb0f661ed4ab3878d0f461e6c9188527260a1be43bd844f27f22eaa0a9cb9527ee2002024c01500621ab40458bbf186202842a485bf0d7a04e4094865d22562be478984d51042493c024851526d2427c8c885e9197e28fa045cc3102c62e845d9860f0d7a15240b6403d84824802018c03d011639c4050803d011600c430486b30c1a509465494f10b92558c35e83f90d1e16542d485430e0a105c546804b063e0b84966829d02a6075ca6a8a9282a7197c10b815317722ed43258ec31b6e3c344a38e0082a7085c32f84d502ba054c6808d130e662fac0918003054237541528dfc854311ec12dc4cf1719057632f940727a2096c45f41539a0a054c92b815d211a30d48cf847282bb47bc3ec925682a7133c153841d173500c6050803d01160254304860d284a32a40a985c920f650ec1fc8411218a1654018895d00d6091c1e79131077e086c4fc8ca3029224240ae8bb902c22ed20aec98f05420574318898c8543496c12d82b90575096e267940682bb25a43f6878f05462602045c15d014200f418a8547139e352c15084e90116083c10883190c5e568ca569211097242b46269389221e096c0e4837707420b7a18cc9dd1a7d022e5f1818503020194147828d0aaa0b7404583770c5e0e82150c9cf2676151c1504315807a135400a80a1177e) (q (ReplayFast.packedGroup 6 0x10ba0c8c6390c96306c5a8867082eb00541ed416ba99a554c39a416794d62874508823d1461057e0c882e481370b8c16e809b055a00d20a9c64902bd025e00a88e715ca261c009874100b3005459781cd002a025c142869702a6059c53c869f0ae2190402c8b2902d63c544ed90911e0505ae00a8a790c821a5c5689315047a537c95c86c10f3205ac0b8874d297e149a0a9c15302cf073400a8b2b04fa2ca42008403166d054e16181530ae21a7c28f8015166e133c13f834b05062cd20a9c697002a059c0a9888f11262cdc599863908ee48e20a9c16702a6004c0b9c01515a1059e00a8b3701d22cca0a9c015145d047e00a8b28812f073400a811f012e50ec0878289062e4c5444a8b2915a229e4090907b002a2ca459b84cf0c7a054c81d91a11659025e04b8015164d025e08f81cd002a059c0fe817502e248a45688097165609f459484d5166e13241fe863b083a06ec1a88cb4812f00545688bdb0992025c1a54167853e073400a8b2b04fa2ca41fe8bf1099213543d9878d1066142c568817302ce2ddc64a429f823e15c42c787b11fb22aec3d9878d002a525c594896515a22f6c04bc609012d047e08f81cd002a2c9c151801513b6080c34d83bb053e2cda08fc015023e0a8e9148ad0823f00540e689db040645cc594811f042e0d240a485c9002a16942d391a5068d0a26a81840d10ba29d2142c01516610a0e32285ad281a40348c8427f899e0d8a13ec5430ed903b634f857109c61a64a4784d9203a2004a2290a503be03b43cf849d05f2042429341cd802a25ca0ddd119054505662af8fd680bb13940dd403b80ba00ec0148729145d028e181815880bb00a402e80a319820a0c76640a384ea09f465b405d808a441c01d80290e52224c4479019164a011484e834919223fc405183c3078a09fc7878f251d2a387407781cd092e126424e8f2300ba3c7a13fc27904ea3b9a02ed10300b907360b587690ea20e32051cf1704f23d2a01dc3d3203200ea04bcb370c962cca021c3d714d100ee01d8e51246e00ec0218e512655010e01d8e51027a16240f883d905fe010c036405d9e5e09e47ad404380860b6c76c8a1314da0e0c53c403b87a600a401d8305061a0bfc0a3904304fe017423c80971426038431486911db247241d74097812e0b7a02ec03b05fe0c1416e83d300760c1417f8029028e017413f81cd01960c347288a131db2027c0518ecf260603820e6c1cd0fce284a0e6c2df039a11e213fc03b00520bfc0a3818520850176014803b05fe051c1868305145e1a8450f802f003a0efc51e88372802290c31884cf0e4500ee01d83d8805300a47288dd306120f841ec801d00da00ea014c27f005255dc14291ab241a0172142c27f005255dc02e827f005255dc9068289050a43a416e8ed914250a26abb92a6850b09fcabb826704d6031406c9003062a17bc16e84dd046e1d8a02ed26305ba284a014c27f00ba00a213fc2fd218e135c1914029aaee0a141fd827f1eb207647a88409062a43a41718ed91a3e3d4c21c802905124b14247804707ce49ac11b43fbaaee3c2437083fb1e151026135826d003a031403643fb9dce43a41718d731a3e3c043368a8e850b331c13f8cb680bb017414282831dce4e6c17e8f090bde45743b142898512337c1418ef685133bdc13f82891e9d0f8680c83d2807707c401d81e717b6259a1efd0c3261d0f767938fc10ba63e821ebc64b0c9229921d8c3a527a90e8640293250e850e56892857e871f188c7f143898a9a11ba104c0eb0411044e0a48145022614521c0d4f113c10dee34b86390fe9057e2cc809d241e13040af42f38c0e0bca155c09d08be3924315868f0556479c1c782e286030684158837a8153482c18080a885e71ab49a485a508220bcca7884fc855f0a1c4c7410fa9960e2491d90f7021e0abc03f8395268a42dc2e68409006a0ab41c04395a4160bec1c490f700fe48ec087907b072a0abc0d083b10abe4204306915c872b0e2491d90f7021e01fc35a907a871f42047908560870306bc06180d7286e0e02157c38f0b4e4f6caea82af00690e3e204845c87130e24654887887130e2443c809d0c1a4b24a78907b269e0494a3a4389a0820e541c7943b07110e56840810107010e2656c839520820e242374395a0f60e3e306887887133e7c0f9916b24150e0626e908086fb507416e437ba04e4eb21bcd1af05621a4400643778c621a842b78e8686eb0ac416643458ada200495c87a903fa0d121b1c6311d0d0d66267837511621f940ba8777088d0d3e32f830b1fa200321a6cb7919f10d2e2b8892084ab095411583d482971a5c0a543418406164a198c01d2b390cb67108eda865315342bf43258016123a18cc64b0d423f643d693d906ce18ca18ac6a928290bbe31e8a2c85a7151c0c042cb91ba14da15ec4ed0a861aac7d6840b2a2d0ace00a83d2854f56fcabb8998831f3a84a15410d8a46394a069c0d30a9221c45af818281a7085c15982a70c1613b427780d30a3a4dac820808127624014086818f066215b433042a789e213b4820842e81a70acc305850d054e034c00a8bdb1912259a15ccbbf147e0c4c54442b3a0061a2c27686930a1a41043668217285e00c467142a781f2579a152c16303fa42cc19042a383ae074c0879572846f38944868ae7046e2a22150c53d0a72) (ReplayFast.packedGroup 6 0x106c6d34111873e0e44210819b050601cc22f82ab0222123a141c39f0722043c039807b00ea02a422182830826369a141c39f021e110c141839108424c6c2af8432888701dc03c8931128222a47158aea886701cc054807511be19246da857111761aac9bf442180ee01d403c88411a72117c4e58d490837235c209c64911bd0e7e46f839f118d0e5e8c583971acd10460e9938303e6154a1c8c09d07220fea13fc07b04fe239497388f28723231c46f809d07220e7e03b8079115e228c716863b17e61e0443d875722be0e7c449439186020e4445743fb80f601d446383fb0f02237c8e288ae87f723043d0807700f6473213fc07700f601d48e2827f0f02504448f422380ee23ac494892d0446245a1f1c8df00f601d48e2827f0f021e8448743c58a7e1aac9a185410142035c9ba4397802a3f421c8c27f11ad0a0e496828316cd0d6628d91f909e211b21a3cd6b1b6a174c6cd4311a86e51940d7429f82e6259a141c07b00f22b9449491a90eb6186213fc07b00ea01e48e291d90c3109f608287fb06fd04161588e11020a42c4315427781b238c20b9c27d04ee05cc1c28aed05060c44573853115be18e426786a1053e2ba443886a90c16150c570857104fd0c463048ae90812107c570856b0ade1aac9768ae284fb09dc0b9838515da0a0c56e84cd06222b841c8827d15be0ff42988ae706b219243258aeb068e2ba21c8c60d0c162b9c2518ae8862309dc0b9838515da2b7431d84cd0ae20d2c14487a5274a2ad457583bf07821ecc33c84e309d62b6c3dd8adf15c6323460242e5994a3e8214fc6390c960c64442427782e60e14572417382c609dc0b98059002a07d43058b3284ef05cc14f83bb02c6016400a81f507ae183459b827716610a7e0b9829f0506058c02c860d002a0f5c4ed8b371662133c31c840916561a7496e949125550a7e00a8b2f02c60164141860d02e600545928b3716620ecc13b4283802a058c14f414587ca4bea09fc6a104f504b604e81fb1909039e7d6904d0656005427686ab0a8614f41f2812d20ae04fc07392ef028a0c4494194cb05060af6abd82bc827f13b403f832b027e04b40e585430d563eb429e83e505ca00d21bec10303f501ae88d806b01e2075a1a0c5b508950c761488410862300d46fc95ac828b00d49778144861f381407042f18d5e0bc217cc3b908410bde28e80470bf5044e28e804502250bce06290d885d3133c1a042a38836012c171409f85ba027a128c43319fa146210ad31921661472102d33f19fa33e20b3c36702cd07fe7ce8fbb0ba63c920fbc36906d63db43808f1e83c7555c1a8831906f503b664b8cf70a46339205cc697063902964c78387166d02361da82f8810f256c9aa89c8802f0edc2b8801716e20edc00b84710c7613341a5864f0c9a147c34f8571011a02942bf927f0a9a021c101820503fe02e4083858718be07dc1e08c5103c6313a05cc4b509723194631807b00aa0f8c45640878a3e02942bf854d002e11c493f8679076e18ec266834b0c9e193434f8571011a06c42c88c530f661ed43d8937904a21c3c3c1879b1fb212d425c81631c5a1b245918c6518c60f1402a83e308a61df439690930dea021c8458526814b005c23884cd0ae21f52046c6110c925114046927f072e31aa046cc7109b631a200bc3b70ae21a7c05c808d002e18c432482a30d2e5112046c08d01720edc2b8869f002e18c43249271288a204440b86970d361e8c3dc90d1062226ac9568b0e802f023400b80b928522ef45d7869705d102360468017076e15c434f82150d2e18e405294450d4e1ecc324831101da26341fd8b3481db0edc00b82150c721a5c35385710d3e511432480a50f660c4446b80ed17310a8e2b8869f0c6219244119444842b005c05c84cf05121e941e0801516a9023620483b7002e02e42b8869f011a1a5c31c94450c92502a046cc45099e0a2200bc017011a1aa415180090b5a147c267834b0c8a4c0c21785f5002a0a9a046c40901722eec34b863905d22eb200bc2a3081202e40d883910a3e117c00b82150d1e1a4434491dd23ce082c2098b4d200207dc58c84bd1caa123c2f6862b011a31fc8e392d90a925384940830e802f117c2d680090d52005c34984ef0bda137487382f681730a8c2b8851f0aae0f04267840905120d2c2c687b30f46434432280b911b2502c5d782f3166902e605c818f17590a8e15183b70ae2133c3d2858d07821ecc052801516750a8e28f837d099e0a241a582a317150df626784090f4a0f0400a8b3c859b169c1be82cc8853067454b88cd11da42c431444218b2e1d9220fc4cf05751076267863925ca4b82043c087040a070a089c1130a39105e00a8d768827117c1ca91dc8823079c01389528817108c7ce4409899e064a104c1df0411100e00a904287f720a430943d7802a239a1e1c015280107d600a8bda837307d40dc40098cb600221c6c01314710e062068a5a835b16b40d6427b8c621c8a002c27b0009047608e83bb2a3501763c687a300b90d1e2d69578862f0e048df4309947a0c1600a957d165d0c0e34d83b905f318f440042e5a5060b8216fc6c50f861f8c3e08fd90c72192c9ec8213282652bc33942a38c8a063a14fcbdb20860e1c56842898c920d2a142ca9f0ab10a0eac292fa84ff09fc26f8aeb0c8a16b487885f52606))))) (q (q (q (ReplayFast.packedGroup 6 0x406c46a8007068e00443618d650ba63612008cd911b3a34c42918178800f000c12082bf0462031403d80790396001c1b085cd13f6233c9de84428003003c001838f1fc218940008011003e508446a921111a5007e3128cad03921aec05791191fc20c72008c001014e231c03a8dab099e237a000c003001e0004026801121ce12ac9ba801f0d522294acc401fa6ea1894a31838f09aa392492886950d561b0c80d801e8023013400086250006003c4638023282e056c11793750d2a1aac35480b30021008ea3180750116008c46f866d0d763602011c0750116008c6bf408b80ea1b0c6c4404d80021894001838f001e072c0e48487118e32b4054804d011602be0e481cb0301022e2a386bb011501360e48fe1015e1aec026808b81160042057ceb50046412a054c625071e32b47f0858b0152004405780d11bee39340b2882681a31aec35b80e50167192c46a40af83021aec35b80e5201a0f7446a40a985a6162c0268df7104e05bc88c8cee809b1aec88c8e3919960a6446a864b148900063128003071e3f8400781b1000202bc46380a10152072c0e48487195a01342c58dfd1eaa3eec2a3911919ea03440b890d6809b013446f40a9801e02843558003118e18941c78075014e36b42c58db11ab2151c0f793e926ea1dca053c00f000612ac312838f09ba135487380c51c923cd2026c08b0d763afa008c5711225003e001800f071e000c0078fe100ee004412082bf01b200cc1189279101e235480d804d0143231c2b888ba809b3a2473385d31cfd0046007800300ee01d431280111a8e3a242438e81195a39bc011c66d11bd004600780031fc2004401182fb0081008e0d8807700ea33442438d371a7634cc0e78d45000202bc03b8075079631d413c908e8023004403b801507a6224c45183c11ce900460078625118e237c26688af0ade3924460400f80ee01e473486bb1cd5000e0508391009a210403a807b00f235c4001800f1b0e497c3fc400f80f6013403a8391001e008c6d3400f81ce0284054800307220134420801100f601d46d191811b0e0444355800f0a8213e40d79487162635546cf858b118d003e28f807b00ea34ac03c8d710e4a029c059807b00ea17442fb800f1acd04461c8807500f6013469580111b4622ec2918d9724d201d403d85e71b49039e050804d0722076c24740238022008a050c0a900060e44026801100ea01ec03c8d7101b2210406b81af005e0b0408b92511a56368ca308d87014212ec3108d970d2a148c35588ba814301ec03a8110809b004400180a907220134a65807900ea271c6918d750a7e0f14759852311750136008800301520e4403a92f1009a1aac35686a907a6235480d8fd101420d1a026c00301524bc402691c701ce49449ba8c730621039e008839100ee01d4a41404d8022000c05492f1072201dc03a943701ce5274a4193031c06030c1c8807303de065c0eb8035009a04b2050c0a1003d039e05483fa814322ec03a86c31b3a148c698401f80ea36346c28d270a46242c2b7890680230e4481580a900060e440b6900b108249442ad86950b0a01d403d80791ae2036425e84b90e5e0e5c46a400381520e44008801f014205b400140a1803e01dc03a80790186035c0cc8d39056211bc1f3812c80070e440548011003e01dc03a8079000634e46a382a91396352400a83d90d8634f2001c01100060e949678015186d000e702819d072202a4008801f014232149a0831b009a011c905837f02ae40bc001854700ea0db2001c0750006060c35d8db3160a0d546b140a1803e12141be920a803f01cc03d807500f2123c6b8884111220ab415483b124aa361c6d38ff7004500461c8807500f6039c03c8d71056221040cc80a9002215ac2c28223095e22bc6cf84cd11bd0046073807b00ea0e446d180791ae20ac4008801f0a8e368200fc0a91a8609fc46340118262007c054839102ba00440b489c70372066c23580a11fd61ab461b419b872252da0b4c3a50562073c820846a82bb0e44054813102ba14fc03a801f00060dfc1b9952708da11ac1ac83f3096e4104a73881d039e05a41d382ed0d5223547e88347134a26a40909055160905a603a80791af235d43618d6c82bb01dc03a807914a64c6c1588d3882630e4400f94b7072201d403d884100f235c41d28d8703320ac40548130803f02a41c8807b00ea01e40738d7110820e9415881991b0e007c098c07500f601e46b893b90b0a04466d380238d86368a00fc391108201ec03a80a9038e355403c8d71074a361c0ce82ad05620e9c0d8800100e6031c00f90a1008a31ec171815d04e245f200fc07500f601e46b88073003e008c4fe83f111aa197c1cb402380f601d442081c71aaa008c2bf8d2b1b4626940b48da1140e31ea073c0a90722039c25a837f08da207405488c707c622ba073c37f08d502a61c8807300ee01d403c80a9034247d4180884103a634e415682a9022211a4098904101ce01cc0d0884100ee01e403a8d390552044475d81d323ea066c9bc4131a07e04c4230901683370684aae86ab244213d434a94990af60cdc81f945c822306840e991f5021e115c22d80e7022207cc7c690ad0e8e419a088c1a103a6158c34982e31fa60eaa073c0e7082102a61cf8391022202a400985bc815301cc054819b08b6490a0cdc07b00ea) (ReplayFast.packedGroup 6 0x2b9405084cf0c0e081c570934907f2244201bc01700ee2bb43508271002a01ec1238ae901d22b9c4628aeb209207ac2ce87d702d61f3c1b284490ad606fc3f7401f80ee005c5768271002a01ecabb8247003e1f74ab2826b15d208ac116862907522bac56d83c103d5007e00b807715da2b7c00f84e515ca00dc050408d899e4d4203dc08d002a0f84046807b00ee0e1c00b8271002a259c05180a70c0e02842a48e512bce44ec03640a78146005c03b8aed011a0efc138801515d2092472895e701d207ac57393ab15d5028e00b8aed011a005457284cf027a394426e8cbe8143005c5768adf15ce0ffc572408d80f601dc35d872880f701dc03d836704ea09c46a884251de60bfc9c3407b80ee0e1c00b801500f6259c1038ae115ca15c4798832d011704f4083407b80ee00541f0832c80f31a5c34c8b4080ef01dc00a8b3680ef01dc00a808b099e01e402c860716660aec204856b25562cac35592ec80ef005c03b4079802a2cbc03c807b04e2005402c808b0c1e07340b98b310d2e18e41ff811f011a2c949c58f1513b50236354801520aa2dd401d407b802e01ea045c015165d01ee00a808a80ef01dc00a807b01174ab4568407b802a2cbc03cc015166200541ff8b2880ef09c400a80770a8e2b4401d836080ef55ec00a8b2b00ee00545994077802a1024597401780ee0e0c138801503ea01e4955807b166208ec59b84cf01d218e41ff82211666105c59a86a90a92005c8f5904d0236276c1dd8ce6802f2cac00b82a680f70e0c03b801500f24aac59b8015070609c40fa841f16660c54303854700f501e603b8383002a09c40fa8079166208ec59b83ff082e1524277900f0a2a276c1fc83bb202901e600a838304e207d403c8207166e01ee595869f0ae209c4267840906c62ccc59a86a9031e0c5c8ac4079802a0e0c13881f50c0e2cdc59984091656151c27a86ab083e15ac165407786920c1203acf0706aa37fa01bc5a5099e1a842b783771f66163457584490f6247cc313401f802a2cb40008075130a0e0c45e8ae30d42406483c8b6513ca0ccc1e083b7176201dcabd8bad04924dec0b0864b1022204c40a85a10b3e007c3ac874f0fa21b640c5818d07320dc412682ef053a44dc5428037014501de1c18ae3176201d44c28bab17520ffc9568b9080eb00541c38b2c80e70b241688ed2809f03fc81c404d8cbe44a41868375214d008e8378184803f1a849e1401b899a0a2200bc69f19d9004602e804f0f6646f2003c45919a6189a001c2b10599000646f8001104e008c001873f0f720ba44634003800e212c011800310c60ef403a80790c7a0c4c16a40078002003c4134001800e00044254007800e21ec00883831125000600380170002008c0018863077a01dc03a8acb11be2354325801b11822b1c0e288bb02360caa00dc007002e00042a480230006218c1de807700ea47fc08d81c4802f001c00f887a800f0044449800310c601dc003870d0eae4af480c88a2800f231c00888930046000c43183bd00ee01d403c81c3038a07f408d905507a6228c003952507361d7c4608819217a416c45d856b0b161aac27a85470a6e3dd488f81868023008c0018863077a01dc03a88c70022070c0e281fd02360b4c45d801b00024154451801711bd006e011800310c60ef403b80750022071408d81c303fa15240c040118e1a1e8438987d30e221e3c38b8023118e000c43183bd00ee01ec8e680111182235c00f887b003604ec45986990e2a000c43190551146023446f401f8e2a000c00f88628037046c039813b066a04dc09388b3119a48c497a88ba801f004c0b94001800201dc03a883910f620244594003918e000441c800f000201dc03d801b076e0eec45188c110f60cdc8e687a70fa6013446b91ad094e0efc83180031125013603d8079234e1874467957b11a9006e00d800f00e601dc03d807510f623048e687a70f561e1c38b8809023a071445988270236152402688d7011622bc71688de811744ac1a0851c809b01ec97388de8037003c03b807b00ea23048e687ab0e2e071408d906320aa224c1cd88a2801f0004039800f118e20e446f804d0906117c45183b7002e22ec35584f50a5a1cdc8ee820b242e04542b5802f003622cc34a8df50d32169c46a88cf0c961a7431c9444809b237c46380011072003c4578e2d0c761e043c3875703c221ec02686e51145013603b8079076e0e7433d87f28047000441c400f80f601e446388d711be18c430c86492835000e03b807b239a42fca8f4001800600040708863118e005400788c1034622bc321802310f61a6c9d188df0e0e38b2011c33707ed003e00a8893118e000c431800100f6003c82c88270ade0a1445d9057116630cc2a8400f801e21ea00fc30311bd003e03b807b11be0c0c3d491cc80030054000800300ee01ec43188a3118e224c1da83c121721d743af87a91032473482d8b4b118215ac8c288ba8003000c03b80010ad6005443188a311260ed485c90c916450006451800f0002005403c83d311260f047a0401180f601e431b861b0cee1b02007c011001e007c05081cb0002072403c801507a63a5c6f383d300f205c441385471e7d007e000807500f200441598d6c8023001c00a8892800f0f044514001801e000c03a8fe1071e518c00083110abe3ffc35586ad0d52)) (q (ReplayFast.packedGroup 6 0x4be27686ab0a8614ec15e8083005a2b2c254842b15f210b409c87b7250604bc8878fad0ff60b82097c0c3032a027c17140b980be08ea016c4ed0f6e01fc3558543005a13b415e86ab0a8602e47d640c9a80e504c92d408389da0af435585431f5a020c05cc1450a79020e2a184ed00fe1aac04189cf0f6e00b6016951681070c8c2a1876d002e01fc15e8129027213b43db86ab0a8600547d6808307f2183c52289d700da26bc178853b017e031406180c71ca2106457c81c5090215ac1049283241a084c05c8a2f046e356c43f408389da1aac2a180830a7502e650b8a110bca2862041c56b0a860af400b807f09da1edc522894501724ed40c281fd0612133c827407f80fe150c355928880ff3eb42a186ab0656391c21684ed025e050c505807f01060324887853a84773f7c18441158d3a165c08a42318ade423202dc02f0066016a117c1891442068202dc5b5006a0adc41b862d096e016a0e6c2b5075e0eb434895c88397070c00781cb039a42b2116c1a103e908ae0e1816c844733ec6678c9e8443394409e84dc843303ac28b4213839e0c1c0f5816d005e562a106c0eb02d9082e2a684fe841315342c241af8a9a06ba007c563001d07d62b2800e83d7159c00741e18ad2003a0edc457001d073e22f800e839b15ec00741cb8afa003a0d2c1a5001d06860d0800e838713d40074169803a099201dc0130075057e11481c2809301240b44029802a00a2016c02d02bd05861f48160838f09ccae341c587be08320e1c25704a9070660293c8837f166c20a41b782e6263a0d1d5df1935042eaea8380816f06dc05b4073834601cc6b782c51af901ce039810a821b04347d341b9949641a49a98ec48367152407341a39da635741648ee082bf00cc0af409b89e6026a0cdd3a1001d047673d8f830a9e3dca08bc117023903ae277800e80e303ac038418d8df6003a0c5d4e906ce092a0b8d20b29960ab408c8c85020604b208cc407023105be2478c01091505b62b0800e82d74e0c0074119881e04620b4c33d055a2fbca72826082c314443a341238ece42da087ca7702462aa200fcb9f174e005c51c801315c20054595801f1746043c0f18ba0821f2e7c087801f17462e9c00b8a390c1a15fc32a864b1f8e32a432f401f802e28e40b089830c162b2c054801f1f562e82087cba7173e005c51c801315c21a6c0b48ba10c1a043c8d98ba5099e3442087c0171472004c57083b307720eec5b18a8313c63b0464c810f06bd05a65d380171472004c570816113060054595801f01522b2c0f18ba2803f2e9c31c80171472004c57088b7099e460c20e92e523ae4e3c327864d0f6615d41dc801f0b25058600b838d02e5057600b8a3c826f0f4c068817914e239742b688d282634c9c1fa4109840230543dd40e9892212b447c405f802e4832007c00f175203a4054805f1762133c0988b9d0ae24cbc2c68bad0f664d243c681088263017c738813081d3017c5d880e9209a15245018135173a1034abd825109aa2c442058bac80bf017c5d484cf1761017e5d8805f001f2614007813080bf2eac02f8b9d02ba2eb40988acb01523e5c5d4405f975604dc0548161130a017c0b94161975605745d689cf0261017e20080131476017c9728fdc826f03a482b904d026d05760c8813b04262e741fc8fad015104ee2008212826f05cc4c240e9975204c409b8ae302ba03a430691b3175d03a65d589e5027603a41c2898481d32ec431c81e10f8e1a6c074863910021e4c1bd8161040e2e7491c8bad15961a1405441618c160c645d6415d84e204ec09b80e902e6057434d88bd1762261412f87cf0fc620443509271173a39c44e78bab175a2aac2ea800082bb04dc571413b802a2cb209bc0130263005c51d40e9802e4db40098a3a817716d401782b7068603a405d9488823f0da40e041178ca2045a08ecc450c92311a08bc64b189100462b78010822b1a642b784e5253504460468ae482130fe481a4107812621f40e940e9868640b205bc56d016e13640d992b881cf005c20140e5802e254a068ca0f1746301c7c240cb83e230da05ec479129e2c3410c80ab079e0eaa054c015015102ce2b78a508153005c51b801302e626045cd80a9172a39c45c78b930812133c5cb834b051219140c78b988153005c51b801302e626046828b9b0c7202a45cb89cf171e2e4c2ab84cf20d240741a5828925161914aa08b9881532e6c31c8017146e004c56f8d051652192caab8351015101c60ef82eb04121c7403840af93f6043c9e440a9a57e2e4a000c00105bd029e00083a0814b000408440a380021bca050c00119d501ee0008c9c80ef000437a4071800202f201bc0010ed1007e000907e802f007c00b807b04e20054add401f802a01ec00b892304e255dc1f091ab00ee0e1c062830b04c6007c05280250d420d6c19d803716b250ac4c4807101420fe4a27909f0bb646444c640a18d76037a01bc5ef2b7e09a44c6401f802e0d6c03d830b0196005400b89230d22007ca1586071b52171a00fc01500f6005c49180d9018a137413180cb04e20f8493a8eeb003e00dc2f78da907a100de5ac86bb00a5007e00a807b002e4ab4138957707c246ac03b9069195629c41ff8ec4802f01dc00b838712ce007c2a4807b002a09c4014401f80ee0e1c00b896715da341456f801f006e) (q (ReplayFast.packedGroup 6 0x2ee45978bb50c1a0cbc0cf842305ca2eda064c05900d215240548547003e138c01d81690612182c3048bb915ca02a45d984010c72109ca6d8f9327a60ecc39e8bb7019210520b4c01f002a005c0b484e3023d05a600f8b37145e2cbc1a582890c8a2cd409fc5ad232240342fa4069802e00540348871048d01a600a8069005a02fc00f8f9d08462ccc11a8f2504b23ee2034c24900b2005401d80a9049a081c738825904963dd409e912903fe2f0c5748b33176a2eec09f86a12a5a18e40348bc102d22e220ffcfbb03fe192c328921108622f141f8872684970164054824d040e096479282491ce2005401d825106ce2cdc598824b15a109661248015007a3f44146828b1e8e33bc78082e71ea5094602c80a9049a0924738801500762f0c5dd8e5d0c7210042138f8f01c64a3413e8bc0849b092400a801f049a3e7421180151666007c1288f7504aa3c941b58901176909561e9815f0e0109461b48e4c849b49a492284351f763edc09e8e4a849700b40548187880218e40c38353084d092600b8015048f28bc0148f25046b0dac726422383c62eca109c0150a9202a4271821316622ecc08fc11f0ae238f2109c4e3080240d43c8878b0ef23f240f5c015176a047c59940598076039c02c860b036e00f40f589891316084c09d80a8842700f401d80e700b2182c4c5802d003e108c10980bf1f39084e35d805980b2025c10980a9005a007c3d283691c9d084e01d80e7007a259c0f5898900b206dc10483512aae262c4388353080237ec3678f928413025c01d863912ce1a6c80e801f005a080e9c780a883d700ec0db803d12ce1a6c073957b131607ac11a8631195226320f5c03b036e039c306803d12ce55ec4c5864b06a246cc32f8f048383045c20081e4836700cc085418fa5060b6a085cdf9055a0ea2044c0d7018e0364257808881933ccc5b340bf805a33f4696401b80362b94064857115da133c20f834b0b1a0a2457486450f662bac8c887a3017d0326016801e817f11247e681ce8037006c016829f0a92005408884d515ca007c2b8834b0f4a16347db8c671c320efc3d987b101aa49147ec8f9d0192292c3dd837914dd006e00d8acb053d006e05f801b0c0e1aa40168d1314de4d240c7810b062d006e01681b3003502fe0738af3005a152400dcae509aa044405f834b18ce40747f994070382006c57541e18d2e16dc2b8948f2672303a08fc7971fb215c408f41d98dda249c21d8c76833f1a94323859d08461efa0c3c401270905fe0b98992829f1a7434f8ba28283084c19481a107561a4c0f5405784de015a093c61f23b5046e01d80e6817f005c5124089a132083202bc17300b2015c70f407f923a135203ec26d261e1a3ca0640798446385c21f807e80c7133c9a6405f83420eaa01ec173007700540098017147a017c0fe80630026005c01e89530a8e011401d818680bf005c0098063007a254c2a38a4520320f4c02f803b1d4a497435584cf18f23dd201ec01302ba018c01680a920320f4c02f804500f2046c2bc81fd22f600f40e1800f0ad6163c16b87b30cfe4d6203cc04520320f4c02f819e80c70f84031801f00be48ac009815c80c707f4009801700c6254c956805f008a05fc08d8a3d0152489400f4063802e004c03e805f0026018c1528e07213a0d82031c05f02c602240cf8579042e05042a540578aee091a022c013008a03f402b404596ee41e4009804500af3cb40364045808a018c02b854700f2556c1ad4079a032030c0a786ab018e02fc887820903860a841f69095100d015e02b8015007601e205bca0f002e295a03cc0f90302015e07c80c3018a011495686b902f62d3403c835d02f6005400992ad21d240641e9869322fe4c3c02f8d4f016e387c02b8017138627044e28523120102de00a8013002e26f202fd019002a004c02f4079969a005400986b901f243a406380c320320f4c0ec900d0d9a10d48a0869322fe181c24681e1040601e40938a7120d23b140bc896b11de02da101c48d002a40641e980131c3e386c2a78017241a17c47394045808a0d82093cd4f13b501161039019002a004c022812702f601b435e90030186031c5a6868b08c6248c0d38435026e003a043c24900264ed4125808704aa18f41268251003e004c10189670d361eec40888711116262a128c01304a209560b9898684a300b405480131a0a1aac126863d0406259c37583030d821e4c3a694310d7a08f430690a8849b004c0b98948849709240098173042e09240098c55276a256c31e9423130d092600b82170492284c62a83130c7a538c8ea94228493021c18991ca848f15bc4d340b987a602e211dc05f1fbd05464128150846f1a4caf290fc8427035414041f3805a03ac0e78395038b073c10640d581aa417a034c40500d215ac0e2856f089208aa0e2c4050d361f6c96a87850f8a1e3c1ab40698b1a01a4a964195839e18b20c6c44927e6073a08fc11f217905a62b5856f0319051680680e90915050e0b4914481d303a426a41398b7602a2094d2fb0a2901fe7418fbd0a9e3ed2016c32b057a1aac2a18e471f5a0514016807f01ce13b42a186ab025214ea097c2590c160a52094c54311361aac72388712659020e0f98208805b13b42a1802d0e72150c041802d159612a4094813909da1edc355842b0a7604bc74984811f59) (ReplayFast.packedGroup 6 0x355c02a843909320bac0f48eaf006e50143718471011e3a32028c02f001a0074003804500920efc00780330056028c0a6810b00b603ec03d84cf15ca2e4c02881630242021c6f44051800e03ec078802f001e03f40248033003a0efc051800d008a053402d8051087203740648d0701ae01c203dc0fb01e2014421c80fd01ba0abc1438067019201c6023807a80a339146cc8df31ea201440b281bd00e227bc26389e6814700cc015801d023d01ee03d8dbd1a5e39140618e2680f7014403d8f0f1bca35a405d8f1e80f7077c17a836f00f636646f987f70986029203dc36f05ea077c24c80a300f6029483e84231bbe071c6f440c99f1e37bc7c38f4f1d5e3654061c055017712640de807080ff3db47ba84391ec50126024800701fa01e602c8073802e01e2024c00701fa016400680f1008a003c0618033005e035c0338d072ae600c424981a710ae012202dc00d000e03f400780c701860314019876d20061af421785870d1a1ab46c18d0701ae50e41ea807e801b001c07d80fd008a0314006821900b60cc4033805900e6352c801826d1aa201e2039c033003a00ac01780c3000e003410c805b005a031c2c3816b034e37e4022833100ce08340758515018a01cc85b88e3062a3352039c02f0056007430789fd1ff9016e0068219026a00b400380fd001e085400a8033018e10bc10380c301d6145407880fb018a161c728819b041a016c06481f32416090405d8a4b00e6385205dca0f1fbe3b4455640b781a239740bc810d11a5016e30691b311c50036003800d00b602dc09a82150c1a53c205bc05b000e03c407e800d28a60114198806700b2044400b8063078501fe062925f071608ec05b405b800e03c407e800d28a6003c061851703ae33cc42b80590093089426484cf13e9003600e802b005e031c019800701fa016c89680f1091e0e24466800f018600b49b0842f01f6031403f80490a2e075c17180bb01be20dc00685e92645037e92f80c302b200cc063842f000e03c40078229071e51fc5fd860f036a019c50783211a9e252a03fc01d005600bc46680c701864d8406290030d7a199c00686ad034608a409b404980b6144400e802b005e031c019800701fa44b4078848f07122334062807f1bf20adc02485df001901fe02d8511000e03f400e802b005e031c019912d01e2123c1c488cd001e030c0169361008a01fa05cc173036e259c26783d680ff030c01781af01fa03c435a81d30d2a0cc419f80670171016e063800701fa003c061802d26c203c4022802f0a2a124c02d925f035e074c0898067049e02e202dc0fb01e20b8c015801d01be016c070823704521fc2024c02f005600744668c60800f001c03f80f30202183c024815f052103d634c80a881e7040430680f28093001c063803300fe10c408180f5044e01249ca80d729de0c8a024c07f0202001c015801d020e183c19180491ca206ca083c103001e031c019807f0862089c07a8101000e4064061802b0c1a0a2c279912d0e120384247838904320614198410180fe00cc11c8101280a00b426a8204820300bc080802b20f5040603f80330472001c06380c3272a44b40168205020603dc2428587041a0b8c6a580df806600740158df901860314017873b07aa564c15b8240800f001c0078184800f001c92f800f002a0542003c0150186003c079860d000e00b40c280c507b6031c019807f0862161c0f38013804a06b2003c0c7006601fc218802f272a089c009800709a9004e063803300fe10c411380f7018603141ed80df0026003c017801d034e05340ec896a81e700ec00780e5830a039a03fc00f2006182c0f3818501c9003e063807f0066003c9bb9003086101e652284cf1479003e01980c700fe10bc0168431001e03cc08080f901fe01e42f78607272a124c02c8027149901e601980c700fe10bc01690250862003c08080f9018600bc015801d23862124abb94f120d614d472888ed2b7e4e540e181af24f201e203fc0f9020201fc093834d020d049e03f9002820f00bc015801d020e00b410289fd2819041e30f822680ff01fc0078015007603e408080ff018a09b4013805901a72914267830880ff040407c8227001e03cc07f80c5006600bc015801d0d52181c9ca807f10064a0c9878481031e39440a38059148a48342678ed1142901fe0b080d2801f040407c8033018e01fc016842f044e007410382050c1a10640798463091e4de400a80f901fe031c7288fef006600bc00e883711da0e2410c80eb22f6003a03fc10101f203fc063803301ae4e54113812f0861001e09380d7000e4e5426e90e70d6a01fc08381ff20d6057c9ba412781ae001c9ca803309ba03f4438823881af1834093400789aa4e5425784ab095a035c06c803300560074a1f800701c205d40dc86ad04ae442a0dcc1b9040f1aa430589968373035c06c9395287e007400380e102ea14e49ca943f000e03840dc81ad941e007a003c1ad000d07fe26e80ad185d02de1e98a71016d067e83484011d89064e054840107fa2e1a094c56f1831011eaf380c5008e3bac13686072729047e5fe830e819303ac094821880d3100437e40598192016403485490152151c00f84e3033e064c00a811f166d064e00a811f03262cca0cfc059019201a42a3801f0426152405484e30076341400a830915ca)))) (q (q (ReplayFast.packedGroup 6 0x2ecc0f18b2e8033004c0a784c1099e007c2118571003a006459b8bbf06ce0da42cb85d90f3a14a200ec13d011606a200cc07f248a3f7a006c871001a01b4009c023178500361388871005600541fc800719fa00ec758800d017206148b18fa6801b00347d480131f4a162c5da8bb317722cbc36283190f81004e06a9212801b3d44260849d1a162ee446d858b014e3e940458f6c800f0054003400b82da08b434786930c4e050a003c00710e2004c1fc800b0cbe334c00c400b80260fe4003894f027a00340158871003a12ac26a943f006e1354255943f018e189c9818cd903f616d40054037838203840cf8f80803b004c003800d005621c402c8019135a484422c803680330034009802b0325004e003894f2082003409e80d9005621c401d80130982003c26484cf171a006425984bb09724204a1a8ffb272a439413784a08033001c4a7803b002621c4015800d001e13242678b8d098204f406c81fd003a0064322865f096e484c6699081091e012c98381f50a72053c24f4019829600642b584b50b1e1ecc840810904ee4c0c1924019897e50d420a83e71a0e076c2b78ad68027001c00681fd005621c401d8059223a12c425584ad001e164c3d9878d0026007c81a80a8802708aca19856f26c6189c0f28fc4801b0054003813d001a004c820801903060a343944019a08204d44a7400d801a21c405f802d000e033400a813d0032011481182f70432007c4a783290846283c0518e5c803300540068871005a00ac21e801f08462eec00c8b5a808b21c405f802d008a016488e80ed003d011600a800d10e200b40368b5b0047133c5da4019802a001c02c8089005a21c4599801f0aee2942006c871017e001c00a813d1eda003402c911d09623e943618fa8801b004c43880bf002a001c09e8f6d007605cc0168495129e410409a818304320a3c14683290089001e4388019017e00b4006803b285e4de402c80231f4a0124075816b041a403c83b8007268d008e05f802d087a01b400f802301da05dc10c857700e9006600a802b10e200ec00c942f00b250bc02a806f00a201c62c1843107da122a037c00f0992133c5f64055a85e01541fc805108620fb4245819280ab50bc028858308620fb41f8848b0e4e044432f8f990152045c0c3865117890146355853d0a72020c0e14019a85e01444388015086a00640368e4503ee21c4015801500a2016421a805480db108c00f4055a6f201545a48b5300b7108c2b88fa480ab133c5c98b45019e2d3a028c02b10e22e8c5dd80a90802138c81a81eb0f15008e57284cf1641003e5728bb9165e088c5da400d802a0034a17805927d221c4016801904de003a00cc03308620072007c02300761ca40b99357036d0036438803b086a50bc00693e9001e07c400a801d04de1ca40b9897512f225ec2048976801f4fa4438821b22d655c400780152b89003600a801927d250bc438843500a2003407f80f92b890146771937927d22c340b5805126ce202c28e405180a62b5c2bb8178803350bc10b80150032008e7289122803336fc02c803b01461a1c0bf40138d7a008c6a5868d002600643b6805100aa0ca42bb8fc280ab1af43458d4b0eda21c402a8f7f14963e9a02ad00d248a05b2028c76d003d011e87390af09ba12ac0b640239a961af4346801300321a2c3b6802b10e246bc1d58ed50752197c0c481ef1fa20ab414b80f92ae201940bb80bd2142145c0a0819d0392068401183e50922011a027c5771275011e00f81930aee3e52011c76d005621c401184c1008e234c024c577003d011e5d18a211769008e6c19341082900661e98e51027a41bc06580ab058e02f2009c6bd0d12352c00c801307a6394409e906f20da4552009c0190d7a1a346a5887100260ea41d58fd103de0a4c22a804e80331af43448d4b10e209141a782928027352c3b688710026056c22a80ff21ba43cc9bc84350045004e01d80130d7a1a243458d4b005621c414d829302ee3f8428b862904023dfc4fd8ec5033e0062009c6bd0d1a352c3b6887100764fa48208ffb26f2348407c9123161a0eac149826f006610dc0b98012808b1ca47d28f1f1c8a3d446f981ed05ea03bc052402b8c1a3ec435e402387a602da010c01701a50076019801d005600846fc9019000e01149ca80d700da00bc85b80470e1604f411980170046100a023d019000e007406b806d0066420c051934701c900860229395000e007406b806d00b20f4c00b920d00410116003801d044e360c03680d7051a016401f870907a601fc834819f14e2132410e818d091500fe1138d8300b20a34147865f006e4b2c7cc8f871e3a174c5e140378cbe10e40e08fa8800f005400380fd00b200dc00780070092003401f8033003a016c06384310c160604037403f805e001c00e8045029a39440514037806e001c07e803f1ca201fa01fc03700a200bc0038049006600740158df900b6003407880fb008a037406380c5043e341ca0285b7216e035c303847100de011c0b187090466198c15680e1029a00fc0388d9900aa3be201fcde91e9635fc0de803f21761ba47364071893201c46d88d611ad234bc2e981dd014101c602a8f0b1d9a377c2e9866d141901561688243150e09cc4e484cf021e3792028c00f1ca23a9201bc051001a001c07880fb001e03747588e9d1c16) (q (ReplayFast.packedGroup 6 0x6e0008549007602e2008c027000e1aa401d801b098202a42008011031a122cac2816e80230084008401b801a001402c8033002200a400d40338d52182c8788338805f005c01d802d0002151c0178639001a080a017c149042e0f4c762896d2152373a013c005001a001c00082d90022008402c801b005e009c2a3803d1311009e17982d924aa088430580e90bea372c34785950b5e0eac1ea8189004e0a745108129168e218460f402f800a182c02c82f305b24954110802f01d217d46e5868f0b5e0eac0c480271442007a017c02d005319f40544027a1ce2b6402381a5018e026a00dc01b000900860038005099e006e00b8c8b003e27bc59b8385131e2b2c09c4017800200ec2a381b68023001c01d886f00762bac576800d00762b9c34b8d10801b001c01d800d002e009c2678011276a4f244f482d927a2038c200801b01510046002860b000e009c267805921ce003400b8ad9007600840d880050c16001c01384cf00b20884006801704e2000401d82c3013a00447c88d8f02e600e44b3850319ad0046000801700b200a4179803b1e6649540d0822f00562b2c2a3801115ed00ae56c80010076020491d82530fbe1b3c01681450be900a604e9031010243da013c00d00762bb200bc03b09aa023402c400d800e0014000803b001a501c93e82cf166e2d84197801709aa2e342648058802f2cdc3508bbf11c23ccc04e8bc50b32005c249908107f2046422483e701524fcc38f81a103a9005e17980170802004403081a1003e02440e5400d800e0014000803b099e016426a800d13d211fc5b48f33177a0a2400f802d0a8e008e0408252801b001c267805909aa0ee41dd803b001a27249e482d9170627b2006c0050c16001c267805909aa2b64873803b001a00864fd8c150b5a0fbc4c8801d81fa0a6a006c6a9000a182c267805909aa08840a9800d219643c4056920a801b135456c82f30c163ccc92a800d002f05c4054400d8d7e10048fd80110eea017c89a8440800f00ec572800727a60ecc5d9873d17722d9c00684d5170a132c02c400d9772054c7998bb6800f00140038acb17262ee433e8bb2800f00143058096800b00ec1848017000a1aa40008a45000e133c02c82f3023615242a3800d01d200742ff8dc50cb6495200ec6a92aee099c987807d005e00cc2d8820b032a4952006c6bb00010016000803b002e039c18480270a8e007c2048a44800700042a484d513260162000c0050006008c00a80010076007c0138423002e371c1848571005200747b680211e3d000e00280030046000401d8315002a0c248738221003e15c485780291efa3cac0b38f06800b00fc02c4003802a00040028027001a008c00f8017148a192c21a84231f4e3ea4307804d0cbe3db4001920c804f005c520400d8002005c002802701b204f400683790cbe010c00b80011f023cbc010c367145d003600b8001241a04f4063803b0046000400f8309004215c402c90011ef90016000803b001a174401382c30046000401d8173003e0574010857100b2439c68f90af19ee3cac0028f56804f000401380152aee0b7417e90c6804f005400084d680470004014802b005a000401d8045007e008c0138315002e284c5228a23252618f40d54027805a000401d814b004e29149498945240e28dc9c782b8804700fc02c8023095a137407b82e2804700fc0118058808b000468f8078807f0004039402b800200ec006c50100420162003c06309aa0162000c01500020164015887100760034003802d0152135401f802d0152011409d8bb2808b1aac15d856b0ade070ca58822a807f2eec31c8401271e038c946933524b63ccc5e040078002016400388710076007c11090e7215e00fc5da8b330ae23f0c7be817306ce262c795828d030900fe0008059003e21c46e3800d0846192c01f80fd09ba12c47d4403f803e00340008007005621c40c281e7131606444c440238d560a848008538801f1bc4647400d966e1a8401d8aed065e00ac5df88711786000402c800d04422ee4007802d0d5602a420081152a5a3d8c0e1856b1fea14da007cbb921ce08845e18dc7003e42bc21185711edd003659b8367195621c45e1800100b2439c5dc800d1b8e007c857805a801b000402c84d510e22f0c0158bbf0b2e2cdc350803b15da0cbc01680a905f21004547889909ca008c6458bc523f61f3c39a4001805621c4138803b002a0034016800f0026000426284c909a2133c5c6869d166e2efc57688db015232ac19783c70792165c20082f9113201dc54784e509ce1cb422680231916062c5e24023839e0412000cae517262ee44618bb3165e100417c8000801f21c40098023002a00ac438803b001e00de2678bbe804700343b6802d0982001c011803709922e3401f8fdf008a12f425c8f8100a63db42e9828d1e2d0116006869d006e001c260802d004613245c6803f1fbe15ac36488110f8621c4015876d00e2014c03f828f051a341c1fc804907d6180c2fc8876807f003456c803b017200b400a84c1005621c41e98e51027a095403881f907b2402461b80450092089c2498065007e027c21481cc809300b41f38d07052101160fc813d07a61aac01685ed0746443c29c4037801a00b45dc8023899e01a45c94019807606da006c015000e00ac438803b001a004c00c8ae51772) (ReplayFast.packedGroup 5 0x2c054400d801602a401e80071316261c4c4898f099e04ea005c0010a9200f401d802d000e001405c81b700b2439c17990af00160034075820d011258fc28d833104de07fa006c96713120f5c059898a801700042a4803d000e00ec4b383d7000602e40db89890c72016401690e7215e002c012822105e6028c0cd86bb00ad002e016814f0ede09ec3b881c5136d0026271803b0b2e1004060903515da4c7c3c54007800e002426a80590992096a004c6a9000a182c0008ad9001e00240168549001602742488207001a321484081190a2604c40ab92ce801b1aa4002860b001200b4007800b013a1244000854905e60204015923b079a49542588dc50a1e0b6405a400b80021524305800b05e602040208ccd05360f2c0358ca0801700042a4803b01720162004c00f001a001c00280010076002c26084cf002200242a38017018a024c83386cf0062382439540178002151c305803b002e4d9c86286cf0e56097470440178002151c260860b0926446404c872b064e0bf486f4009800a001c006800f0016130426780110076052c354860b15b200042a5801719260064103801b003a008414d817b00ce07440c480230916002406d8197033227cc01a4009889200240ed8201287a0d145fc40238d52341c8a295851b96340c070402182b61154704832713ee04940959066803b182c149829701f60c9a00dc60b04ba0e4c2ff4019a1ca051200bc60b000205f4108820f0e56115487982968023182c000809d190a42041fc939522120f9c2249341037e0a8c38f92c3299602543de81fd02ae272c58681890a8e04fc0ed904717f20784604400b801e1aa4002860b000e000401d805921ce0bcc008809d0046151c07490af24160c7c058812d2132372c00585f303ae02a40fe859300ba1eca008c05905e6003c002860b000200ec02080110a8e02040dd829a80230164179804121ce00ec0a580050c162b64006800701d2007406d84b1001217d43478047040208c2007c00d000e0014305800f0022006400d80a9002e05a200dc0050c16001c0068019005200ec07a80010042151c232901d003d0066000803b0a92006400d802182e6262200dc03b02e6082200cc0010a920062008c0010076133c5df80110a9202e2008c4cf0152005c547840100761904901813309c608f4228400f800e003c01b800500b200cc002860b004e00bc02c80e9040e439c85782f3001e3b141e9925507ea17d401c868f018e12ac02391790239003e013802f000a182c1e980010022152410b801b00b2439c07490af040e00841fa8039095602240079179010a047201cc0ad23621372010c0330009))) (q (ReplayFast.packedGroup 2 0x554822934f0ad612240b640038012147c000854b000e00143069173007a000a004c007003e55ec00280070c1a00b406b80010a8e173c862823f0db609ba003c001001a151c00f800b000e00040068547029e002400780131f2e2eea007c5710812108c0078bbe80132ed45d98009165d003e20090448017) (q (ReplayFast.packedGroup 1 0xec001854901ae02a411f84e302f6019c03285c90b9e53ac34785a907f240d43c58ad90f4200d40918189009e011c0d28059015e004c90184230d46) (ReplayFast.packedGroup 0 0x2a0014003860d236655ec004851f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35625 : (runProg 6 (evenMask 217) (s35625,get4 s35625 0) p35625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h75 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z765,(R Z5036 u112 112),Z765,Z765⟩,⟨(R u36 Z1726 36),(R Z5770 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2663,(R Z7172 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4280,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R (R Z5237 u32 32) u96 96),Z982,Z982⟩,⟨(R Z1949 u46 46),(R Z6731 u75 75),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2945 57),Z7389,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4558,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5378,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z6884 u75 75),Z2136,Z2136⟩,⟨Z3430,(R (R Z7557 u44 44) u82 82),Z3430,Z3430⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z4828 u32 32) u96 96),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R Z1393 u75 75),(R (R Z5599 u32 32) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2449 u112 112),(R Z6990 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3671,(R Z7793 u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3992,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z5077,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1771 36),(R Z5804 u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2758,(R (R Z7225 u52 52) u75 75),Z2758,Z2758⟩⟩,⟨⟨Z295,(R (R Z4370 u32 32) u96 96),Z295,Z295⟩,⟨Z1032,(R Z5270 u112 112),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6784,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7443,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z456,Z4636,Z456,Z456⟩,⟨(R Z1229 u96 96),(R Z5409 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2204,(R (R Z6903 u75 75) u82 82),Z2204,Z2204⟩,⟨Z3491,Z7615,Z3491,Z3491⟩⟩,⟨⟨Z635,Z4863,Z635,Z635⟩,⟨Z1484,(R (R Z5619 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u57 Z2522 57),(R Z7023 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3733,(R Z7825 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,(R (R Z5122 u32 32) u96 96),Z884,Z884⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z5844 u112 112) u120 120),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u62 Z2790 62),(R (R Z7270 u52 52) u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4439 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1075,(R Z5294 u112 112),Z1075,Z1075⟩,⟨Z2030,(R Z6814 u44 44),Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7487,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z485,(R Z4711 u120 120),Z485,Z485⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2241 u75 75),Z6925,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3534,Z7657,Z3534,Z3534⟩⟩,⟨⟨(R Z675 u46 46),Z4911,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u63 Z1566 63),(R (R Z5643 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2585,Z7059,Z2585,Z2585⟩,⟨Z3775,(R Z7848 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4202 u32 32) u96 96),Z162,Z162⟩,⟨Z954,(R (R Z5175 u112 112) u120 120),Z954,Z954⟩,⟨Z1908,Z6589,Z1908,Z1908⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7303 u44 44),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4460 u32 32) u96 96) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5343 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2083,Z6860,Z2083,Z2083⟩,⟨Z3357,(R Z7515 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z4777 u112 112),Z519,Z519⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5511 u32 32) u96 96),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6955 u44 44) u82 82),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3606,Z7771,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4981 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5734 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R (R Z7093 u52 52) u82 82),Z2642,Z2642⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u32 32),(R Z5044 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1744,(R Z5776 u120 120),Z1744,Z1744⟩,⟨Z2696,(R Z7197 u75 75),Z2696,Z2696⟩⟩,⟨⟨Z267,Z4292,Z267,Z267⟩,⟨Z1002,(R (R Z5241 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1957,(R Z6744 u44 44),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7396,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4594 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5386,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),Z6888,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3447,(R (R (R Z7562 u44 44) u52 52) u82 82),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R Z4832 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1408 28),(R (R Z5603 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2453 u127 127),Z7004,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3677,Z7800,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z5081 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z5817 u112 112),Z1803,Z1803⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7257 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4407,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z5274 u120 120),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z6789 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7459 u52 52),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z470,(R Z4659 u112 112),Z470,Z470⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5433 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2214 u44 44),(R Z6909 u75 75),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3501,Z7626,Z3501,Z3501⟩⟩,⟨⟨Z647,(R Z4876 u112 112),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7027 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7829 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z5141 u112 112),Z926,Z926⟩,⟨Z1871,(R Z5857 u120 120),Z1871,Z1871⟩,⟨(R u63 Z2827 63),(R (R Z7276 u52 52) u75 75),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5300 u120 120),Z1079,Z1079⟩,⟨(R u36 Z2041 36),Z6836,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7492 u82 82),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4738 u32 32) u96 96),Z489,Z489⟩,⟨Z1288,(R Z5478 u120 120),Z1288,Z1288⟩,⟨(R u124 Z2284 124),Z6931,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3550,Z7681,Z3550,Z3550⟩⟩,⟨⟨Z680,(R (R Z4924 u32 32) u96 96),Z680,Z680⟩,⟨(R u63 Z1572 63),(R Z5710 u112 112),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7066 u52 52),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨Z188,Z4212,Z188,Z188⟩,⟨Z966,(R Z5187 u120 120),Z966,Z966⟩,⟨Z1920,Z6677,Z1920,Z1920⟩,⟨Z2881,(R Z7339 u44 44),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z341 7),(R Z4526 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5347 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z6867 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3376,(R Z7519 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z551,Z4789,Z551,Z551⟩,⟨(R u28 Z1347 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2347 u125 125),(R Z6967 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3620,Z7775,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4985 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5740 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z7124 u44 44),Z2646,Z2646⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,Z5058,Z795,Z795⟩,⟨Z1757,Z5790,Z1757,Z1757⟩,⟨Z2719,(R (R Z7202 u75 75) u82 82),Z2719,Z2719⟩⟩,⟨⟨Z287,(R (R Z4318 u32 32) u96 96),Z287,Z287⟩,⟨(R (R Z1017 u82 82) u92 92),Z5258,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6756 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7410 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4610 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1186,Z5393,Z1186,Z1186⟩,⟨Z2171,Z6893,Z2171,Z2171⟩,⟨Z3454,(R Z7586 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z615,Z4849,Z615,Z615⟩,⟨Z1447,(R (R Z5609 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),Z7008,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3712,Z7809,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5096,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z5824,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2774 62),(R (R Z7261 u44 44) u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4430 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1058,Z5281,Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z6795 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R Z7470 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z477,Z4679,Z477,Z477⟩,⟨(R u57 Z1242 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z6916 u75 75),Z2223,Z2223⟩,⟨Z3514,(R Z7630 u52 52),Z3514,Z3514⟩⟩,⟨⟨Z652,(R (R Z4886 u112 112) u120 120),Z652,Z652⟩,⟨(R Z1499 u125 125),(R (R (R Z5629 u32 32) u96 96) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7033 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,(R Z7833 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4164 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z5151,Z942,Z942⟩,⟨Z1895,Z6273,Z1895,Z1895⟩,⟨(R u63 Z2836 63),(R (R Z7287 u44 44) u75 75),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4448 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R (R Z5314 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u36 Z2048 36),Z6851,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3322,(R Z7503 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z497,(R Z4748 u120 120),Z497,Z497⟩,⟨(R u28 Z1299 28),(R Z5489 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6938,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3581,(R Z7714 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4939 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),Z5717,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,Z3787⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4238,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z970,Z5198,Z970,Z970⟩,⟨Z1924,Z6705,Z1924,Z1924⟩,⟨(R (R Z2899 u52 52) u64 64),Z7352,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4536,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5366 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6875,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z7536 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R u28 Z558 28),(R Z4796 u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1367,Z5532,Z1367,Z1367⟩,⟨(R u63 Z2407 63),Z6976,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3649,(R Z7780 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),(R Z5005 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z7150 u52 52),Z2652,Z2652⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5069,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1761 u100 100),(R Z5796 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2743 u61 61),(R (R Z7212 u75 75) u82 82),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨(R Z1021 u92 92),Z5263,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1984 7),(R Z6761 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7433,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4624 u112 112),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1205,(R Z5399 u112 112),Z1205,Z1205⟩,⟨(R Z2186 u122 122),(R Z6897 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩,⟨⟨Z628,(R Z4856 u120 120),Z628,Z628⟩,⟨(R Z1469 u61 61),(R (R Z5613 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2512 57),(R Z7018 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R Z7814 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4071 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,(R (R Z5118 u32 32) u96 96),Z877,Z877⟩,⟨(R u36 Z1819 36),(R Z5838 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u62 Z2783 62),(R Z7265 u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4434 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1070,Z5287,Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z6803 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u124 Z3105 124),Z7482,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z481,(R Z4684 u120 120),Z481,Z481⟩,⟨(R u121 Z1270 121),Z5454,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u75 75),Z6920,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3524,(R Z7639 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z657,(R Z4895 u120 120),Z657,Z657⟩,⟨(R u62 Z1518 62),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2570,(R Z7038 u75 75),Z2570,Z2570⟩,⟨Z3762,(R (R Z7844 u44 44) u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4180 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,(R Z5162 u120 120),Z947,Z947⟩,⟨Z1900,(R Z6341 u52 52),Z1900,Z1900⟩,⟨Z2848,(R Z7293 u82 82),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4456 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R Z5324 u120 120),Z1105,Z1105⟩,⟨(R (R Z2079 u100 100) u120 120),Z6855,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3335,(R (R Z7508 u44 44) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z514,Z4770,Z514,Z514⟩,⟨Z1313,Z5499,Z1313,Z1313⟩,⟨Z2332,Z6945,Z2332,Z2332⟩,⟨Z3591,(R (R Z7728 u44 44) u52 52),Z3591,Z3591⟩⟩,⟨⟨Z705,(R Z4949 u120 120),Z705,Z705⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5725 u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2637 u52 52),(R Z7080 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4262 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5209 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z6723,Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z7367,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4542 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z5374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R (R Z6879 u44 44) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,(R (R Z7548 u44 44) u82 82),Z3424,Z3424⟩⟩,⟨⟨Z585,Z4808,Z585,Z585⟩,⟨(R Z1389 u92 92),(R Z5566 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2423,Z6981,Z2423,Z2423⟩,⟨Z3656,(R Z7789 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z751 71),Z5015,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5758 u120 120),Z1712,Z1712⟩,⟨Z2659,Z7164,Z2659,Z2659⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,(R Z5038 u112 112),Z771,Z771⟩,⟨(R u36 Z1728 36),(R (R Z5771 u112 112) u120 120),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2664,(R Z7173 u75 75),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4284,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5238 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1950 u46 46),Z6732,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2946 57),(R Z7390 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4580 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5379 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z6885,Z2145,Z2145⟩,⟨Z3443,(R Z7558 u82 82),Z3443,Z3443⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z4829 u32 32) u96 96),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u28 Z1396 28),(R (R Z5600 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6991,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3672,(R Z7794 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5078,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1773 36),Z5807,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2761,(R Z7227 u75 75),Z2761,Z2761⟩⟩,⟨⟨Z296,(R (R Z4371 u32 32) u96 96),Z296,Z296⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7456,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,(R Z4638 u120 120),Z459,Z459⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5412 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2207,(R Z6905 u75 75),Z2207,Z2207⟩,⟨Z3495,(R Z7619 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z641,(R Z4865 u120 120),Z641,Z641⟩,⟨Z1485,(R (R Z5620 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2530,Z7024,Z2530,Z2530⟩,⟨Z3735,Z7826,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R (R Z5123 u32 32) u96 96),Z887,Z887⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z5847 u112 112) u120 120),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u62 Z2792 62),(R Z7273 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R (R Z5295 u112 112) u120 120),Z1076,Z1076⟩,⟨(R u36 Z2031 36),(R Z6816 u52 52),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z3231 63),(R Z7488 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z486,(R Z4712 u120 120),Z486,Z486⟩,⟨(R u121 Z1279 121),(R Z5470 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2271 124),Z6926,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3545,(R Z7658 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R Z676 u46 46),Z4912,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u63 Z1568 63),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2586 u52 52),Z7060,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3776,(R (R Z7849 u44 44) u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4203 u32 32) u96 96),Z178,Z178⟩,⟨Z956,(R Z5180 u120 120),Z956,Z956⟩,⟨Z1909,Z6633,Z1909,Z1909⟩,⟨(R Z2874 u120 120),(R Z7308 u82 82),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4522,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5344 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6861 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z7516 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z546,Z4778,Z546,Z546⟩,⟨Z1341,(R (R Z5512 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6957 u52 52) u82 82),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3609,(R Z7772 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4982 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R (R Z5735 u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z7094 u82 82),Z2643,Z2643⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,Z5047,Z780,Z780⟩,⟨Z1746,Z5779,Z1746,Z1746⟩,⟨(R u124 Z2701 124),(R (R Z7198 u44 44) u75 75),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z268,Z4300,Z268,Z268⟩,⟨Z1003,(R (R Z5242 u32 32) u96 96),Z1003,Z1003⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6749 u75 75),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z7398 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4595 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5387 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6889,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3449,(R (R Z7563 u44 44) u82 82),Z3449,Z3449⟩⟩,⟨⟨Z602,(R (R Z4833 u32 32) u96 96),Z602,Z602⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R Z5604 u32 32) u96 96),(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,⟨Z2463,(R Z7005 u44 44),Z2463,Z2463⟩,⟨Z3707,(R Z7801 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5082,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5819 u112 112),Z1805,Z1805⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7258 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4412 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,Z5277,Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z6790,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7460,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z472,(R (R Z4662 u112 112) u120 120),Z472,Z472⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5434 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2217,(R Z6911 u75 75),Z2217,Z2217⟩,⟨Z3503,(R Z7627 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z649,Z4877,Z649,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5626 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7830 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4139 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,Z5142,Z938,Z938⟩,⟨Z1879,(R Z5863 u120 120),Z1879,Z1879⟩,⟨(R u63 Z2830 63),(R Z7278 u75 75),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4445 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1081,Z5303,Z1081,Z1081⟩,⟨(R u36 Z2042 36),(R Z6837 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7496 u82 82),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z490,Z4742,Z490,Z490⟩,⟨(R u28 Z1289 28),Z5483,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6932 u82 82),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3566,(R Z7701 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z683,Z4927,Z683,Z683⟩,⟨(R Z1574 u32 32),Z5712,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7068 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3783⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4220,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z967,Z5193,Z967,Z967⟩,⟨Z1921,Z6685,Z1921,Z1921⟩,⟨Z2882,(R Z7341 u52 52),Z2882,Z2882⟩⟩,⟨⟨(R u7 Z342 7),(R Z4527 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5348 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R (R Z7520 u52 52) u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u28 Z552 28),Z4791,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1349 28),(R (R Z5516 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2401,Z6968,Z2401,Z2401⟩,⟨Z3644,Z7777,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4986 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5743,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7146,Z2647,Z2647⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u96 96),(R (R Z5060 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1758,Z5791,Z1758,Z1758⟩,⟨Z2735,(R (R Z7203 u75 75) u82 82),Z2735,Z2735⟩⟩,⟨⟨Z288,(R (R Z4319 u32 32) u96 96),Z288,Z288⟩,⟨(R (R Z1018 u82 82) u92 92),Z5259,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6757 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7411,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4611 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,(R Z5394 u120 120),Z1195,Z1195⟩,⟨Z2177,Z6894,Z2177,Z2177⟩,⟨Z3455,Z7598,Z3455,Z3455⟩⟩,⟨⟨Z620,(R Z4852 u112 112),Z620,Z620⟩,⟨Z1449,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1449,Z1449⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7011,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3713,(R Z7810 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4038 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z859 u82 82),(R (R Z5102 u32 32) u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1815 u100 100),Z5828,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u62 Z2777 62),(R Z7262 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4431 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1060,(R Z5282 u120 120),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R Z6798 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),(R Z7472 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,Z4680,Z478,Z478⟩,⟨(R u57 Z1248 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6917,Z2226,Z2226⟩,⟨Z3517,Z7631,Z3517,Z3517⟩⟩,⟨⟨Z653,Z4890,Z653,Z653⟩,⟨(R u62 Z1507 62),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2550 121),(R Z7034 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3759,Z7834,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4168,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5152,Z943,Z943⟩,⟨Z1897,Z6329,Z1897,Z1897⟩,⟨Z2838,(R (R (R Z7288 u44 44) u52 52) u75 75),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4450 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1092,Z5318,Z1092,Z1092⟩,⟨(R u36 Z2049 36),(R Z6852 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3323,(R Z7505 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z499,(R (R Z4755 u32 32) u96 96),Z499,Z499⟩,⟨(R u28 Z1300 28),(R (R Z5491 u112 112) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6939,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3583,(R Z7723 u44 44),Z3583,Z3583⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4944,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5718 u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2632,Z7075,Z2632,Z2632⟩,Z3789⟩⟩,⟨⟨⟨Z194,Z4240,Z194,Z194⟩,⟨Z971,Z5200,Z971,Z971⟩,⟨Z1925,Z6713,Z1925,Z1925⟩,⟨(R (R Z2900 u52 52) u64 64),Z7362,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4539,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5367,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z6876 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,(R (R Z7537 u52 52) u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4800 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1378,(R Z5539 u120 120),Z1378,Z1378⟩,⟨(R u63 Z2409 63),(R Z6978 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3651,(R Z7785 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),Z5008,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5754 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z7154 u44 44),Z2655,Z2655⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5070 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1762 u100 100),(R Z5798 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2744 u61 61),(R Z7221 u75 75),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z292,(R Z4342 u112 112),Z292,Z292⟩,⟨(R (R Z1022 u82 82) u92 92),Z5264,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z6762 u52 52) u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7435,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨(R Z1207 u32 32),(R (R Z5400 u112 112) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6898,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3471,(R Z7603 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z629,Z4860,Z629,Z629⟩,⟨(R Z1470 u61 61),(R (R (R Z5614 u32 32) u96 96) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 Z2516 57),Z7019,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3719,(R Z7815 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4072 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R (R Z5119 u32 32) u96 96),Z879,Z879⟩,⟨(R u36 Z1822 36),(R Z5839 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 Z2786 62),(R Z7266 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4435 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,Z5288,Z1072,Z1072⟩,⟨(R u71 Z2022 71),(R (R Z6804 u52 52) u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 (R u124 Z3114 124) 128),(R Z7483 u44 44),(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z482,Z4696,Z482,Z482⟩,⟨(R u121 Z1271 121),Z5458,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u75 75),Z6921,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3528,(R Z7641 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z658,(R Z4898 u120 120),Z658,Z658⟩,⟨(R u62 Z1519 62),(R (R Z5638 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2581 u52 52),(R Z7044 u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3763,(R Z7845 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4192,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,(R Z5172 u112 112),Z948,Z948⟩,⟨Z1902,Z6345,Z1902,Z1902⟩,⟨Z2863,Z7298,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4457 u32 32) u96 96) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5327 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6857,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3351,(R (R Z7510 u52 52) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z515,(R (R Z4771 u32 32) u96 96),Z515,Z515⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z5500 u120 120),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2334,(R Z6950 u82 82),Z2334,Z2334⟩,⟨Z3594,(R Z7729 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4953 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u127 127),Z5728,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2638 u52 52),Z7081,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4263 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,Z5216,Z976,Z976⟩,⟨Z1940,Z6725,Z1940,Z1940⟩,⟨(R u57 Z2937 57),(R Z7368 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4543 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5375 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6881 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7549 u82 82),Z3425,Z3425⟩⟩,⟨⟨Z587,(R Z4810 u120 120),Z587,Z587⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5574 u120 120),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2438,Z6983,Z2438,Z2438⟩,⟨Z3663,Z7790,Z3663,Z3663⟩⟩,⟨⟨(R Z754 u75 75),(R Z5018 u120 120),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u36 Z1714 36),(R Z5761 u112 112),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2660,(R Z7165 u52 52),Z2660,Z2660⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z773,(R (R Z5039 u112 112) u120 120),Z773,Z773⟩,⟨Z1729,Z5774,Z1729,Z1729⟩,⟨Z2665,(R Z7179 u75 75),Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4286 u112 112),Z247,Z247⟩,⟨(R u28 Z987 28),(R (R Z5239 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,Z6733,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7391,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,Z4590,Z386,Z386⟩,⟨(R u71 Z1169 71),Z5382,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6886,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3445,(R Z7560 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z4830 u32 32) u96 96),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1397 28),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7002,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3674,(R Z7796 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3998 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z821 1),Z5079,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R Z5808 u120 120),Z1791,Z1791⟩,⟨Z2764,(R Z7239 u75 75),Z2764,Z2764⟩⟩,⟨⟨Z298,Z4392,Z298,Z298⟩,⟨Z1046,Z5272,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7457 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z467,(R Z4640 u120 120),Z467,Z467⟩,⟨(R Z1231 u120 120),(R (R Z5418 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2210 u44 44),(R Z6906 u75 75),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3498,(R Z7623 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z644,Z4868,Z644,Z644⟩,⟨Z1487,(R (R Z5621 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z7025 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7827 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z890,(R (R (R Z5124 u32 32) u96 96) u120 120),Z890,Z890⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5853,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2825,(R (R Z7274 u44 44) u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨(R u36 Z2035 36),Z6832,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7489 u82 82),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z487,Z4734,Z487,Z487⟩,⟨(R u121 Z1280 121),(R Z5474 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z6928 u44 44),Z2272,Z2272⟩,⟨Z3546,Z7659,Z3546,Z3546⟩⟩,⟨⟨(R Z677 u46 46),(R Z4914 u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u63 Z1569 63),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2589,Z7061,Z2589,Z2589⟩,⟨Z3778,(R Z7850 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4204 u32 32) u96 96),Z181,Z181⟩,⟨Z958,Z5183,Z958,Z958⟩,⟨Z1914,Z6653,Z1914,Z1914⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7309 u82 82),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4523,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6865 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7517 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z547,Z4780,Z547,Z547⟩,⟨(R u28 Z1342 28),(R (R Z5513 u32 32) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6962,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3611,Z7773,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4983 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R Z7103 u44 44),Z2644,Z2644⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z783 u32 32),(R Z5048 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1755,(R Z5780 u120 120),Z1755,Z1755⟩,⟨(R u124 Z2707 124),(R Z7199 u75 75),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z269,(R Z4304 u120 120),Z269,Z269⟩,⟨Z1006,(R (R Z5243 u32 32) u96 96),Z1006,Z1006⟩,⟨(R Z1973 u118 118),(R Z6753 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2957 121),(R (R Z7407 u44 44) u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5390 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6890,Z2164,Z2164⟩,⟨Z3451,(R (R Z7566 u52 52) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z605,(R (R Z4834 u32 32) u96 96),Z605,Z605⟩,⟨(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R u28 Z1417 28) u32 32) u60 60)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7006,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3708,(R Z7806 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4022 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5084,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R (R Z5820 u112 112) u120 120),Z1808,Z1808⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7259 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4426 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,(R Z5278 u112 112),Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z6791 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7463,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z473,(R (R Z4663 u112 112) u120 120),Z473,Z473⟩,⟨Z1235,(R (R Z5435 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2220,(R Z6912 u75 75),Z2220,Z2220⟩,⟨Z3505,(R (R Z7628 u44 44) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z650,Z4879,Z650,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5627 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z7030,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,Z7831,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4140 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R Z5145 u120 120),Z940,Z940⟩,⟨Z1893,Z6029,Z1893,Z1893⟩,⟨(R u63 Z2833 63),(R (R Z7283 u44 44) u75 75),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4446 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R Z5304 u120 120),Z1082,Z1082⟩,⟨Z2044,Z6848,Z2044,Z2044⟩,⟨Z3318,(R (R Z7497 u44 44) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z491,Z4743,Z491,Z491⟩,⟨(R u28 Z1290 28),Z5484,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2295,Z6933,Z2295,Z2295⟩,⟨Z3570,Z7704,Z3570,Z3570⟩⟩,⟨⟨Z689,Z4932,Z689,Z689⟩,⟨Z1590,Z5713,Z1590,Z1590⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7071,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3784⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4226 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z968,(R (R Z5195 u32 32) u96 96),Z968,Z968⟩,⟨Z1922,(R Z6689 u44 44),Z1922,Z1922⟩,⟨Z2888,(R Z7349 u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R Z4528 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z6872 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,(R Z7534 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u28 Z554 28),Z4793,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1351 28),(R (R Z5517 u32 32) u96 96),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2402,Z6973,Z2402,Z2402⟩,⟨Z3645,(R Z7778 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4987 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5744 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z7147,Z2648,Z2648⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u112 112),(R Z5066 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1759 u100 100),Z5792,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2740 u61 61),(R (R Z7204 u75 75) u82 82),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z289,(R (R Z4320 u32 32) u96 96),Z289,Z289⟩,⟨(R Z1019 u82 82),(R Z5261 u112 112),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1977,(R Z6759 u75 75),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7419 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4612 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R Z5397 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6895,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3456,Z7599,Z3456,Z3456⟩⟩,⟨⟨Z625,Z4853,Z625,Z625⟩,⟨Z1450,(R (R Z5611 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2507,(R Z7012 u44 44),Z2507,Z2507⟩,⟨Z3715,(R Z7812 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4060,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R (R Z5116 u32 32) u96 96),Z873,Z873⟩,⟨(R Z1816 u100 100),(R Z5829 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u62 Z2780 62),(R (R Z7263 u52 52) u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4432 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1064,(R Z5285 u112 112),Z1064,Z1064⟩,⟨(R u71 Z2018 71),(R Z6801 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u124 Z3102 124) 128),(R Z7479 u44 44),(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z479,(R Z4681 u120 120),Z479,Z479⟩,⟨(R u121 Z1265 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R Z6918 u82 82),Z2232,Z2232⟩,⟨Z3519,Z7634,Z3519,Z3519⟩⟩,⟨⟨Z654,(R Z4891 u120 120),Z654,Z654⟩,⟨(R u62 Z1509 62),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2551 121),Z7035,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3760,(R Z7835 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4172,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z944,(R Z5154 u120 120),Z944,Z944⟩,⟨Z1898,(R Z6333 u44 44),Z1898,Z1898⟩,⟨(R u63 Z2839 63),(R Z7291 u75 75),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4451 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1100,Z5321,Z1100,Z1100⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6853,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3325,(R Z7506 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z500,Z4768,Z500,Z500⟩,⟨(R u28 Z1302 28),Z5495,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6940,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3586,Z7726,Z3586,Z3586⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4946,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5721,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2634 u52 52),Z7077,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4244 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z972 28),(R Z5201 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z6715,Z1928,Z1928⟩,⟨(R (R Z2904 u52 52) u64 64),Z7365,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4540,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5370 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z6877,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3390,(R Z7541 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u28 Z563 28),Z4804,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1385,Z5545,Z1385,Z1385⟩,⟨(R u63 Z2411 63),Z6979,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3653,(R Z7787 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z745 71),(R Z5009 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z7158,Z2657,Z2657⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3979,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z810 u96 96) u112 112),Z5073,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1764 u100 100),(R (R Z5799 u112 112) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2745 u61 61),(R (R Z7223 u44 44) u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1023,(R Z5265 u120 120),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7440 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z452,Z4634,Z452,Z452⟩,⟨Z1209,(R Z5405 u120 120),Z1209,Z1209⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6899 u52 52),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3472,(R Z7608 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z631,(R Z4861 u112 112),Z631,Z631⟩,⟨(R Z1472 u61 61),(R (R Z5617 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2518 57),Z7021,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3721,(R Z7823 u44 44),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R (R (R Z5120 u32 32) u96 96) u112 112),Z882,Z882⟩,⟨(R u36 Z1825 36),(R (R Z5840 u112 112) u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u62 Z2787 62),(R Z7267 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4437 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1073,(R Z5289 u120 120),Z1073,Z1073⟩,⟨(R u71 Z2023 71),Z6807,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z7484 u44 44) u52 52),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z483,(R Z4700 u120 120),Z483,Z483⟩,⟨(R u121 Z1274 121),Z5459,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2239 u75 75),Z6923,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3531,Z7655,Z3531,Z3531⟩⟩,⟨⟨Z663,Z4906,Z663,Z663⟩,⟨(R u62 Z1520 62),(R (R Z5639 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2582 u52 52),(R (R Z7049 u44 44) u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3764,(R Z7846 u52 52),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,Z4200,Z141,Z141⟩,⟨Z950,(R Z5173 u112 112),Z950,Z950⟩,⟨Z1903,Z6457,Z1903,Z1903⟩,⟨Z2864,Z7299,Z2864,Z2864⟩⟩,⟨⟨Z334,(R (R (R Z4458 u32 32) u96 96) u120 120),Z334,Z334⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5341 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6858,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3353,(R Z7513 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z517,Z4774,Z517,Z517⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5503 u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2336,(R Z6952 u82 82),Z2336,Z2336⟩,⟨Z3595,Z7731,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4966 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5729 u120 120),Z1659,Z1659⟩,⟨Z2639,(R Z7090 u82 82),Z2639,Z2639⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4272,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z5222 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1945 u46 46),Z6726,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2939 57),(R Z7375 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4544 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6882,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7551 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z590,(R (R Z4813 u32 32) u96 96),Z590,Z590⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5581 u120 120),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2440,Z6985,Z2440,Z2440⟩,⟨Z3665,(R Z7791 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z758,Z5025,Z758,Z758⟩,⟨(R u36 Z1723 36),Z5764,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2661,Z7166,Z2661,Z2661⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z776,Z5042,Z776,Z776⟩,⟨Z1743,Z5775,Z1743,Z1743⟩,⟨(R u124 Z2694 124),(R Z7193 u75 75),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z262,(R Z4288 u112 112),Z262,Z262⟩,⟨(R Z993 u52 52),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1954,Z6739,Z1954,Z1954⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7392 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,Z4591,Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z5383 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6887 u82 82),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3446,(R (R Z7561 u44 44) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R Z598 u92 92),(R (R (R Z4831 u32 32) u96 96) u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1402 28),(R (R Z5602 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7003,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3675,(R Z7799 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3999 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5080,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,(R Z5811 u120 120),Z1802,Z1802⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7244 u44 44) u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4396 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,Z5273,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7458,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z469,(R Z4656 u112 112),Z469,Z469⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5432 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2212 u44 44),(R Z6908 u75 75),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3500,(R Z7625 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z646,(R Z4869 u112 112),Z646,Z646⟩,⟨Z1490,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1490,Z1490⟩,⟨(R u121 Z2538 121),Z7026,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R (R Z7828 u44 44) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5138,Z917,Z917⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5854 u120 120),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2826,(R Z7275 u75 75),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,Z5299,Z1078,Z1078⟩,⟨Z2038,(R Z6835 u44 44),Z2038,Z2038⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7490 u82 82),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z488,Z4735,Z488,Z488⟩,⟨Z1282,Z5475,Z1282,Z1282⟩,⟨(R u124 Z2278 124),Z6929,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3547,(R Z7678 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R u63 Z1571 63),Z5708,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7064 u44 44),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3780,(R Z7852 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z184,Z4210,Z184,Z184⟩,⟨Z964,(R Z5184 u120 120),Z964,Z964⟩,⟨Z1919,(R Z6673 u44 44),Z1919,Z1919⟩,⟨(R (R Z2876 u120 120) u127 127),Z7329,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4524,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5346 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6866,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3375,(R (R Z7518 u44 44) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4786 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1346 28),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6965,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3613,(R Z7774 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7109,Z2645,Z2645⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z785,(R Z5051 u120 120),Z785,Z785⟩,⟨Z1756,(R Z5783 u120 120),Z1756,Z1756⟩,⟨(R (R Z2715 u100 100) u120 120),(R (R Z7200 u52 52) u75 75),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4317 u32 32) u96 96),Z270,Z270⟩,⟨Z1015,(R (R (R Z5244 u32 32) u96 96) u120 120),Z1015,Z1015⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6755 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7408 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4607,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨Z2166,Z6892,Z2166,Z2166⟩,⟨Z3452,(R Z7584 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z609,(R (R (R Z4835 u32 32) u96 96) u120 120),Z609,Z609⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R Z5608 u32 32) u96 96),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7007 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3710,(R Z7808 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4024 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z5089 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z5823,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2771 u125 125),(R Z7260 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4427 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1056,Z5279,Z1056,Z1056⟩,⟨(R u71 Z2012 71),(R Z6793 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3058 121),(R Z7464 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z476,(R (R Z4664 u112 112) u120 120),Z476,Z476⟩,⟨(R u57 Z1239 57),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,(R (R Z6913 u44 44) u75 75),Z2221,Z2221⟩,⟨Z3506,(R Z7629 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z651,(R Z4883 u112 112),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5628 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7031 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,(R Z7832 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4155,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,(R Z5150 u112 112),Z941,Z941⟩,⟨Z1894,(R Z6213 u75 75),Z1894,Z1894⟩,⟨(R u63 Z2834 63),(R (R Z7285 u52 52) u75 75),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4447 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1087,(R Z5307 u120 120),Z1087,Z1087⟩,⟨(R u36 Z2047 36),Z6849,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3321,(R (R Z7499 u52 52) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z492,Z4745,Z492,Z492⟩,⟨(R u28 Z1291 28),(R Z5488 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2310,Z6937,Z2310,Z2310⟩,⟨Z3575,(R Z7708 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R Z699 u94 94),Z4933,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1591,(R Z5714 u120 120),Z1591,Z1591⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z7073,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,Z3786⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4228 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z969,Z5197,Z969,Z969⟩,⟨Z1923,(R Z6701 u52 52),Z1923,Z1923⟩,⟨Z2894,Z7350,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z344 7),Z4532,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5363,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z6874 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,(R (R Z7535 u44 44) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z557,Z4795,Z557,Z557⟩,⟨Z1358,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1358,Z1358⟩,⟨(R u63 Z2404 63),Z6975,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3647,Z7779,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z5747 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7148 u44 44),Z2649,Z2649⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z5067,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1760 u100 100),(R Z5793 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2741 u61 61),(R (R Z7206 u75 75) u82 82),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z290,Z4330,Z290,Z290⟩,⟨(R (R Z1020 u82 82) u92 92),Z5262,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z6760 u44 44) u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7425,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4623 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1204 u32 32),(R Z5398 u112 112),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6896,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3458,(R Z7601 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z626,Z4855,Z626,Z626⟩,⟨Z1461,(R (R Z5612 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R (R Z7813 u44 44) u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4070 u32 32) u96 96),Z35,Z35⟩,⟨Z875,(R (R Z5117 u32 32) u96 96),Z875,Z875⟩,⟨Z1817,(R Z5832 u120 120),Z1817,Z1817⟩,⟨(R u62 Z2781 62),(R Z7264 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4433 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1067,Z5286,Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R (R Z6802 u44 44) u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u124 Z3103 124) 128),(R Z7481 u52 52),(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z480,(R Z4683 u120 120),Z480,Z480⟩,⟨(R u121 Z1268 121),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,Z6919,Z2236,Z2236⟩,⟨Z3522,Z7636,Z3522,Z3522⟩⟩,⟨⟨Z655,Z4894,Z655,Z655⟩,⟨(R u62 Z1510 62),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2560,(R Z7036 u52 52),Z2560,Z2560⟩,⟨Z3761,(R Z7843 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4176,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,(R Z5158 u112 112),Z945,Z945⟩,⟨Z1899,Z6337,Z1899,Z1899⟩,⟨(R u63 Z2843 63),(R (R Z7292 u52 52) u75 75),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4455 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1101,Z5323,Z1101,Z1101⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6854 u52 52),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3326,(R Z7507 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨Z1305,(R Z5496 u120 120),Z1305,Z1305⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6942 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7727 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4947,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5722 u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2635 u52 52),(R Z7078 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4260,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z5205 u120 120),Z973,Z973⟩,⟨Z1931,Z6716,Z1931,Z1931⟩,⟨(R u57 Z2935 57),(R Z7366 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4541 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z6878 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,(R (R Z7542 u44 44) u82 82),Z3422,Z3422⟩⟩,⟨⟨Z583,(R Z4806 u112 112),Z583,Z583⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5548 u120 120),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u63 Z2413 63),(R Z6980 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3654,Z7788,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z746 71),Z5013,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5757,Z1706,Z1706⟩,⟨Z2658,(R Z7163 u44 44),Z2658,Z2658⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5075 u32 32) u96 96),Z811,Z811⟩,⟨Z1765,Z5803,Z1765,Z1765⟩,⟨Z2757,(R Z7224 u75 75),Z2757,Z2757⟩⟩,⟨⟨Z294,(R (R Z4369 u32 32) u96 96),Z294,Z294⟩,⟨Z1027,Z5268,Z1027,Z1027⟩,⟨(R u7 Z1990 7),(R Z6777 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7442 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z453,Z4635,Z453,Z453⟩,⟨Z1220,Z5408,Z1220,Z1220⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,⟨Z3473,(R Z7614 u44 44),Z3473,Z3473⟩⟩,⟨⟨Z632,Z4862,Z632,Z632⟩,⟨(R Z1473 u61 61),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2521 57),Z7022,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3722,Z7824,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4108,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R (R Z5121 u32 32) u96 96),Z883,Z883⟩,⟨(R u36 Z1831 36),(R Z5843 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 Z2789 62),(R (R Z7268 u44 44) u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4438 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1074,(R Z5292 u112 112),Z1074,Z1074⟩,⟨Z2024,Z6813,Z2024,Z2024⟩,⟨(R u62 Z3192 62),(R Z7485 u44 44),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z484,(R Z4709 u120 120),Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5461 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2240 u75 75),Z6924,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3533,(R Z7656 u44 44),Z3533,Z3533⟩⟩,⟨⟨Z664,(R (R Z4908 u32 32) u96 96),Z664,Z664⟩,⟨Z1553,(R (R (R Z5640 u32 32) u96 96) u120 120),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R Z7054 u82 82),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3773,Z7847,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4201 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z952,(R Z5174 u112 112),Z952,Z952⟩,⟨Z1905,Z6581,Z1905,Z1905⟩,⟨(R (R Z2872 u120 120) u127 127),Z7300,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4459 u32 32) u96 96) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5342 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6859 u44 44),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3355,(R Z7514 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z518,Z4776,Z518,Z518⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5510 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2339,(R Z6953 u82 82),Z2339,Z2339⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4980 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5732 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R (R Z7091 u44 44) u82 82),Z2640,Z2640⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4276,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z5236 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1948 u46 46),(R Z6727 u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2940 57),Z7380,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4556,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5377,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,(R Z6883 u52 52),Z2131,Z2131⟩,⟨Z3428,(R Z7552 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z4827 u32 32) u96 96),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5598 u32 32) u96 96),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6988 u44 44),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3670,(R (R Z7792 u44 44) u52 52),Z3670,Z3670⟩⟩,⟨⟨Z762,(R Z5026 u120 120),Z762,Z762⟩,⟨(R u36 Z1724 36),(R Z5768 u112 112),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2662,(R Z7167 u44 44),Z2662,Z2662⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35625 ok35625)
