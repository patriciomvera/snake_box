import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 8265096193911231774748) (lf 12013838499) (lf 12013838499)) (node (lf 936861435992506508) (lf 1080980467258097748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 98965107228724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1130493675550572552) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 7453340372176197894166) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 136348502573176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228309031) (lf 1116991672091082804) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701911) (lf 1130500274231050272) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 8560289142783976652842) (lf 3178761) (lf 3178761))) (node (node (lf 972865490711117960) (lf 8412679151501408124952) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125908377247941) (lf 1116994970223067194) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 1130531063778312272) (lf 61029808136231) (lf 61029808136231)) (lf 3211583))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 8634085118581622439964) (lf 12148121765) (lf 12148121765)) (node (lf 14966989007) (lf 1053965465221333082) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 8560027917512914272268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385055) (lf 1035940071326973963) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 8264979113515059462196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 1130500272888872972) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 8781695096670051434518) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 774702704831594520) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 116554273030198) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 1130507971215212582) (lf 6510338081) (lf 6510338081)) (node (lf 3178773) (lf 1044957166320730182) (lf 3178773) (lf 3178773))) (node (node (lf 12483518610) (lf 9150593950447406153752) (lf 12483518610) (lf 12483518610)) (node (lf 14564237449) (lf 1008918473160212556) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642343) (lf 5903633718300100444168) (lf 66528037642343) (lf 66528037642343)) (lf 3260747))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 8264952087519248678956) (lf 11879637157) (lf 11879637157)) (node (lf 16174948559) (lf 8486529217773582450784) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792661942320) (lf 8191029990041315360788) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 1035945568885194763) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 8486457135990288580660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622509721) (lf 1130517865612050452) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410315284712) (lf 8560054952304818077732) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 963853893275631750) (lf 918817891968008216) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17248542881) (lf 131948912263222) (lf 17248542881) (lf 17248542881)) (node (lf 1859683) (lf 1130531061228175402) (lf 1859683) (lf 1859683)) (lf 3244321)) (node (node (lf 87971467526284) (lf 810733698457960476) (lf 87971467526284) (lf 87971467526284)) (node (lf 58829979639883) (lf 8855473095452583051340) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016101) (lf 720650711867850760) (lf 16712016101) (lf 16712016101)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 918828891043889196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 8633995055385167888428) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430150867) (lf 8855491124144743727206) (lf 14430150867) (lf 14430150867)) (node (lf 8892402629997261095088) (lf 8560009908611962896406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812127763) (lf 123154363039840) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8412724202890844700724) (lf 3959873587) (lf 3959873587)) (node (lf 6107521051) (lf 1130491477735243802) (lf 6107521051) (lf 6107521051)) (node (lf 1720444884026638398) (lf 8191291208715307974694) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214797321) (lf 918817892907712536) (lf 2214797321) (lf 2214797321)) (node (lf 1017928978064244931) (lf 126452293746742) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339076) (lf 138001863196740) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178801)) (node (node (lf 10625756950164884619280) (lf 1080949679992520732) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436448843) (lf 116556688998484) (lf 5436448843) (lf 5436448843)) (node (lf 131407411962059) (lf 7674611221371986198536) (lf 131407411962059) (lf 131407411962059)) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 8855392004271011168284) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1035945568885227606) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 9060433974) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 918833285130797108) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232641372183) (lf 137997836664840) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 8560145016600784257046) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 7822122132363240767512) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421721) (lf 1008908577555300406) (lf 3691421721) (lf 3691421721)) (node (lf 105785658228184424664121374) (lf 1130517866417356832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 8560262124484747264048) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 9150548914451132366872) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172895966150788) (lf 8855473085556978401338) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777063) (lf 1130531064717836382) (lf 131407277777063) (lf 131407277777063)) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 810731504870522904) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281669) (lf 8486529180390187106332) (lf 15369281669) (lf 15369281669)) (node (lf 16040845519) (lf 1117018059967332442) (lf 16040845519) (lf 16040845519)) (node (lf 131957436268774) (lf 7969786150348663422988) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 7896125296833490157620) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 1130517865075179532) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 8191327230915257237530) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 7527082313574408159256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998013082) (lf 1053958868151468086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 1130522264866586662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8560289160376162697290) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 9150611964845915668504) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077577) (lf 1080976068271882316) (lf 15638077577) (lf 15638077577)) (node (lf 1621361844068098150) (lf 7010438362724686807048) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 918820094950866972) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 94564040228908) (lf 15637815463) (lf 15637815463)) (node (lf 132506252353741) (lf 8855473106447699329120) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 999880487445512212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456909) (lf 123154362794074) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 954862085505450036) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 1103469879702585366) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056427) (lf 8560262117887677497380) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768341) (lf 1008889885857595416) (lf 18143619768341) (lf 18143619768341)) (node (lf 17181425824) (lf 1035951066443415606) (lf 17181425824) (lf 17181425824)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (lf 3195173)) (node (node (lf 6375612447) (lf 8264952078723155656732) (lf 6375612447) (lf 6375612447)) (node (lf 113813212455107) (lf 8265105231896812109908) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712081641) (lf 8560009900915381501960) (lf 16712081641) (lf 16712081641)) (lf 3457381))) (node (node (node (lf 1122437) (lf 98965106638900) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 7896161321232462676012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1080990362862747750) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7231871356900223533078) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1117018060974129252) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 745557) (lf 1130500273828397082) (lf 745557) (lf 745557)) (node (lf 17248952545) (lf 8781650069469870669862) (lf 17248952545) (lf 17248952545))) (node (node (lf 84628054144109948558278664) (lf 9150503878454858579992) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940561512599404548) (lf 131949851967542) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307766132901) (lf 138002668585030) (lf 130307766132901) (lf 130307766132901)) (lf 3309873)) (node (node (lf 123705863938193) (lf 8264979100320919928860) (lf 123705863938193) (lf 123705863938193)) (node (lf 5167996941) (lf 8855446078252865290324) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234498250) (lf 999873890375745544) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1026906483659063324) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 117656200626262) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 8559955859918876213260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918820095555379332) (lf 128651921014838) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292621) (lf 1026919677798301748) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631447) (lf 1130534357481406472) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040053) (lf 999881586957139990) (lf 2040053) (lf 2040053))) (node (node (lf 99516339658901) (lf 8633778871607937433624) (lf 99516339658901) (lf 99516339658901)) (node (lf 171527438237720) (lf 954875276826345526) (lf 171527438237720) (lf 171527438237720)) (node (lf 123160269340878) (lf 1130507971080994852) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244301) (lf 8560262132181328658494) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 1053925882802683928) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736546106338197510) (lf 1080966173606936634) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394278) (lf 6124949611188743929864) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 9150620974244193681436) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632502292496) (lf 1117019159478976602) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407344877774) (lf 8191327223218675843084) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1187857) (lf 1080980467862077524) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8486421107193269551156) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 1130488178797658132) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 8560036935707285307424) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830836387863) (lf 8264952076524132401176) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823216705583) (lf 117653784674358) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 1130500274902138922) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490073) (lf 8781650096957661364312) (lf 3490073) (lf 3490073))) (node (node (lf 88521223397525) (lf 9150638986443679940632) (lf 88521223397525) (lf 88521223397525)) (node (lf 127557309071496) (lf 8486511192379956658252) (lf 127557309071496) (lf 127557309071496)) (node (lf 15638257893) (lf 7969669054559328321544) (lf 15638257893) (lf 15638257893)) (lf 3391835))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 1116987273641377836) (lf 15637717129) (lf 15637717129)) (node (lf 15101206673) (lf 9150639026026098540640) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363505) (lf 7674539171474529533974) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940553) (lf 131950455947354) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 963869284760207412) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026649) (lf 1130500273559961622) (lf 136903762026649) (lf 136903762026649)) (node (lf 2105589) (lf 855775193363628070) (lf 2105589) (lf 2105589))) (node (node (lf 2214797335) (lf 1080947480969265176) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 123153758814262) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1130511271360757822) (lf 15772475619) (lf 15772475619)) (lf 3260711)) (node (node (lf 4228112407) (lf 810733703289798684) (lf 4228112407) (lf 4228112407)) (node (lf 1053955576194228418) (lf 9150548947436481200212) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 738665110377365512) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 221195) (lf 98965106933812) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 963864884297777196) (lf 129205167022243) (lf 129205167022243)) (node (lf 5973385285) (lf 1117024657439916144) (lf 5973385285) (lf 5973385285)) (node (lf 2023669) (lf 8191102048734865047574) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1080990363466727526) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 9150611980239078457396) (lf 3557072917) (lf 3557072917)) (node (lf 794701) (lf 1130514567479771162) (lf 794701) (lf 794701)) (node (lf 3195139) (lf 936842186350706730) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 8412670144302153367576) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747289283) (lf 8265096210403906191418) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 138004682096710) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565)) (node (node (lf 15100813457) (lf 918820091930968092) (lf 15100813457) (lf 15100813457)) (node (lf 130306155323595) (lf 8855464092651374805076) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444022773874507946) (lf 8560289124092278980616) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 1116978477548650524) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 9150666042126304673878) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 7010438364923710062604) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385041) (lf 1035930177937129530) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 1116991671687888948) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108004270019068054) (lf 1130491476795719692) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023543) (lf 8560262110191096102934) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 774702702415675416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629402) (lf 1035940071326974006) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967029966) (lf 1130525563267301412) (lf 14967029966) (lf 14967029966)) (node (lf 3244303) (lf 1071967769371164742) (lf 3244303) (lf 3244303))) (node (node (lf 102265051635858) (lf 8412724187497681911832) (lf 102265051635858) (lf 102265051635858)) (node (lf 14564335813) (lf 8855392030659290234956) (lf 14564335813) (lf 14564335813)) (node (lf 1108016365720846502) (lf 6051198663690790535176) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 1026904286984699928) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 1080949680932519964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448525) (lf 128651317035098) (lf 14027448525) (lf 14027448525)) (node (lf 62129856716849) (lf 7010438369321756573716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 1008923973335646294) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 7896161325630509187124) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 1130500273425743892) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121032793) (lf 8560262115688654241824) (lf 8121032793) (lf 8121032793))) (node (node (lf 84023517546404981246148614) (lf 8855247886883911794712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11732696719070564040734) (lf 123151745499190) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976446263456) (lf 1130514568553513002) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277083)) (node (node (lf 720662262378037388) (lf 7527046286976412385308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 1008918475173527628) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 6051252706886319079432) (lf 16712016103) (lf 16712016103)) (lf 3277151))) (node (node (node (lf 1237127) (lf 1080949681536499740) (lf 1237127) (lf 1237127)) (node (lf 127554490237064) (lf 918828888023990316) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728595) (lf 1117015861346893920) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 720658408449245206) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7674638256168252833928) (lf 1035951068658057312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 1053941275965472820) (lf 16174686353) (lf 16174686353)) (node (lf 9150593986187843240088) (lf 1130517865746268182) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 69826438225983) (lf 8191237165519779430438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619751945) (lf 837753099614896152) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 1117018059967332406) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 1130522266477199422) (lf 15772442787) (lf 15772442787)) (lf 3195179)) (node (node (lf 53328528777241) (lf 1008892084880850972) (lf 53328528777241) (lf 53328528777241)) (node (lf 128656552321218) (lf 1035944469373599828) (lf 128656552321218) (lf 128656552321218)) (node (lf 1630361895557480490) (lf 747672309632122888) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 24740957888517) (lf 1035926877187244043) (lf 24740957888517) (lf 24740957888517)) (node (lf 1053944578930204834) (lf 1008900880974168108) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1098997070630109332) (lf 1130485978969063432) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007219) (lf 765694404723032086) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 126452897923174) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751380) (lf 8855491096656953032756) (lf 134152566751380) (lf 134152566751380)) (node (lf 630813) (lf 1130531060154433562) (lf 630813) (lf 630813)) (node (lf 3326211) (lf 8781587021274110623786) (lf 3326211) (lf 3326211))) (node (node (lf 720660063086346376) (lf 9150539907251877609496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13758931077) (lf 1008908577555562554) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 1130531063375659082) (lf 61029942616135) (lf 61029942616135)) (lf 3359035)) (node (node (lf 2885984291) (lf 8855355975473992138780) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 8855491114249139077204) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 5903624713299868942348) (lf 15906726061) (lf 15906726061)) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 1062963875027697804) (lf 1117009264277127252) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 7010429357724455305228) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098442) (lf 112159246352438) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 1053936879261270060) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 1130494775062216712) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 7674701301061115166742) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657363) (lf 6641530511643681980440) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309015) (lf 918836583665713206) (lf 4228309015) (lf 4228309015)) (node (lf 53332690001951) (lf 1130507970812559392) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 8560172052492199690288) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 8486466127796380549144) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 102263037837370) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 1130534362313244752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244351))) (node (node (node (lf 1335443) (lf 126452897726475) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 8855446047466539712540) (lf 15369347237) (lf 15369347237)) (node (lf 16040730831) (lf 1080987063388209242) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058063) (lf 7969759128750899150860) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647199) (lf 1117004866834595916) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 8633913994989921583156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 1130507969470382092) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 8560009910810986151962) (lf 8523800679) (lf 8523800679))) (node (node (lf 6641530511650192507012) (lf 8264916047727113371672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015911211163) (lf 1008922871206674486) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 137999849930790) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 1071978764487606342) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1008889887871205400) (lf 1286173) (lf 1286173)) (node (lf 15637979273) (lf 1026932871938129996) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642341) (lf 6051207670890045292552) (lf 66528037642341) (lf 66528037642341)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 83571944439832) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 9150395803058917769260) (lf 11208532105) (lf 11208532105)) (node (lf 15101206733) (lf 8855464099248444571744) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792259289136) (lf 8560009907512451268628) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497424) (lf 8634031088580233429044) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16711885015) (lf 1130525562193559572) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284696) (lf 7969786163542802956324) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117657945956486) (lf 954846689523843096) (lf 117657945956486) (lf 117657945956486)) (node (lf 17248428193) (lf 136347495645238) (lf 17248428193) (lf 17248428193)) (node (lf 6913040483) (lf 1130534359763107882) (lf 6913040483) (lf 6913040483)) (lf 3277089)) (node (node (lf 2214846491) (lf 7527082315773431414812) (lf 2214846491) (lf 2214846491)) (node (lf 58829979607107) (lf 9150621000632472748108) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712016101) (lf 7674566185375712411656) (lf 16712016101) (lf 16712016101)) (lf 3375461))) (node (node (node (lf 1188959098322862084) (lf 1008900883591462956) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 8855355984270085161004) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 9150639029324633423974) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107209818288) (lf 6125057705276382412822) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10134659219) (lf 1035953267681312868) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 8486511179185817124916) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018097) (lf 8191327237512327004198) (lf 17249018097) (lf 17249018097))) (node (node (lf 48930482233353) (lf 8265060162915189489688) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 1080992560946430006) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 1130517868833275972) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211569)) (node (node (lf 10805813401) (lf 1116978477548355612) (lf 10805813401) (lf 10805813401)) (node (lf 44535388921869) (lf 8412724220483030745172) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 8560145008904202862600) (lf 131407411962027) (lf 131407411962027)) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1053959967663145046) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 7674512144379207122956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479093893) (lf 123154362794038) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 954862082686631988) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 1130514566271811592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 8781505945485701529622) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 702645110793535512) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623157) (lf 1035930175722176566) (lf 8120623157) (lf 8120623157)) (node (lf 105785658228184424395685918) (lf 1130525562998865952) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326217) (lf 8781623053369664536624) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 963853891597418520) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 1035930177333149754) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (lf 3547567))) (node (node (node (lf 1089541) (lf 83571943850008) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 8855464061865049227292) (lf 125906229436549) (lf 125906229436549)) (node (lf 1071978771065200842) (lf 125352782102618) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1080995317913796814) (lf 8560081960708442816524) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695889) (lf 1026937272333533268) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 918833286070501428) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 1130525561656688652) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 8560262112390119358490) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 7822230218754297856024) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126002723126591642) (lf 1080980466318344246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738332016672) (lf 1130525563401519142) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277079) (lf 8781650089261079969866) (lf 3277079) (lf 3277079))) (node (node (lf 1946378253) (lf 8634112137980363456536) (lf 1946378253) (lf 1946378253)) (node (lf 15638143113) (lf 1117004865827717196) (lf 15638143113) (lf 15638143113)) (node (lf 1621361844068098148) (lf 7231799291609604079624) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 1008900880973873196) (lf 15637733513) (lf 15637733513)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363561) (lf 8191327227616722354196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940557) (lf 126452897726554) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 963869282344288308) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493337) (lf 1130491477466808342) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056379) (lf 8781623046772594769956) (lf 2056379) (lf 2056379))) (node (node (lf 13745439023113) (lf 1026904284635512856) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750240481440) (lf 1053965465221333046) (lf 140750240481440) (lf 140750240481440)) (node (lf 15772459235) (lf 1130517867491098672) (lf 15772459235) (lf 15772459235)) (lf 3162407)) (node (node (lf 2080595991) (lf 8412526031313100505116) (lf 2080595991) (lf 2080595991)) (node (lf 129206509478091) (lf 8412679184486756958292) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974505) (lf 8781370829800298774536) (lf 1974505) (lf 1974505)) (lf 3539301))) (node (node (node (lf 1187977) (lf 918833289090400308) (lf 1187977) (lf 1187977)) (node (lf 90068884532267570048622602) (lf 954857685043019820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 963886882651390098) (lf 1117019159881777254) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 811091) (lf 747680006213517334) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 125353386295396) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1008905281033994292) (lf 12550824099) (lf 12550824099)) (node (lf 745549) (lf 1130507970409906202) (lf 745549) (lf 745549)) (node (lf 2105585) (lf 7969786166841337839658) (lf 2105585) (lf 2105585))) (node (node (lf 88520954929301) (lf 7896161310237346398232) (lf 88520954929301) (lf 88520954929301)) (node (lf 13758931139) (lf 918836584605384762) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 138003205521478) (lf 130307497435301) (lf 130307497435301)) (lf 3326257)) (node (node (lf 15100813469) (lf 8633913981795782049820) (lf 15100813469) (lf 15100813469)) (node (lf 5436448837) (lf 9150593983432754987092) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023324234498218) (lf 1071931485487415304) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1035913683048022044) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 8855446079352376918102) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 8781316788803793485836) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828891648401540) (lf 131950455947318) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 1035926877187260468) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068439) (lf 1103463281961631756) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 1071939182068809750) (lf 2007269) (lf 2007269))) (node (node (lf 117108525703317) (lf 8855139800492854706200) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 112156226453558) (lf 1531963) (lf 1531963)) (node (lf 15034212566) (lf 137999715713060) (lf 15034212566) (lf 15034212566)) (node (lf 3326221) (lf 8560289153779092930622) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 1080947480969560088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736550504384708614) (lf 954875277229064268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071984270166999206) (lf 7969624018563054534664) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 963853892201398296) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8855491083462813499420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716465226540220432) (lf 126452293746778) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974385) (lf 8560262104693537964044) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8855355988668131672116) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 1130491477332590612) (lf 66526963769369) (lf 66526963769369)) (node (lf 136356019618006) (lf 7674611234566125731872) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 47832447000599) (lf 8412526029114077249560) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705567) (lf 1008923970718318646) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 1130507971483648042) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 8781695136252470034526) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 1053925884144992280) (lf 88521223397517) (lf 88521223397517)) (node (lf 127557845942408) (lf 8634085144969901506636) (lf 127557845942408) (lf 127557845942408)) (node (lf 15638257893) (lf 8191029983444245594120) (lf 15638257893) (lf 15638257893)) (lf 3473755))) (node (node (node (lf 319495) (lf 1026906486007955484) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 8633913990591875072044) (lf 15637815433) (lf 15637815433)) (node (lf 16174948497) (lf 1053965466563592288) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 6051252714582900473878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 136348502523994) (lf 11879587985) (lf 11879587985)) (node (lf 1450129) (lf 1008905279020679220) (lf 1450129) (lf 1450129)) (node (lf 16711950553) (lf 1130507970141470742) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 7969849215037097885734) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233367) (lf 1116976278525100056) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 1035953265466703926) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 138001460543550) (lf 15504007363) (lf 15504007363)) (lf 3309863)) (node (node (lf 6375596055) (lf 918820090991263772) (lf 6375596055) (lf 6375596055)) (node (lf 113263389532354) (lf 963886876946251860) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630363545429098570) (lf 6272640657369000624136) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3178857))) (node (node (node (lf 352267) (lf 1008905281637974068) (lf 352267) (lf 352267)) (node (lf 102266125508770) (lf 8265105209906579554348) (lf 102266125508770) (lf 102266125508770)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 2056437) (lf 8560036930209727168534) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1080990361923141643) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 8634112153373526245428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794653) (lf 1130517866014703642) (lf 794653) (lf 794653)) (node (lf 3227907) (lf 7969930282029413957674) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 8486457120597125791768) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377182403) (lf 8855392020763685584954) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1130517869235929162) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 1008894837687255184) (lf 8265060165114212745244) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724082829) (lf 8634112170965712289876) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177963) (lf 8781695088973470040072) (lf 16175177963) (lf 16175177963)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 85770363420700) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 1080981566769725526) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 675616914617319436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 1116994971229945914) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 98964502659124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621101206) (lf 1130493675819008012) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8523817079) (lf 8781623039076013375510) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626117) (lf 7527046284777389129752) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814563866) (lf 1080976068271767606) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 972891874627551302) (lf 3260687) (lf 3260687))) (node (node (lf 10470252690) (lf 8486511163792654336024) (lf 10470252690) (lf 10470252690)) (node (lf 15638077637) (lf 9150539935839179931724) (lf 15638077637) (lf 15638077637)) (node (lf 1908841) (lf 6124985639985762959368) (lf 1908841) (lf 1908841)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 1035911486239457304) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 810742494550982700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573325) (lf 1117024657037197402) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 675621312663830548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 1008923970718318603) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 954862083089530932) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441764505) (lf 1130507970007253012) (lf 119311441764505) (lf 119311441764505)) (node (lf 1693419988264484952) (lf 8781623044573571514400) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 84023517546408279781031942) (lf 9150395792063801491480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564858) (lf 125351037190198) (lf 1564858) (lf 1564858)) (node (lf 1153045214564909216) (lf 1130517867088445482) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293467)) (node (node (lf 87971467575444) (lf 774704903854850076) (lf 87971467575444) (lf 87971467575444)) (node (lf 50033081294923) (lf 8486529206778466173004) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908967) (lf 6125039683181291503624) (lf 1908967) (lf 1908967)) (lf 3318163))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 8265060173910305767468) (lf 127555161342088) (lf 127555161342088)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (node (lf 141303419117745) (lf 7674566193072293806102) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 1035951066443415563) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1080962874132348980) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 1130525562327777302) (lf 6376087635) (lf 6376087635)) (node (lf 1720444884563640414) (lf 999890383050162214) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214797333) (lf 8633913979596758794264) (lf 2214797333) (lf 2214797333)) (node (lf 15235326147) (lf 1053968763756265526) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 1130525565012131902) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391789)) (node (node (lf 53328528777233) (lf 1026906483658768412) (lf 53328528777233) (lf 53328528777233)) (node (lf 128656686538946) (lf 1053958868151517268) (lf 128656686538946) (lf 128656686538946)) (node (lf 131407546245291) (lf 7674593206973476683784) (lf 131407546245291) (lf 131407546245291)) (lf 3391851))) (node (node (node (lf 42334217805837) (lf 1053941277911760948) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344099490) (lf 1080958476085837868) (lf 128655344099490) (lf 128655344099490)) (node (lf 9002984002601856041108) (lf 1130488177992351752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056439) (lf 7674611229068567592982) (lf 2056439) (lf 2056439))) (node (node (lf 46731190542357) (lf 126452293746699) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 9150639001836842729524) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 1130534358689366042) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8191327239711350259754) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134356) (lf 954846692342661144) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15369674949) (lf 1026922976333479994) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 1130534361910591562) (lf 61029942616103) (lf 61029942616103)) (lf 3391803)) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323533) (lf 9150639019429028773972) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 6051198665889813790732) (lf 16175177957) (lf 16175177957)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 1062962225558880396) (lf 1008923970718351446) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 116557292929078) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1116987274044571692) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1130496974085505032) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 7969849206241004863510) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 702645108377616408) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691307031) (lf 963872580610506806) (lf 3691307031) (lf 3691307031)) (node (lf 69825364451415) (lf 137999447277600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 972874282441424944) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 8634040080386325397528) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840311429) (lf 8855446063959214129210) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 1130525566756962392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277119))) (node (node (node (lf 1597587) (lf 702645113813434392) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 9150593952646429409308) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 1117015860944044122) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 8560054939110678544396) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 963886877550231636) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 9150422829054728552500) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 137998105100300) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 8560172040397571784730) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822122132367603810436) (lf 8633850929201975492632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998078634) (lf 1026937269984591926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 1130514568285077542) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 1071984262045827142) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 8486529178191163850776) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638143185) (lf 1035940071327088716) (lf 15638143185) (lf 15638143185)) (node (lf 1621357445551800420) (lf 6124994647185017716744) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 810733703893778460) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 918828887084285996) (lf 15637733541) (lf 15637733541)) (node (lf 16174948557) (lf 9150612004428334268512) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 7674611227969055965204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940489) (lf 1117010364392734806) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660481040) (lf 8855392017465150701620) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14564384921) (lf 1130534358286712852) (lf 14564384921) (lf 14564384921)) (node (lf 1121531563521933528) (lf 8560081973902582349860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117657878806662) (lf 963853888912801816) (lf 117657878806662) (lf 117657878806662)) (node (lf 12752126112) (lf 8456454198) (lf 12752126112) (lf 12752126112)) (node (lf 7181475939) (lf 1130507971886301232) (lf 7181475939) (lf 7181475939)) (lf 3293473)) (node (node (lf 2214846487) (lf 7822230220953321111580) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908965) (lf 7969714090555602108424) (lf 1908965) (lf 1908965)) (lf 3391845))) (node (node (node (lf 1188963496369373188) (lf 1035922479140667403) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 1053968765098475622) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464106941382832) (lf 7010501420816051503126) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403094675) (lf 1035953265466703883) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 8634085131775761973300) (lf 12550840499) (lf 12550840499)) (node (lf 12765570287405265141786) (lf 1130494776270176282) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 8560262118987189125158) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972959257) (lf 8633995044390051610648) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 1117021358502264886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 1130534361507938372) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337)) (node (node (lf 123705863938201) (lf 7822257242551085383708) (lf 123705863938201) (lf 123705863938201)) (node (lf 5167996997) (lf 8486511196778003169364) (lf 5167996997) (lf 5167996997)) (node (lf 131407411765419) (lf 8560172030501967134728) (lf 131407411765419) (lf 131407411765419)) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 8265105201110486532124) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 1080981565830021206) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 7969660049559096819724) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552966797) (lf 125353386082358) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 98962086740020) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110882003) (lf 1130517864806744072) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 7969876227838769135638) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 8264843990133075312664) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623129) (lf 1053944574500094006) (lf 8120623129) (lf 8120623129)) (node (lf 105785658223678075989245982) (lf 1130534359092019232) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178765) (lf 8781695110963702595632) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 1008889885857890328) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687948871) (lf 8855491099955487916090) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941351) (lf 1130534363923857512) (lf 135805726941351) (lf 135805726941351)) (lf 3195205))) (node (node (node (lf 872488965) (lf 837753102634795032) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 1053968763756265562) (lf 1712209) (lf 1712209)) (node (lf 131957436268750) (lf 8560172032700990390284) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1695879) (lf 1035944471588290644) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 8265060178308352278580) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1130534357749841932) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 8560289133987883630618) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957885309060) (lf 7896017195049270280216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564735) (lf 1117009263874179126) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1130531060959739942) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 8560289163674697580624) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 8855473066865280729112) (lf 18143888187405) (lf 18143888187405)) (node (lf 127557846040772) (lf 112158642487372) (lf 127557846040772) (lf 127557846040772)) (node (lf 132506789404901) (lf 675614715594063880) (lf 132506789404901) (lf 132506789404901)) (lf 3359063))) (node (node (node (lf 1105927) (lf 963856091224653852) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 1053936877918666796) (lf 11879620745) (lf 11879620745)) (node (lf 132505178579089) (lf 1035951068054077536) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 7231817313704694988822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805715081) (lf 126450683035659) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 8265105214304626065460) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 1130494776001740822) (lf 16711885013) (lf 16711885013)) (node (lf 2105595) (lf 7674611237864660615206) (lf 2105595) (lf 2105595))) (node (node (lf 1677910037) (lf 1035911484024471576) (lf 1677910037) (lf 1677910037)) (node (lf 17181311136) (lf 1080987063388209206) (lf 17181311136) (lf 17181311136)) (node (lf 15369789635) (lf 1130525564072607792) (lf 15369789635) (lf 15369789635)) (lf 3211559)) (node (node (lf 4228112411) (lf 8855247889082935050268) (lf 4228112411) (lf 4228112411)) (node (lf 129206375243971) (lf 8634040113371674230868) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040041) (lf 6125057697579801018376) (lf 2040041) (lf 2040041)) (lf 3359079))) (node (node (node (lf 1253513) (lf 954862086109429812) (lf 1253513) (lf 1253513)) (node (lf 90068884532267569981440010) (lf 8265096202707324796972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 9150666053121420951658) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 7674593214670058078230) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1053968765702455398) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 745501) (lf 1130511268944838682) (lf 745501) (lf 745501)) (node (lf 2105569) (lf 8560081977201117233194) (lf 2105569) (lf 2105569))) (node (node (lf 88520954929289) (lf 954846689926742040) (lf 88520954929289) (lf 88520954929289)) (node (lf 14295802051) (lf 8633995063081749282874) (lf 14295802051) (lf 14295802051)) (node (lf 9003074085041039229124) (lf 138003608223814) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413)) (node (node (lf 10805780625) (lf 8855274910680699322396) (lf 10805780625) (lf 10805780625)) (node (lf 44535388872717) (lf 1008922873220038740) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 8191291192222633558024) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1053928081825939484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 9150593984532266614870) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 5903633720499123699724) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828892453707908) (lf 136348502523958) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 1053941275965177908) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568621101266) (lf 1130484879725854732) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2007253) (lf 8191291199919214952470) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190661) (lf 9150287705672744402968) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 1008918473160097846) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212558) (lf 1130514568150859812) (lf 15034212558) (lf 15034212558)) (node (lf 3162383) (lf 8191327254005001420868) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1116976278525394968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736550504854511622) (lf 8265096220299510841420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1108013067185963174) (lf 5534689829625983565832) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 83571944144920) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9150638988642703196188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901350691461298487312) (lf 1080992560946430042) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913489) (lf 5903633724897170210836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 116557293273172) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 9150503893848021368884) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 1130494775867523092) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 8560145022098342395936) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 8486313005409049673752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 1117010363385823286) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709622460577) (lf 1130511270018580522) (lf 123709622460577) (lf 123709622460577)) (lf 3195163)) (node (node (lf 86322065875085) (lf 9150666008041444212760) (lf 86322065875085) (lf 86322065875085)) (node (lf 127557846040712) (lf 8855446073854818779212) (lf 127557846040712) (lf 127557846040712)) (node (lf 16175145191) (lf 8559964864919107715080) (lf 16175145191) (lf 16175145191)) (lf 3490139))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 7822338316140471222316) (lf 96768164659336) (lf 96768164659336)) (node (lf 132506252353681) (lf 9150666047623862812768) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 6125039690877872898070) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027071633) (lf 9060728922) (lf 14027071633) (lf 14027071633)) (node (lf 1974449) (lf 1026919677798596660) (lf 1974449) (lf 1974449)) (node (lf 15101272217) (lf 137998776188950) (lf 15101272217) (lf 15101272217)) (node (lf 2007277) (lf 8191210143922015158310) (lf 2007277) (lf 2007277))) (node (node (lf 1677910025) (lf 83571339870232) (lf 1677910025) (lf 1677910025)) (node (lf 5033746499) (lf 1053967664244621366) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (lf 3326247)) (node (node (lf 6375858207) (lf 954848888547098652) (lf 6375858207) (lf 6375858207)) (node (lf 1053955576194228418) (lf 1008922871206723668) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545429098538) (lf 7010510420318724866056) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309929))) (node (node (node (lf 614411) (lf 1026919680147488820) (lf 614411) (lf 614411)) (node (lf 128654404575394) (lf 9150548925446248644652) (lf 128654404575394) (lf 128654404575394)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 8781397859094644441110) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8855473082258443518004) (lf 99517816152213) (lf 99517816152213)) (node (lf 696397) (lf 1130522264061280282) (lf 696397) (lf 696397)) (node (lf 3252619) (lf 8191291210914331230250) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394325) (lf 8634031073187070640152) (lf 119307817394325) (lf 119307817394325)) (node (lf 14295867589) (lf 963872580879171642) (lf 14295867589) (lf 14295867589)) (node (lf 9003074085041038983332) (lf 1130522267282505802) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869)) (node (node (lf 1335331) (lf 8412634117704157593628) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 8855473099850629562452) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 5534689831825006821388) (lf 15906726117) (lf 15906726117)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 1026943867054456922) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 7969669056758351577100) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 112159246467148) (lf 385035) (lf 385035)) (node (lf 1062946280693907620) (lf 7822257255745224917044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568553951382) (lf 1130494775330652172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147495) (lf 8560289131788860375062) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 7822194189957278826520) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 1117004865827602486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338137) (lf 1130496976098770982) (lf 6510338137) (lf 6510338137)) (node (lf 3293455) (lf 999913472794427462) (lf 3293455) (lf 3293455))) (node (node (lf 12483526811) (lf 8634085116382599184408) (lf 12483526811) (lf 12483526811)) (node (lf 14027366537) (lf 963882476483821644) (lf 14027366537) (lf 14027366537)) (node (lf 62129454243941) (lf 7674512142180183867400) (lf 62129454243941) (lf 62129454243941)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 1035911484024225803) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 7527082324569524437036) (lf 15503515811) (lf 15503515811)) (node (lf 132505178595533) (lf 131949851967578) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662138960) (lf 7674521155976508391444) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957257) (lf 1026938371845161046) (lf 5435957257) (lf 5435957257)) (node (lf 1369121227842879504) (lf 8265096207105371308084) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101272279) (lf 137998641971220) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185305) (lf 7010510435711887654948) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118207768879251) (lf 810731504266543128) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243169) (lf 126450683035702) (lf 12819243169) (lf 12819243169)) (node (lf 1153045214564843680) (lf 1130522265135022122) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326235)) (node (node (lf 87971467575436) (lf 8264916049926136627228) (lf 87971467575436) (lf 87971467575436)) (node (lf 50032947060803) (lf 8855464088253328293964) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175145189) (lf 6272613635771236352008) (lf 16175145189) (lf 16175145189)) (lf 3375457))) (node (node (node (lf 1122313) (lf 810742499986800684) (lf 1122313) (lf 1122313)) (node (lf 127555161325704) (lf 8412634126500250615852) (lf 127555161325704) (lf 127555161325704)) (node (lf 6107603027) (lf 1053967665586847844) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014928) (lf 7969714098252183502870) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1116991671688183860) (lf 3691421747) (lf 3691421747)) (node (lf 6376087627) (lf 1130531059885998102) (lf 6376087627) (lf 6376087627)) (node (lf 1720444884563640382) (lf 1044926379994955814) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1677893641) (lf 9150422813661565763608) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 1080990361923141686) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130531062570352702) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 10625473221738958618640) (lf 1035913683047727132) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1679437) (lf 1080980466318393428) (lf 1679437) (lf 1679437)) (node (lf 130307900334251) (lf 8191102041038283653128) (lf 130307900334251) (lf 130307900334251)) (lf 3441003))) (node (node (node (lf 80999653353768227677749252) (lf 1080962875676033076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1116987273641672748) (lf 1417261) (lf 1417261)) (node (lf 1098995421161226388) (lf 1103469878763061256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023651) (lf 7231979443291280621590) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 1117024658043895920) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566636692) (lf 1053941277307781172) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332690034775) (lf 1130494776672829472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 8560262121186212380714) (lf 3482023) (lf 3482023))) (node (node (lf 972861642219094152) (lf 963853889181499416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14295801989) (lf 1035930175722438714) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 1130522267685158992) (lf 57731273252903) (lf 57731273252903)) (lf 3473723)) (node (node (lf 11208532131) (lf 918820094346887196) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 1053958869493825620) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 6124985642184786214924) (lf 16175177933) (lf 16175177933)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 8634031075386093895708) (lf 12013854883) (lf 12013854883)) (node (lf 1062963875027648652) (lf 1026938369496268886) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8855504637150434525356) (lf 666609715362562060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479126669) (lf 117656804573238) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 837768490630168628) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 47834326425623) (lf 1130507969201946632) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 8191210135125922136086) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 7526974227183351070744) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 102260621656118) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 1130514567882424352) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 8191327243009885143088) (lf 3260681) (lf 3260681))) (node (node (lf 50029859676187) (lf 8855401009271242670104) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182341) (lf 8634112156672061128762) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1130534362850115672) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309887))) (node (node (node (lf 1597603) (lf 774702707851493400) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 1008892086894460956) (lf 15369412773) (lf 15369412773)) (node (lf 16040714443) (lf 123153758814298) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913796814) (lf 7674638245168773726220) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81605370723245044590002182) (lf 116557292978260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 7822338320538517733428) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 1130514566540247052) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 8781559990880253329434) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309074) (lf 9150359763266782461976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 1035944469373550646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288977) (lf 1130517866820010022) (lf 6510288977) (lf 6510288977)) (node (lf 3211543) (lf 8191327257303536304202) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 8855464059666025971736) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335753) (lf 1053954470105006156) (lf 14564335753) (lf 14564335753)) (node (lf 1621361843598311524) (lf 6493929528659879837704) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 85770967105564) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 954857684640120876) (lf 11879637129) (lf 11879637129)) (node (lf 14027432081) (lf 8634112177562782056544) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107217) (lf 8560145015501272629268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805715085) (lf 117656804900950) (lf 10805715085) (lf 10805715085)) (node (lf 1450157) (lf 9150539922645040398388) (lf 1450157) (lf 1450157)) (node (lf 15101272277) (lf 1130488178931875862) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410180968664) (lf 8191327236412815376420) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1253401) (lf 83568923951128) (lf 1253401) (lf 1253401)) (node (lf 17181425840) (lf 1026943867054456886) (lf 17181425840) (lf 17181425840)) (node (lf 7181492323) (lf 138000521019440) (lf 7181492323) (lf 7181492323)) (lf 3326241)) (node (node (lf 4228128799) (lf 810733700873879580) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 963886874530332756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081641) (lf 8191075019440519381000) (lf 16712081641) (lf 16712081641)) (lf 3424613))) (node (node (node (lf 1188963496839159814) (lf 1116987274648551468) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90067113590792198824411146) (lf 918828890439909420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 9150666050922397696102) (lf 14430134467) (lf 14430134467)) (node (lf 9445818463007429755056) (lf 6272640665065582018582) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013707411) (lf 1080989263955099748) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 794715) (lf 1130496975293464602) (lf 794715) (lf 794715)) (node (lf 2105593) (lf 8560289140584953397286) (lf 2105593) (lf 2105593))) (node (node (lf 5972893705) (lf 8855355973274968883224) (lf 5972893705) (lf 5972893705)) (node (lf 11953868503918561476612) (lf 128651317035062) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603338648727093284) (lf 138002265882694) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3260721)) (node (node (lf 10805813393) (lf 837755298638151708) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 8634085149367948017748) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 972852292208869384) (lf 129207851638955) (lf 129207851638955)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1008892084881145884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 1117010363385856086) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 8191020978444014092300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774704907479523460) (lf 126452897726518) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390292645) (lf 1008905279020384308) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 1130525561388253192) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 972859988790263830) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86321931657349) (lf 8412417942723020161048) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120606745) (lf 1080966172666970166) (lf 8120606745) (lf 8120606745)) (node (lf 123710025162959) (lf 1130494776941264932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 8191327250706466537534) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 1026904284635807768) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027664488512300269574) (lf 1053944575842664506) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365787996386) (lf 5460866824533992112136) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 918817895927611416) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1080990361923141722) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436235982) (lf 8781532961585907662860) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 13825605766) (lf 1035944469373550603) (lf 13825605766) (lf 13825605766)) (node (lf 4228243499) (lf 8412634130898297126964) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 1130485979774369812) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 8781650062872800903194) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238650343447) (lf 810731501850624024) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705591) (lf 116556688949302) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 8560289168072744091736) (lf 3326231) (lf 3326231))) (node (node (lf 2214830093) (lf 9150620972045170425880) (lf 2214830093) (lf 2214830093)) (node (lf 118761216049288) (lf 8412724216084984234060) (lf 118761216049288) (lf 118761216049288)) (node (lf 136904835916005) (lf 7674521149379438624776) (lf 136904835916005) (lf 136904835916005)) (lf 3490135))) (node (node (node (lf 73735) (lf 85770967400476) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 1080958476085542956) (lf 15637815461) (lf 15637815461)) (node (lf 16175079633) (lf 8855491120846208843872) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074417) (lf 693636810684973078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456905) (lf 128651921014874) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 9150548929844295155764) (lf 16174686381) (lf 16174686381)) (node (lf 14564368537) (lf 1130496975025029142) (lf 14564368537) (lf 14564368537)) (node (lf 2056429) (lf 7969786164642314584102) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768329) (lf 1053925882802389016) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 1117015860944044086) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130534360165761072) (lf 15369789603) (lf 15369789603)) (lf 3227943)) (node (node (lf 6375596059) (lf 9150395794262824747036) (lf 6375596059) (lf 6375596059)) (node (lf 129206509461699) (lf 8855401042256591503444) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 7231862342004387381256) (lf 1925227) (lf 1925227)) (lf 3424615))) (node (node (node (lf 106507) (lf 963869285364187188) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 8855392013067104190508) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933445) (lf 1117021358905032810) (lf 5704933445) (lf 5704933445)) (node (lf 1666396739890462770) (lf 7969741119849947774998) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 1053968763756265483) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 794709) (lf 137999044624410) (lf 794709) (lf 794709)) (node (lf 3187075) (lf 7674728333653995716650) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394327) (lf 8265096191712208519192) (lf 119307817394327) (lf 119307817394327)) (node (lf 15369543875) (lf 954865381624414266) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229092) (lf 138004279394374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391797)) (node (node (lf 15100813465) (lf 7822338307344378200092) (lf 15100813465) (lf 15100813465)) (node (lf 114912724082885) (lf 8486529211176512684116) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224435015574619766954) (lf 8191327221019652587528) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1080949679992815644) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731147) (lf 1035945570495938646) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 6124994649384040972300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 9060728886) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1080962874132054068) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917878962176150) (lf 1130488178260787212) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2007221) (lf 8191327228716233981974) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235077) (lf 702645113209454616) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371814629418) (lf 1026932871938015286) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340878) (lf 1130517866685792292) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211535) (lf 8560289157077627813956) (lf 3211535) (lf 3211535))) (node (node (lf 102814874558611) (lf 83571340165144) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217821735768159698950) (lf 8412670172889455689804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365787996326) (lf 5903624711100845686792) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 1008889888475185176) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 9150666010240467468316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716473473078771728) (lf 1117021358502264922) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856913457) (lf 6124994653782087483412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 117656804606038) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 918833288486420532) (lf 7449600047) (lf 7449600047)) (node (lf 14564384981) (lf 1130496974890811412) (lf 14564384981) (lf 14564384981)) (node (lf 8121147481) (lf 8560172043696106668064) (lf 8121147481) (lf 8121147481))) (node (node (lf 84023517438318590189256710) (lf 8633886957998994522136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719070832476190) (lf 117656200593462) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1153045214564909264) (lf 138000118366250) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244315)) (node (node (lf 88521223348365) (lf 1116976278928293912) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044953874766004360) (lf 9150593979034708475980) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16175145191) (lf 8781325793804024987656) (lf 16175145191) (lf 16175145191)) (lf 3211615))) (node (node (node (lf 1122439) (lf 1035913683047514123) (lf 1122439) (lf 1122439)) (node (lf 127555161342116) (lf 7896125292435443646508) (lf 127555161342116) (lf 127555161342116)) (node (lf 8855446076609906966672) (lf 1080987064327864416) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 7231844335302459260950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 1026943869403299936) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 1035926877187555380) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 1130514567211335702) (lf 16711884953) (lf 16711884953)) (node (lf 140754267570412) (lf 8560145025396877279270) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 5972893719) (lf 7822257240352062128152) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 1080989262411497526) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1130517868430622782) (lf 15772442819) (lf 15772442819)) (lf 3162411)) (node (node (lf 1318945) (lf 85767947206684) (lf 1318945) (lf 1318945)) (node (lf 128656686547147) (lf 1026937269984641108) (lf 128656686547147) (lf 128656686547147)) (node (lf 1630363545428901930) (lf 7231871349203642138632) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3342697))) (node (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 128655344107691) (lf 963864886713696300) (lf 128655344107691) (lf 128655344107691)) (node (lf 1098997070630109380) (lf 1103464381204840456) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007251) (lf 7231889371298733047830) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1117019159478976523) (lf 1220629) (lf 1220629)) (node (lf 134152566751396) (lf 9150620987438333214772) (lf 134152566751396) (lf 134152566751396)) (node (lf 696349) (lf 1130525562596212762) (lf 696349) (lf 696349)) (node (lf 3318163) (lf 8560226092389193351210) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394313) (lf 8855392002071987912728) (lf 119307817394313) (lf 119307817394313)) (node (lf 15369609413) (lf 963872583295090746) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 2617548835) (lf 8633995046589074866204) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323589) (lf 1035944470984310868) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 5682263784414951669772) (lf 15906726093) (lf 15906726093)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027448523) (lf 1035951066443415642) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 7969732107153134878732) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385031) (lf 1026932874287022156) (lf 385031) (lf 385031)) (node (lf 1062946280693907596) (lf 837768492777685044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 1130496974353940492) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 8781650060673777647638) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 7895981166252251250712) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 963886874261880886) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338129) (lf 1130500274633703462) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 999917870841004102) (lf 3326223) (lf 3326223))) (node (node (lf 102265051635858) (lf 8855446045267516456984) (lf 102265051635858) (lf 102265051635858)) (node (lf 15638143173) (lf 8265105227498765598796) (lf 15638143173) (lf 15638143173)) (node (lf 66527500755045) (lf 7969660047360073564168) (lf 66527500755045) (lf 66527500755045)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 1080947482513244184) (lf 10000343173) (lf 10000343173)) (node (lf 126455045701766) (lf 7822230229749414133804) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206735) (lf 136347898544218) (lf 15101206735) (lf 15101206735)) (node (lf 1657386792662138928) (lf 7969669061156398088212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 8412670159695316156468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930391) (lf 1130514567077117972) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360920) (lf 7969759141945038684196) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83573018345606) (lf 837753097467379736) (lf 83573018345606) (lf 83573018345606)) (node (lf 17248542897) (lf 128649974726710) (lf 17248542897) (lf 17248542897)) (node (lf 1153045214162190496) (lf 1130525563669954602) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3178785)) (node (node (lf 86321998758028) (lf 8855211860285916020764) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145189) (lf 7231844327605877866504) (lf 16175145189) (lf 16175145189)) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 94567060127788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1117018060370149476) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 8191075027137100775446) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 98964502954036) (lf 3959857203) (lf 3959857203)) (node (lf 6376087579) (lf 1130534358420930582) (lf 6376087579) (lf 6376087579)) (node (lf 1720444884563509310) (lf 7969930279830390702118) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5972893717) (lf 7896125281440327368728) (lf 5972893717) (lf 5972893717)) (node (lf 15235375299) (lf 1117019159478976566) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1130534361105285182) (lf 57731139018789) (lf 57731139018789)) (lf 3522861)) (node (node (lf 87046200935750735069642768) (lf 1053928081825644572) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921925) (lf 1117009263874228308) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 8781397851398063046664) (lf 130307900137643) (lf 130307900137643)) (lf 3457387))) (node (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 94566456442924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098997070629994644) (lf 1130491476527284232) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023635) (lf 855766397270605846) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 131950456062064) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405351) (lf 9150666023434607001652) (lf 3691405351) (lf 3691405351)) (node (lf 69825498701915) (lf 1130496975696117792) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 8781623050071129653290) (lf 3514795) (lf 3514795))) (node (node (lf 972865490711134344) (lf 8265105198911463276568) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15369543813) (lf 1053944574500356154) (lf 15369543813) (lf 15369543813)) (node (lf 56631493189671) (lf 1130525566220091472) (lf 56631493189671) (lf 56631493189671)) (lf 3522875)) (node (node (lf 11476967587) (lf 954848888949997596) (lf 11476967587) (lf 11476967587)) (node (lf 1062963875027697860) (lf 9150666041026793046100) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177901) (lf 6272559594774731063308) (lf 16175177901) (lf 16175177901)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p33504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33e40278fb316ca0d243a9830f0d721eec4a78cf50e5a05bc0ba904d198d1c8e36683468e431b341a386730cf61b34364824f0d8233e454a8b6505aa089c52785a316a90c6e13e86730d0e338c1418c9705ee0c6a18cc27d0d9a0c6218dc6cd0d922a5418cc34905e21ddc65841b382920cbc0d982e3865a1b341a38241060233920d9c6730d0e1a0c36786c919c62ef457e821318ba15bc2e1830b18dd052619686870d92052419781b3177a2bf436686c90d960d240ce81e3061226ca0d9c6c90ce61a1c33d86cd0d960d1c1a4824f0d8206840ce8c6f01ca078c17c89b3061e2bf20a4c32d0d9a1b243658b3f069206740f584e7169504063648b6680730c6418d82e305c20b7c13087231f3209f46758c871f6a334c8328ca3018a406483081b31976340c0a48fb519a6031480c81b31a0607148308cbb00a204d4392872b101e1fac390875102023ecc01c8d2104863442832c283050234441268d448e471b2c7cc8ceb1f6a334c8328d0303423f5c0728ca3197602cc0a58722a0cb3ed466980b9029e1c8e831804f00be1c04381880f10221d2c3918fb31a4204046518283050234441208d4482031b2c8308cbb0202068c0ce50618d964182831c6cb005a00bc6518cbb20c303940da819e8eef031c3bb4cb3829e052c6598fd71929205640b88151f1d417e67385d119e13d467a88c7a94eb29f42828a74a0bb1b3436786c91e9a10a4333862ca0b71a0c33d86c90c6218b42db8594a0b316ec2ca505781aa415621180aea0a710a428a5051818a4062827c0e51f353fa636486290c6218cc20482c08c2b3fa430a504d826a038406e8cb08c2b014c38d8751014e185411d4fcd814e3f343ac4757901e1d5a825c1fb0b0208ea824c8010e9d411e6678cb7190a41160a58134a0871d04820c8010e0940c60299030a07f1744692503d829e077281dc051014e3fbc09d50398902122428c8d2a8ef3205c3bc4d6f8af616046b75037860a2d6a81ac6c907ae32941f98d68a06705344a74b638d922d9c5b1860f16b540c6017805ea05f34942c08d66a05b2044387502b99ca160467750299e761f0a813c5cb0cbd4096307860b1871408e021808ea04320443ac4fed9fda1d3a80fc1eb069940760299002a03701140495019807a023a80bc6cb0d922e2c3068b868ddf00b437b8063046a1c0400986ef0f1e0e427e0c41f1f813f9e20b841b1acd1bee3cc80a70df61c7a37bc74b0ea61bbc37b87010f2e3f9a80ac719014d1bd605387150e321bbc37a87010f263f9e7f38062a0270d44808c0a707221c64807c8010f250a4e1498276a01b1d4c3dd8796a017014c02a8d22a01310840575007846a40160fa827aa00707ec11a500186aa0e427e0c6c91f813ffe1aa8489072d3ff6011827a9ff73f5c6804ff982aa3f827fbc05f000604d2160c2c1014d3fd603e82bd0e1e3fce4088762961f107c0574a4f8d961b245878a4f04c62d8a7f5cfeb014d3fc640087289fdf1ca47f6c8010e313fae38d8fe99ed204d2160c71d05821da637b87689fcf001c1c84fa780e201cc6734777836e3e9a188c05105e2053418881350eee3f9640787249fc7014401880b9029e3f8602f8fdf814e3eb67d687008e731fac39c4fdd8d961b247edc20504f53f0e7e1874a9fb3072c09a4fd783663f2a7eac02f02ba017a7e9c80f0e953f4640887349f9f203c3c74fcd90221c5a7e5c6cb03393f2639587eb0ea13f1e09a805f1f8b1c947e1c80f0e013f061f983d69f7f1cb40fd82331f7b1bdc3a94fbb83d614f27dcc8190fb7204c3ed4fb78ea6029c37b871c9f6b1b2c7d84fb383f608ca7d8c0eb03413ebe15e80a70ec23eb640787149f57093c1a64fa9834606940d38cc5195a3e9e020808e8feb10646b846fd8dfa1fd27d2c69b0dba3e8e79e86ba9f3b1a143398f9c9f4310b41ff4f9f844e2ef27cec37b08ed3e6e36581a09f331b2c19d42098d2a0dd423b4207840e08243474f978d2213342dc86be9f2b07b47c9c2d306993e46036825a9f1f1a6c36f476f90261dba7c6c453015d3e2e2628498840308040144f8982221a4417282f89f0f044c0dd4f858d2a118425d811308f13e0e34a82e502320be27c0c6af09861ff637386c38d221b0a398c7fd0cdd1bfe37f87309eff1a442e386be9efb07ac29f47ad902e1eb27bdc6cb064e0ca417582748ee320243b842d985b202ba7bcc6450dad156e01180250ab53dde0f3808703793dd635584a91ee704cc2454f718d0619d436b4bc58c020e041ff4bc38db618f45e0c815102e1fba5dfc32b03fe09d25dec69705ed2eee5dd8bbd0b3a168c5e14bbd978a167c5e04bbb977e2ef42d08bba8d8f1b943634f6f8e96203c3b0432b8d960caa7b6c0ab03e53dae3ca8f698fd61caa7b3c2e505ed080e056802884030804101868e9ecb10941ed4f638d5e144a725c65d1c9310a40574e419c9639042428e489ec31b9c3634f5f8d5a1b127aec0cd02da07ca7adc16b1eb3038c0924f5789a61b1a7aac6910d8d3d4e3c7849b901e1e9224bc49b0cfe125a7a8cc8b09c6323a7a7c6ed0dad3d2e1ab8f4a9e9b14cc21085149e970fbc20f83d29e9308ac10f80289e8f08141394f45900a1f1640987c49e871a1433b8f418c0a1b5a79fc43f08a202ba79ec8031e77205c40a4f3981e6066a79bc46308ca00a279ac205047d) (ReplayFast.packedGroup 6 0x10cc27e83dd071e0d3c1ec5109888e02ba858d085072a0d3c27e90b107b1441e85a90f8a20b43f419e8d08a207348419e8cfd02c2077287ec6c921f944061ab90ff8192101a87ec41f01ae435686a83daa1f7013c364850509fe0e3c218834f07ba0f626afcf991abd0cde7ee9023066d430e36486cb016202ec05980bd218609ec00f80af083e352c1488ca8a1f300b404050f78b021bd287ac2490b1d420638d87eb0f0a42025c5cd7b0d0619ec3658599205e2e2a840cd7b0562073c84050f386023492877c6c909be43ac21383d707b635b41ee834f21de35fc878c4270d920f6c01090dfa1be18b2877c40d017a1b2431686310c6615dc2198f53210943b605d84130de943ae26f84e11aed4006205804f200143a636486310aee102c05e8071009e0abc05387170e32204440087350eb21e4c84e8d6d210b013c1c84d19809e1b243658fdd04f634ac0ff82b3210a3462873c0bb01663282872c0a70e2a203c871c7a50865438621186c90c5a194c87080af00b6416a870c32d0d9a03541a550df8d92434c1eb50dd881e02f4027843709fa0e5286dc38f00c2436624081470281435e6b9840f2199435601080aea1a7113405750d18d961b2413d8027084e0f6a866c04f0d921b2c69c8d731fba02f486650cf88461a0c33d86c91fba18b4318864d0b29433613d8d2503fe0acc68a9085814e00c484250cb8d9218b46a386531ad143266c5848919bd431e342867b093a34cc6678d3f1a86122436c8c10a18b32ac7e08d7e96ef1b2c5bb50c39a7e327c69d84e31f8234e2860cd310ca634ea85fc315032942f6027800700c13ea66868d5f1f520c5413e8195001e099a85dc71f014d42e666d84e319ad42de85b82af1aa542de7ee8d3698bb408c62e4d518a36078262ecd330562357a390c3db0e420d5c6a849259f4e1b2c62e8b83032a03844924c5d98ba0c546678d3f0db2122428650b587ba0f5a0d2ccff034a32da859c14b00c142c61ee8430a15f052c09b50ad809e053c09b50ab8062018a851c04f214542a6027802b00c5429e09c905f19f542962e883c6a0470abc81150a3814e1c8638a880f0e02013c39050a187b60d5c1d8509f8d921ea43d588010f121e4c38f8391014e0d3c1aa82af07b634e25aac52516a9427615783150022004c0ca83c304d92dde24486d916ed1bd602786f4a137122420c86fb07294266244903a9fcf3f9c6b884131af5425e38a80a6a12b1c1440087650585424e0278066a12341341548d32a11f07ec7db508d862a2de2845c2cb04ed422684482b5056e3482844cd2f0566357a843c0a7210b1c54407870100c5420e6998d390db2138c61950818db20c5419b4fb79f6e08d283fc7bb0ea608d283ec2b9069541ee0aa8fc69edf3dbc16147fb90261fec337507983f60c5413e8266a0ef1b2416a862ca0df013c8375075862a0cd2839d0410ec93f7e7ef8066a0e3120428d8512a0df00c402f506d829e02e41538fc6a0d715dc31850699a862a8c68d5067809e0182830c67b0d9a1a14039806f00ea33fc64f8d391a6e3f04244849d0a7a34ec29288baa09b0abc1528d44a06717446bb5023856e350a80ccfdd0c6634dc6a38d53055e02ec1614ff78a4a10da7e3c04f1fda1eec3a98233001e00147e34fed809e1c243968ff68feb10743fa4fad9fda08e267acd45060e334262ecc5d19f52a8e0ff8aa299631e4c1c74c5d862a350a39dc1cd00e21cea5b3c7890f310a4636486cb052209da39dc335031e1e1c3dd873a96cb1c5c0534b55814e10dc24d871495471b24365828f04f12a0e82181dc94a71a0c33d8594949f013c059807d00c241043884a4d80e6099a150c6cf0d921b2c13d82a08ef7204c3bd41598d9606747cd80e5038201dc7da8cb3195e056466547138f121c4a4adc0c9052a408a492ccdb0db2337a410cfad00c1201e1aa838e8f63194c316477f90261ec218dc809100d0c6638e80a685c733ac7da8cd284c31ebc3e0881e83671b341a44139827200e601c8f99058e098467581b30d922a0c1978a4c84c33ed40d986cd0d921b2c16383491506293419781a1033a334c07281e31976053449241b38d921b2c1638a5280733e6401c414990021d3c7d940398072052467586c90d9609f4339868704ee339c0d982e319c60bdc1418aa30632325a0d9c6c90d962c320a4c6c90d961a1c58686730d9a0d240d0819d01ca078c17c895b06122a8a09ccf990e4504060f5834a80733e640a48ceb1f3605240d98ceb1f6a334c028827d136634cc130831b1a423ecc3a987bb0e5a040401c877f0f16208406d80e51976053409a813903a61a9436f431b8d9a0d1c33986870d061b3c36482410492344417b856f152a084c5aa41b3829206cc7da8f990636334a4d9c6c90d96293a18dcf9904fa1b3436486cb060a0d241a38d2104823f5c13b8d1119460a0c69941b382921b2c19d8cea829309f436486cb02920c6c0d986c904fa1b2c7da89b3149f09e40118f9a93670c0c667431b82920cb413e86cd0d921b2c18d8fb5069206840ce827701ca078c6679033196d00e601c8149063a0b8416f831b0ce61a1c36486cb152a0be407281a0863709f436486cb036709dc6734149865a09840a481b302020ccc18d47218066018a18dc31b04fa19cc33d86cd0d921c84391824d0482093c63d8ce50d82)) (q (ReplayFast.packedGroup 6 0x1c44387880110221e4c3d3829280fb430c03e80b9017a0f046b48f4d1a09443618385d1161932662108d688783430c03e80b9016602f464c80bb1a02410c18a80b100ba1b241e0851521fe42ac7e083d71a120fd429883aea1ff016c05743c1a18610941e04c9999523d3464c50ab8d0619ec36486cb21f616648388f4d1a0e343467e85d1220d41c66b98d830ba209aa680cd011e9a352a821d0351e9a33fc1488c98a06b32a41488d3a9ac7350c1488cac878301f405e90c3084213846b9426b8d0619ec36486cb221a349a03ec26b00fa0f025b6c6cd0d9e1b2421684111aea35c21e0c6c9218610941ed83571ac20d3c1eb83dd0066013c031870310221e34274836680fb0f04861826b084a01f436686cf0d92106c2068b6d1ac60eec8788d75a15618b26b1c6c9084a0f6c1ab851507ae110c157804f1a4e358c01980630e02203c3a5907096db1b2486184250a2a201e1eb84431b050f06861826b084a145428d851909021b241ed8357069e0f5c1ee807d055e0734038804f014e1c5438c880f10021c343d28793100e358401983bb1a8e10c481a828101010eee36483db06ae00841eb86cf21fa43fc057426ba18609ac6ba8d67218601f41358d750812145418a86c90d96102c1dd83c116da410c7f351199e9a0d2a821c6c90c5a11246b44d758812145428d81cd009e104c2068d731e9a14b46838d7502c6019c82181e084d709ac2708d66a033145428d86c90c5a406488bc2b90d92432c3168633086d43ae0e6807121d5433e28d84309af310a46b8426b80fa0abc03881cd009e029c38c88010f261c5c4088315218609ac28c8481071e1cd4038801109da063a135c07d055e01c40e6804f014e09ac27090cf0e2a203c3d290c3084235cc6bc8d490c7213ac2194d7980e2073402780a70e3220043c98715101e1c0488a90850af209246bc5115809e43860038062a19f09ac03e82af00e2073402784e11a4a423e817908ea15718c42c48666a0e30c047d9426b80fa0abc03881cd009e029c38a880f0f4a430c364826b1af610a431690e10a2a18cc6b98d0f8a3610da135c07d055e01c40e6804f014e1c6440087930e2e20443ac87350e2a203c3d28701062a430c84e8d0f05260e3c1ee83bf07c61204854826b0a3209f40558429012632b2687c04f1a1e345621084291b050a4e027838f20e210c203ec1cd218601c436486cb00fa10941ed8027052609ec36484250a2a0f5c69b840d088634ea149c4250d920f6c01386cb04f60a4a403c04f071d0a4e21285150a361b241ed834f07ae0f740278d3719361e3c3c9880f10021e9438c8431014e34ec878902280fb430c4038fe705260adc0e690c300e2013c05387150e32203c40087a50f2601f47ee8d391a6e06267ee804f06aa326c21081891a7634c431c843720e20e3a64dc04f1a1d06267ee84211a7640042bc82491a8101f614982b7039a430c834807d0312073403882b7009e029c36486cb04ee09f438a880f0ec20adc15e8d4683130adc0e68071009e029c0c48c9a9a1f1464240838e99371c544078701009e1b24365827b03fe42ac6874189809e1b24365858104f607d47db407d80e2013c05386c90d962a8c148827704f609f40fa807d0312359a1dec0d30a7d062638b88110de21c54407870d00e2013c6898ca500620ef203ec071009e029c38b88110de21c54407870d031200c45c88d25193a0d5403e4b91809e2e420c4c71710221bc438a880f0e1a01c40278d1519360d54016807d831201f2834c2b700e2073402780a70e3220043c98d391a3a34dc02783550b020e5c80084811a76108428c4293a186201c7f38d431fba0cb484481cd00e2013c0538715101e1c0402786c90d96018c0168031195a0a4c68d50078e3220043a78715101e1c046a18fdd1a5e0cb4844804f0d921b2c83481f720de09ec1198147003e008c183813f19bd201e0e68071009e1b2421485150a36401c7ee862d1a6e433c31988070f1e1e4c40788010f4a1c6421b80a705524302803d11120d6433c8035113860e3f1a867d1131ace34dc20590cf1ad1444e209840d1a72433c6b9506b85520acc68f500788520734038804f0d92029c38c88010f261d3c403906b009e1b243658d23200e34da403c4290a3212040278807219b34e486790cca22310a487dc6830cf61b2431686310c9e1652877c0d3015d43ae07090c5860e40ea861d0ef09be43ac86183371f32356a5c8c5811f6d0cde5c88071039a0c5419b4b91816602f486243379b160ac43648d6d0836013c0538715101e1c3419b8d4d0dea22646bf8fc1083e43ec65548998d9a1b3c36486cb085a18e43318b910f0b184c5c643379b1635b420d82b1009e029c38a880f0e021c6440087930e9e226438d87eb0f0a1c5c40887590f4a43f46bf8337210a15e41248d88866f0ac4364834f00260f6413683dd066e183421948999b160ac46b6841b009e1a0c33d86cb1a5616640fd8581047622641c88395060e001c2408cdb00c2051c0a150c3a1de137c6c58d6d083601c469f8fdd1a560ad42c090c31f32356c0e69110a187430c87551118dea35b2887cd2b1b161a0c33d86c90d9635b4886c599220f16045c343bda1f201f41de81898312005287dc281220d186687d86390c32442e02786c92162182c88550b1809e1b24858510b886e) (ReplayFast.packedGroup 6 0xa440228d3720f2024a0b5c07d00e2013c341867b0d9210340b590fb211216641c58d5b1a42357c0e78581014e30cc61687150e32183440788010f4a1e4c21b85010e250e2e0b590fb21121034038804f0d920734053871910021e4c389879901a6435438c88010f261c5c408879d0cf61a0c2cc840d00fa01c41c5908519fa40bc2c083c51a3342941f18c9d9a3a0a4464e4cfd8e3220043c9840d00fa19ec34185990716421438b88110f3a01c46c58d7b1a5e120c1e2857d1b0e0f7c6c6839f1ac90e2e1aa838b1aee35ec66ec6d918651e66027840d21f61c6440087930e261c5c408879d0e6a1c5440787a50e02073433d86830b3201f436489250f320f5c1ed83dd069e10cc81290848f3310b4366853d081a01f40388799210a40bc2c083c71a5633f43058ff6924b10b4366853d00fa1b2c6c58d0d200e1494846479980fa01c4027800700220d541c580610322341c0ec8c1e8e270e3c1ca834f06aa44948178d7a82d7103403e8071009e1a0c33d86c902d6356c69081cf0e26357c84485990b02029c6198c2d0e2a1c64306880f10021e943c984370a020e52389c40d00fa01c402786c9084e35541aa8713200215dc2be86290c9e3572389c7910f262044400879d0e320f1405383e3055a069665182911a6505ae206842d00e2013c0e68713211210ac05387150e2e1c64407881110021c0439a879319ba120449281a50f32051c0b58061000e00bc8428cc50b0232d20d2c0ad00fa0692492c071039a013c053871b0fd61ee438b88110e6a01f40c186c90d9624948648d1904f612240fa8b911999337638c88010f261c5c40887350e2a203c3d28701039a02ac206807d00e2013c364838f072a0d3c003801107b201840ca819107ba051c18a81a30862401c28d81d90b0207cc67e4713839a02b42068071009e1b243658cdd0e26120486180a7055e0acc6958d1d0912120c13d8ccd1a52008c0b78140a1871c4c2408cdd084e1034216805d0d921c5c38c881110021cd43c98187210a15dc314864f19621e640b783b48f3302b40a14713884e07342068071009e1b243658d89014e0abc15990cd1a3a0d541488277071e327413e879907c61c4c87c4d89809e1c5c38c881110021cd43c98187071d337621381cd081a10b403e8071009e1b34367853d19ba029c15782b3219a34ac68e8cfd052214942018c9d07c62e8266ec427015a103403e804f0d921c5c38c881110021cd43c98187071e421424085770c52193c0d28cb1996215f46958489199932c66c4848919b906960a281cd00e21b24365802301b6038c13d819503220c540d24187839a01f4038801106aa065418a90cc80fb430c03e8187017202f48704899897a12620c3cf99030d1c463d28436877b029c7f78136830f061c03e8d52830f430c89085190902145403e8071009e061c1de87111132357c7cc841b1a8a32c41e882ab0386058c82ec0a70e2a1c6440788010e021e4c0308007071d2266861807d00e21b3436786c90c5a18c488e85770b12199c82e90f121563e646a2904d21da3552388c3bd030e448403e90c300e2013c44c8d5f0836326c388879310021c6405381c321c33e641e8501788860f5a7a9c34f06aa44946b94cb19aae14b46ac4899a242416a38fc0a70e2a1c6440788010e021e4c870838e87a3355c7a68d02877b061c86191210a2a146c28c848100fa01c4027840d077a3f740c58d5f1f3234cc6a282b10c7210dc3d487ab10021e243c9871f072a029c0c68898877b10340c390c32242145428d8519090201f4038804f077a357c3888cb1031a029c89183d0996319ec34185992236405a1dec04f0315061e86191210a2a146403e8071009e1b2c0c383bb077a09ac7a98d5f1fce447415890ab014e32c488f50ab8d96070c19d8d0299630d54240804f0e3220046584f538d9a1b24316865313d712f429f43bda242430c28c8515030e10b436690ff097a0ef20c5c40d0d9218b431886330aee3d4a0c3d12100fa430c038804f21f6357c20d818b2206326c3c988010e32029c0e1818704d6341c8828d0284d73d3419e8d56830f01f489090fb1abe106c038818b2206013c8618c9b0f26200438c80a7030e06340e1878f101e1c340c186c90d960ee4855904300ee00b403f83bf04d627ac7a681bc9937106c28c8481009e326c1a78355224a40bc1ca51258d920f6a881cf992111326e20d8c9a831701f489090fb1abe106c86185150a3614642408071009e44941e8818b0b02449c69082b1067a029c0e18cfc8317013c89090c30a32120428a851b00fa43ec6af912507a2106c33d86830b3201c41ca90170f1e06340c5880f014e1cfc88151278d921b2c817858107b63474013827aa02f106c80b8f53872a3d4c21b43d188361b2438a8719101e20043d2879308620e3c1ca83dd069e0f44817512580fa448487d8d5f083619ec34185992186145428d8519090201c40278355071e1e3c3c9880f10021cfc3d28719086e10c41df9125031a062c0539103856a440a892c6330d921b2c5c7860f17112e365c48b8f0c1e2e32891c71910021e4c38a880f0f4a013c1aa9001071e16042408d1f0a2618e46875121a186109403e86cb09c2447e19d8d54a23b3f747cc8d32a237160444c8d1e97131b2c80b8b888e230aac15a8d1e878300b41aa83e300fe))) (q (q (ReplayFast.packedGroup 6 0x1b2436580df039a42ac1328d331abe10946aa83550ba2361c5bf879f030a20041e08a150e0a328c0db8fd51975037e0b18fdd00ce317403e8071009e029c06f871710221e743cd8d5b1abe10946aa83551b0d1e6e0b18fdd00ce3174038804f014e1c5c40887350e2a203c38080df00fa4234399cfdd1a7e10940c4c71910021e4c38a880f0f4a3f7480381891a71037e033816300e2037c6af86f50af209246ae40df80e2013c053871710221cd438a880f0e0210b427d842b00fa1b243658733062a2e0c8518193032a1b646b281a301b6000c06f835700c233141ec814700920dd409247338e361fac3dc807d200e1b6428fc51f0a11019e0b18fdd00fa01c40278429084e09940338d531a6e359c18a82af014e1c5c40887350eb21e7484e4265839a073c6ad40678852058c7ee8071009e344c053895b00e2013c68980a7084e10a40b18fdd00b601f43648807193634b41578d5506aa34f4314863300ce203c3c787330f360e3c1e384810912120c1328cd31ab206540b780db0281019e02787010f4a019c0318437028e0574016851b1976328c0db8f6c9a7b0d5403e8071009e15dc800878f0f22203c40887010e6a1e7403183c7000609940ca4d2d82c63f74038804f1a26029c213842d0d9234cc86b8d2d1a6b0b543144807885a1b340eb85250a7a201a696cfdd009e15dc800878f101e1c04033806302c205540b3815d005600b40198c9b199e34f465b8c9f1a6a06dc23a8f5a9a27109c21481631fba01f4038804f0d921c5438b8187101e20442bb87010f4a1cd431490a90c6610cc21b8d131ab6423469f4d1387ba1b2421381870aee18a40558d131a5a35541f18ca5194534b603e86cb1b120c542808b829a270f743648427030e15dc31480ab085a01c469990d707c6327c652c2cb0125326e68182af19fd256e6ad82af1a7d201e36486cb16f2309c6108265066234ca0c3c71910021e4c38b88110e6a400484281871aa9058e7cc81628f630b1c13b41df9f5a029a0b5c2ad1f65058e03e816b02c6355c06b81df08121ec20efc16b02c6355c06b807d03be356c21087b083bf05ac0b18d5701ae01f40e781df0f631c4c6a98d5f1a421a0c33d85810b32232c05747138d921ec20efc16b02c6355c6908071009e107c2118d551aa642240d5cd5f06aa1604808416382d601f40b18409035643ec0ef8711881214543648fe7202e35a20efc4090a2a1b2420d88071fcd06ae20481ab0fea362c20d8c388357102487d4163835605ac38881cd00e2013c87d9089014e1c6440087930e26326c38a880f0e7e1c0428a851b1ad23d342968d051ad6058c0ef906f0346069c689895b19491c4e28c8481009e1c4c6b8471180fa1a0c33d86c90d96108421484251a2a32646938d730b3216046168c330ba21834834908b185d06ae0b5807d0e2243ec0d58d2b1a4e34bc36c80d711aa02ba0d5c1cd00e2013c38890fb211206ac0534d299afe099e06b80ae835742240b5807d0d0619ec36486cb0b3230e40d58581119630b45be8c33062a1b643068d3f204a30ba0d5c71710221d6439a81cd00fa01c46c1900701ae0c540fd8193032a099c7d480df04fa33140d5877719591c460b58711211233f40e68071009e029c38d87eb0f7201f4341867b0b3240146958d271a5e1b642868c33090615e469483a51a5940160e68071009e029c38c88010e9e01f436486cb21aa16045be8c33062a0cbc36c8d3f200a08ea86ac1cd00e2013c053871710221e743ac873500fa362c6c19007083e4204866c315213b4274861c1930f3313e41e24711839a05ac038804f084e108c6b98d271ad20d5415980a70e3220043c9829307210e2e0b7814285271b242bb857d0c52193c6c0416b8f320a4c690816b00fa430c28c851521f6120428d8d5f1aa61a0c33d86c9071616042cc878f186630b4407860d0e21430e03e8071085210946a98d5f1aaa16041aa90011b0e1e4468cc8110f390a4e14987998812103420890fb1ae10a4e0b5829321f6422428c848121f601c40e6804f014e1c64400879307161c5c408879d0e2a203c3d287010a2a146c3648d7108620f743cc83d71acd1e6603e8071222a0f8c8528ca5052234da1c5c04f0e250a4e0e6816b00fa01c40278429084a422405387150e2e1c64407881110021e943ce87930716348c6928d2f06aa3464149438b80e2073402780a70e2e20443ce87590e2a203c380867b08521a0c2cc8425015a01f43cc8d67071644541e2479980e2073402780a70e3220043c9871710221cd438a880f0e0201f43658799062a06545be80db0022000c0708581071e018486c8cde8f3301c40e6804f014e43dc803416b82d6354c3cc816b00fa43ec61c508d862a0654001806298731a0c33d86c90d9635b46b885990db230cc5c18c3911aa182c18a8c3d204a34da83cc04f014e1c54407870100c600147db50258d921b2c13b82d185a202ba3ccc16b0f32354a6c3d0a5078a34cc1f1829119451e660b5807d009e1e6467e4d61808a0242286c6d90a1933f603e86830cf61b243658d6d1ae2166436c8b83187230cc18a860b1a6e422c61e4799839a102403886c90d96109c6b38d230566029c38a8717101e204438687350eb21e741c583c5000e427469b829104ee329413e808087170acc055807107ba0f7c1f18d61194a) (ReplayFast.packedGroup 6 0x34f468b8cf30f323ed40d08cd901b603946b1c489215e330269ec067009e1b2c6778fb5034233540728cbd1a5300bc8594d1780ce013c365826b19e235dc7da81a119ae036c0728489215e32fa67ec0670852069421384090d9609ac6788d771a4a30e67da81a119ae036c149c3072131058e38980670d9630e41498fdd1a76339c0b18fcb0342039467e90ff1a03032406981c099fb019c6738fb5199e1b2c0d080e5196e052c0178139009e109c214895b1a7e2e041e1c3c300c312240308c9d871e2dee7e787008e27108c38943bb80ce1b243658ceb077634ca149d0fb1872019c213842916f62e044ad81a505660a4a61cc0b3017a40d2149c0750812019c02780a70e3220043c9826b19e61e641498fb51ffe33625c0c0670d921b2c67783bb1a6d2dee03386c90d9633941dd8d1c92b7019c36486cb19e234e41ddcffd034109ae0338139077e061a0d2c1d103aa336c7da8cf6830f01d402786c900fa029c2bb87150c52203c31990e280fb013c03a86fb2001019e7cc8067017a02ec05c807d1a2e06940c38d0104d635320c3c1a500fa019c05d80b3017a345c0c386830cf61b241dd90fd12b6357c6aa8d530ba209246ae858f0af230b24adc07d00ce02ec05980bd1a2e061c1dd90fd034a02c436486cb062a2dfc87f842112b60cdc819495b80fa345c1dd86cb0ce61a0c33d86cd0d9e0904124856f1b1a163c3608b7b16fa167c5c043bb834a01f403380bb016602f468b81870776328c6af8fc11aaa1744399cd211abe1a0c33d86c90b32354c2c08c2c877701f40d283151a2e1b2c5c186c916fe1a0c33d859916fa184c69e8d2e834b01f403380bb017a345c05c81a51a0234c47ee895b1a8d069603e8067017602cc05e8d17030e02e4341867b1ac6410c0d283bb00b63f7469f90fd0e661c841248d410b1e15e484143bb80ce02cc64e80b9017a410c68b8d6300fa0eec61c86830cf616042cc88cb18661b6469443bb80fa019c05d80b3017a345c0c386830cf6166467e85810d9230b4619860d08820eea0c3c6c90d96352c6ab8d83206a0c5419b8b7f1afe17446b98425030d345e68b84230e261c8a6accfd10f21345e03380bd016602ec05c807d0ce61a1c33d86cd0d96352c6ab8d09206a0c546ac82410492345c17b86c11b022a7c5c082f1061e1ae4660895902ea35f26accd570d96349c69ec301160d34b636691191b15019e7cc80669a2740fc697406780ce1c8a682c315060e2c1a64dc639058532660278fae96ab18e436c8c3c92b719ec34185991a8a347c6a78d4d0db2160461949258d9a1b3c3648d74900f10dc27884328e2335342448cd087771b2461e8c350c2630ba135cd45066e353a033c2b900ce10240b1826b21961fd43888d6c84d7058c2048413030e43f43898fe6830f0eec6b941638812103420583bb1acd019e0338163039a42ac19e826b04c9058e365833b030e019c0b18fdd00b60ae403e87212196201c1338d568e67099c69d4721993234dc0c48d531ada0cde36583150db22e0a0c4cd71084635a20c3c6cb0676019c0b18fdd00fa01c40278187066e3174053871710221e74492818900e2013c0b18fdd00ce061c19b8c5d014e016c03e86cb0e420c545c186d9015e035c6c143378572013c364862d0c621c4c86085771aae3d4c1579010830f019c0b18fdd00e2013c0c3879918ba029c19b8d570842356a19bc71710221e74033879902c63f7403e80710e660cdc21084251a2a06146b947998852108c6bf418780ce058c7ee807d00e2013c0c38c5d014e1c5c408879d0f3224966998d571abe43f40c28d548f3301c402780a70e2e20443ce873500ce01f43658721062a2e0c851819503261b646b280111b063d2c3cc90808e431c6c3f587b90e2e20443ce806702c63f7403e8071200e34ec36c90fd0a1234e41aa84f10789061e0388427084635cc6ab8d3b06aa0abc18a80a70e2e204439a879d2185019e0b1805b00ce061c0e690ef21551c1628c88990a29061e7cc806702c601c40278187216e029c38a880f0ec21e9438287211aa6201e7ee807d0d921b2c6b883bb1a6e0c545bf879b8ba2359a390d0191ad91c16038804f02c6061c85b80a70e2a203c3d287210e0a354a390c06702c6016c88b852521de34120c3c06702c63f7403e8071009e061c3908c5d014e1c5c408879d031234cc6af8185077635520c4c71910021e4c38b88110f3a1cd40b18fdd00fa01c402783370a3212041dd838f0312004485f433780fa01c46c58d3f066e06146bb472182c63f74364862d0c9e062c3908d5a8317013c28c85150902146c0c54721885a01743648d3f21d242846bb418780ce058c7ee807d00e2013c364818718ba029c38b88110f3a1c146998d5f030a1c846aa470580ce058c02d90ef0e361fac3dc84fb02c63f7403e86cb124a1b645c18509062a149467f418780ce058c7ee805b00fa01c402786c90c5a18cc0c3870521de340a382c4fb100e2d520c3c16300ce1b2431885770c5a193c3198fdd00b643bc2168071009e017436487051936029c85081868e0b427c7fb40678d960cec033418586aa429206fc6cb17062de42808b7480cf037c6a981631fba019c06f807d0d921b2c6b881851a6e0c545bf85d11ada10946b341859fba1b2c36c8b83062a34da06fc06702c63f7403e8071009e)) (q (ReplayFast.packedGroup 6 0x337244cc6cb0342039406d8fb500ce04e40278075082e174468e8cb7199e052c18381350e561fac38d80a7017202cc67f8fd7193d1e6e03381a50d96068407280db1f6a013c6a18d8b19ba01cc3fa872b0fd61c6c5c880a68ea70184844816300ce013c36486cb0f361464240889907b6009c012834f1f3633ec672902b08360e5c3cb87bb0ea609ec033804f2006339a44cc1630f361464240851500c2422433d868515463ed444c4aa39fce019c0278cfb19ca33c40c4858106aa2a8c1cb8ce30f2e07dc83f479b8cf6018434185992112058c033804f0d9206943cd83db004a0d3c7cd8cfb19ee40ac20d86d9072223ec3c988010e32029c0598ca91f82325a3cdc06102c61e6c1358b80972302e40598c08970319ec341859900ce33cc67d8ce519ee035c36c858111f202ba3cdc06100ce0694844816304d602f47f3806719f63394678858100f909ae365826a8313019c853416382c6062405680611fba062c36581a1004608fc341867b21e9062e033813919e633ec87e905e8313019c0b1833102721b24365818b031233bc0d0802304f634dc2e88d6721fa35a2198c06702721b2436584211a2a10946798d7303421744011827b1a75062e33d80610d0616640b180670d0a062c87e8d8319e6349c6bf85811f6a1b6466c849d0912305a0c5c067034a018484481390d921b2c0c58fb50342008c06d80e504f6342405c80b3052230242e88d071fae329a148c67b0d06166469f83c30661062e204806702721b243658cfb19ca33c482f8075052209ec64b81f501662e420b1c0ad00c21a0c33d86cb03161e6c65881a10046058a3cdc06703161e6c0d280612112344a3cdc067027235e4212879b1701344e05e8409009e1b243658cb11f6a068401180db01ca09ec69b8d2319aa32f4039830702963faa684c40900ce04e4027895b00e6029c38c88010e5233742e88d2519ae147c65f4cdd809e337c662851f1a5d256e204804f00ba256c68e8ccf00ea0c1c0538fef208d32c60338cee987302f4204804f00fa256c619ccd7197e3046039870d805e052c7f0418b8cf601840c58083015a1b2c0d080230d06058e87a823e81071b2c36481a1004609ec07280db1f6a019c09c8083084a058c377c1d119be335c30ac5d1199d058e81180bd0812019c09c804f02c60f0c03980a70e3220043948d13009e160466f8cc50a3f0c1c82241638cf61a0c2cc80bd0812013c03e8d7b1a4a256c66b8cbf03f601cc28f40839f6a19ec34185990d961b240d0802304f6408c07280db004a3f2c0d180bd085a10240338139009e1a140d2842b093a0f641ee861502c6431c03980a70e2a203c38687a5086610c428d852501be098c04186ef0c1630266868fd719591bbe61985011811185603381a50cf61a0c2cc9023009e362c69f8d2b19b6330c039858103f6147e183814b0c2a2d820b1d023017a019c09c804f02c60f0c03980a70e2a1c6440788010f4a1e4c218910b09fa337c8628d2e8787350c2c08d1c82c719ec3418599204602f4027833100e6058a198cd431a3a333c36c830716c1062e05e840900ce04e40278cfb056e062c7ee8fa720be10940d28cf7014e1b6438a87190e36203c40087eb0f4a1e4c3dc910b0a3d062e0338cfb056e02f420481390d0619ec2cc8ce50b020cc482f842519ee062c66e433180ce013c14886ef192d062e0338cfb19ca160433d86830b320adc05e842d0812013c0d2842b19ee1b6447d8163814e1c5438c880f10021e943c990b080c3019c36587131952058c6758fcb03420074072818b00ce0b8c67586cb0342039465d814b20c6013c2048427085235546ad8d5306aa01820b1d07702c61c4c65480670cf61b2c3428409084e10a40d28cb1078633cc3cc8d731f6a068403a8cd9093a036c2448c1116ea0cc461c4cb180ce10a40d284090e2632a40278b8100e60abc0538715101e1c0469e43c380ce10a40d284270812058c3898ca90cf61b2c34283c312b633c46bb8073055e3ed40d08cd7093a036c2448c1116ea30e6197903a87870f0c7ee80670852069420480ad0e2632a402786cb18723ed40d0802301b6039411f8577200201f43ca82af0fd634fc6678cb70e56329624490ae98730f0c7ee80670852069420480ab0e2632a43648ce7055e061c03e83dd07be0f8c2bb8ced192e18a40228ca48787019c21481a5084e10243898ca90d960f0c692895b19e235dc159807318710f0e0338429034a102436486cb07863ed40d0802304f632c41578d0185663472658c35500ea1c4c654804f0d9201f405385770e3218a4400864f0f2632c41c743c380ce10a40d284090e2632a43648ce5056601f42bb857d0c52193c67c41638e2632a403386cb02c633ac7e581a1003a03940c5806705c633ac36581a101ca32ec0a590630272013c2048427085235546ad83c31aa5058e3898ca900ce1b2c68b816319e609ae7e581a1003a03940c5cd01015d058e3898ca91a2e019c3658163031633bc7e581a121fe0394680418b8e2632a468b90fa82c71b243898ca91a2e18b431986310aee058c157807300ce013c206818b034a029c13587150e32203c40087a50f26437421990b51aed32a603380b9016602f46848ca91fae33ca68bc06708520694213840902c60abc0398713009e1b2c05387150e32203c40087010e52) (q (ReplayFast.packedGroup 6 0x61e364804f0cf61b2c3428189030e3f2c0d086f1004a036c07283db07b2102420f842507ba12740c581dd0662029c039806f199e34fc64f8fd720c10cc602787150e32203c40087a50e5209ac66c8d631afd09ae31c843283bb013c6a18cdf182233120c5c1a300ce04e46a68cd10e2232e46988d4f0db22ddc017814b00e6098c5278a77011a32820c3c067009e33a46638fa719f602ec20d80a70e2a1c6438e880f10021eec3d287930fda061c892834f071e1204244851919ed0626033804f1f6a33a47d38cfb0176106c05387150e321c7440788010f761c043d287930fda061c8928025069e0d5c676803321b5061e0338cfb083633a405d86cd0d9e107c2128cf30cc633dc30c8b5482c7016c364842721be2492041c15900ce013c0418097014606942128519224a2e04240834f06ae3ed46768cef00663274031408380c241ac03386cb0106351c6778d2301763ed40d080e51721020e030815920d6058c364867b0d961a140c38fb5034200941ed8083083e109466c8d271b0635fc24e83070db2122459b4187a0d6058c033804f19f633a4672902b083602ec83c86f7001608d20b1c6c900ce013c21390d1224a00941ab8f9b19da33a46778ce51f4e339c01980bb00c61c0440787150e96029c801840d0aee15f467986270c9a33e20acc0670272058c0c38fdd03123ed43778163030e3f740c486cb0342039403086f11f6a408c0ac804f0d9a062c66b8cbf1a7200bc0a5807303ba029c2048b6d0fea35cc88c8d7683bb013c410418b82c6061c7ee81890d96068407280610de23ed4811804f0d9a01d40c580a7082a105c2058d8b2232360a0c5c06702723f740ef804f0e2a203c380818b0ba234a465b418b8e2a203c380804f1a5233120c3c15919623ed40c381d119a9061e030816302b2422465886cb034203943788fb5182e058c844806102b232c40c3818b082a105c2058d2d1b05062e4d980750d96068407280db0de23ed402780a70e322004394818b00ea30e20c5c04f19a232e428f8d1e830f1b2c0d080e501b63ed444c8aa282b3058c03080670272061c7ee81891f6a1bc437781890d9606840728fb520463f9c027818b02b230cc69c41598d96068406d8fb52046019c09c804f0cf61a1403a81df014e1c64400872903ba146428a8481093214c40ac813683bb408c0278075014e1c54407873f0e02019c09c8fb503be1b2c0d080e51f96068c210833104d60f042e88cb303ba30220c5c1890d96068407280db1f6a3f9c0338139009e062c03a80a70e32200439481df0666174486490af19890cce0278cb7194a34fa0efc61519bd062e0278d3919ae32fc6bb8073029612241de418782c601840339089030e3ed40c581a51702020c198418b80c2058c84481870d96068407280db004619ec7da86f10d0a077c3828163211201840c38fb50de21b2c0d0802301b603940ef8fe7009e1e6c053871910021ca43a9816300c242240c38fb50f361b2c0d080db0de23f9c0c58333136630e613e8c988f371a1433d849d0d06166403a8d7b19ae35dc817848911810cce6a48cf519a21c4403a903a8317061c7da86f10d96068401180db01ca077c7f3804f03160a443cd8073211d077e36486cb04f634220c3c67b0d0616647f380670d9a1b3c67d8ce919e233942c08187038e06946708f4d0cc633cc5c48639066631a20c3c58100ea019c67480bb009e0c040ef416380c2019c3658163030e30e402d892519de3f2c0d080af01ca325a5c8ccd5172232f20c3c16300c21b2c0c38fcb034200740728c39124a02bc64bc0d50196070261cc16320b5305e6928cd7197e2e46183814b1f8d2e06033867b0d0a07440e381a51996146428a870d8a621262378c0b901763fec873418b86aa104c03a906b0d96068407280db1f6a013c05387150e2e1c64407881110021c0437887290e9e062c3868753999a32d481c90ae8e1b1b2c0d080e501b63ed402781fb002a00bc65783071f65062e36581a101ca3ed465b8ccf031634720c3c16300c2019c3648ce919e20aa403a905b124a18c42bb90ed038e06947a68ce082c70184033804f0d921b2c2048423085232a40d281631f6a068401180e504f6256c0c38d6719aa32f403a870c830f018436586c902c60684011827b12b603947da80670852069421180ad030e08fc2bb875292b741348488d308ea730e469d8d731a9601cc876426b9952013c65b8d29199d061e36586c900c2058c0d0802304f6039406d8fb500ce10a40d2842319521024027906b12b601cc0538715101e1c0413581871a4a335c0c58cbe84d732a46938cd91982062e0a59030830f0d54204806120d6019c21481a5084632a402786cb0d92058c0d0802304f63ed406d80e512b601cc053871910021e4c33d8685093a3f2c09c86cd187233f40c3838f0aee0f8c3888fe90696098c7eb81eb01be32aa0b1c067085206942118ca9081202ac0278ce919e233cc67782a900ea061c03e83dd07be0f8c2bb8ced192e0114049827d1fd101860338139009e1b24365806102c633ac1718d5f0342418c01280e51976052c0c58073056217446aa83db0812107c2128ca91ab6074c7f0418b8776058e03086cf0d92058c3a98fdd04d6062c0c4842d07ae0f6c88090fe8ea71d4c0b1826b19612a8e0278cdf1a8634bc0e883071f7e) (ReplayFast.packedGroup 6 0x29a041c0830e4506963c09074831b1b34367865d1b0632b46c683e31775062e26a853e830f1b243658b0d160e0efc581415982b22d8c309860b16d105663648b3d16b60efc58c414b81ae4022041c0830d961b243d840838d0619ec36486cb0106052c85381cd1aaa34846998d5f0ba216646a987330b0206345c3414b829633ac88881a48297444413240df86020a4a041c18b029619ec04186830d92166406f8d551a42354c6af8cd30b02174481b40df8cf6052c34185990316429c04186cb062a037c6928cd71af640bc1838b0a81bf062c0a590a70106037c0c3842102b1061e33d86850e09056618a81590d96077c0c38b0683bf19ec341859903be0a4e1818ccc83bf1b24365830719aa337c0ef9106830f19ec34185990d9e1b243658b0d161617441df8d2f1ae22c0c2be83ff074636320acc0610d921b2c6418c79221a324206fc3150cf61a1424e818702b2037c27183c11b15062e0a590a7010634cc69c8d1d199e0c1c341867b1a6e16641e184e11679052e041814b19d633c46728cc7060e19ec342911119de127467b848909ba2cc20a5c0830316052a0d5c0cf015d062e33d807f1f4e1a14888849d030e062c6aa8d211aa6356c669848909c60c14598418b8d0a19ec888849d21f61c4c36583150316037c85c81ab1a4a359c6bb830709122c1206fc6cb160e2dd406f81ef12b204cc1808ccc83571a1433d849d0d9e1b2436590b909c634ac6b68307161a2c141df8485160636141d083fe83171a1433d849d0812402c366853d01be42e40c580e11a4a359c6bb83330525037e3658b0701be34ac1838cda8317102436584e3217234ac685879901c20c1c0608b09014e1c5c38c881110021cd4394818f03b204d20c3c0610d96320c63c8c871ea234120a5cd331a7234746678307199e19ec34291111a6e127469f848909c62cc2041c1870106429c0c583310295064e227853e82b30c5436486cb02b217445c786d9221d056633d86830b321b346b88d8b09c605641d4853d07a2360a0c5c083030e062c0a583bb02da016403f86830cf61b2c2cc838b1e9a143c7ae81a304a60b5409f80db032635546928d7b21e60c546b78b0a832719ec34185990d92064c6908d571abe35746b785d10c6a31820c9c6c90d960c5439d81930ba22e320c9c3011a5d062e0c380830296102403f8fa707161084805818b1aaa34946b383331af6029c38c88010e9e43cc825418b81063e9c0c3814b0716402c210840900fe064c6908d53031606aa0c9d00b081202ac36486cb062a10d42708b7f0ba2343406080a70e2e204439a87591f52064a21ad0711ad10f463658315066e2de42928d0c871710ac21683a9071635546bb8d7b062a1b645c5438b8716356c6c5831507831744887438b8cf61a0c2cc84e30e42056439985d11abd05663658315066e2df4697857d1b19052e03086830cf61b243658c83190e322c64883150ba216648838c88810701640d980d3015e0184341867b0d92020c0ac8c7a810710a40d9818700b201fc03086730d0e1b2c0a580831ab634ac647831502da04fc18080db01c624fc39d8cc305f203e4543414ba0163554692814b21e605260a48782829743cc83a4083885206cc0c38fa70d0619ec3648685010620443c887b707160eec24a83ab02950eee0b6814380b2050a1c5c4e3201610a4204871300b2018436686cb190e322418a835517060eec5bc85070a6e12041c543bb8a020e3a041c4e30812034c389879d07760f046ab8d5306aa0f141ee83e3194600f404143c188121e743ac873509c643321ddc79d0eb21cd42718061219a321a199cd730182341a0c5cd570182340a0c4c06118fe0304646418799ce061c0c581888663033c0eec059015d062e0308c851a86347469986830cf61b34367818b1e9a34dc2cc8d3b0786094c32e8d41060218d45ae418b9a7e350c341867b1a6e16641e190828313061c0308c85019e339c02c8fa7015e33fc69c8d43082e3474029807f0d0619ec0c480a7018234ec69b8421078634fc2cc90828313350c20b8d1d00a61c6440087931a6e0d541e18390830f018464286830cf61b240acc2530297165469a4083858e024a03fc07f055e0ab4690407f9a0234ca033ca530c5101867cc8067009e1b243658061010633ac6a282e31f6a06843788023004a036c072807f1aaa0f6c1ec8d530812109c20f842507ba0eec13d8c5d1abe356c03981d30662029a03fc06701060b8c67586cb0342039465d814b00c21bc4831813900ea01fc6908fdd1a66256c2e88d5f02b2058c0e981c51ab6340c2148f4d1249058e0278fe082b3104c6a9407f80ea019c04182e319d61b2c0d080e51976052c7e581a300c21bc483190310e062044387815903a607146ad8d0307a23f5c65183e300fd056603080831a8a019c1718ceb0d9606840728cbb02961bc48188701101e1c9438a82a700ea036c02780a7026e102420a84810a32356a041c06100ce013c36481590106016c7ee895b02c6061c04b80a3038e069421285190a2a44941eb8b8109020d3c1ee8fb519d233bc67d8ce10a660e3c679878f093609aa0c3c6c900ce013c33d86cd0d9e1b2c34281871ae2351c6778d3701763ed40d08073004a0f6c1ec8409083e10941ee80a71ad2198c6b6849d0e2a18e45aa86d9101e306c3d284fd0869))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0e18d87dc95470b1c1a34a9f89ce2332543c07500e617ec2f988e511de17662a285d895070c8c19d4a7780a61e5c8078fbd202a002c11a4a5387ae0f6c1ab8406949f40b43c84a3b817a02cc05d8e2693670d544adc39112b32dec031489981aa4022410c05109121cec7b5813a866b0aa419a48178176018a409c5510785204618c81890669203e019839110132dec8334801807a02423ffc0eb05251fe6055862f0fef154431647f58c6a15e430b47ed860604d23f5c0f105ca066202fc1c700bd0fb609f8145091e0602040c0b7006e0fb404047e58d7216a2171c55905c51f7e3bb81b700820a5c14a87cd0d2a1f523ecc3f70fa91f5e5b3838e866301cc15783150661069e0e181a68fab0d0c36b47d18bee15ca32dc54b0ad9195e32d86570dad1f3e19f86d68f9b049409680e717791f26317862d0aa215ca3e3c4b708c208223e0c52908611efe1a8838e8f771c0484947b981c605123dbc05920a9069e01681a700bd1ed600983908f6310a431747af854e15ec31b86168f5715442ca47a3860a17c47e482388cb30c142f846558cb2195436b479d87ba0da23cdc48902751e66084821b00511e4e3b482c28f1f113c333478d888a199a3c5c5f70dad1e2601180ed05f208b23c3c3770c023dc42b647859fca17c23c1c15d20cd0d6e7e2906686b30d6c1ac868e8533010c14c83fd01251e068338fc50be11d663718f5486830d0436b40b5816a00d4142875884cb01040db82648eeb051c849475f84721d7680683908eb74104031475980de3fd23a9c0531f6d1d3e03a90ec80fb104c03e46f780aa1bda3a5c1c51fc51d2605e8430881f103c7fb418580ea0612286c41d0a191d0e15990ea8e7710547ff4735838a42b2399c1c520d91cc620690848e571a447ab4063809e018a032c04f00c9063e038818e8467014c119408180de0202134c07304d106460388190832b01c40ca439380aa0e4a1c8c05507210e3e02a838e872f01541cb439580aa0e5211bc053046d08ee029823a846b014c11a423980a608e209dc051027504de0288136826b014409a43c580ea0f12136c07304d90f1e03a83c68e532024398472590121f3a391c8090f8d1c86409875a8c33200430c471d901e425a38dc80f0fc91c663c587748e2f1e2c3af47158f821efa389c7c10f691c463e087ae8e1f1fdc3ef47058fee1f4237cc7f70f91189e40b86268de7205c3ec46f1902e1f32377c7890fad1b1e3c487aa8d8b1eec3ea46c18fd61ee235fc7eb0e851a16408878c8ce720443a4466f8ffe19ba313c7f90cdd005637c80148c331bcc00a405f8172013c02f4615862a0734157833482d7014c0b545f181c201447ec45ef8d5a3e5a2f6c6e31efd17ae34886c68bd31a447af45998d223d822b7c6930add0bee34b82fa8b231b242f5423f80b608fa193c6cb064d15d634886be88f31a5423c45738d9217ba09fc059027d051602c8144828301640a0456d8d2615b22b8c6930ae9147e349857089371a4c2b9447f8d2a11fa23dc69508f511de34a847688fb1a5423e44358d9217b21e8c6c90be10f0e36485e885f31a5c17c42fd8d2e0bf21e0c6910d810e2e34886c486531b2c19443258d960c9219cc6971ecd0cde02d8f3480c30184648433380c23222188c06119050bde30086d680bf2a0c02f42e38aae00a2150c7f70eb909960638091011e09940f9429380b205b409f414986020522148cff30eb109963768f40834b01c40e68315056607ec183826d0eb220440d241b38a6207ca0c6cff10f0506263dd8786830f02ec83d41498566014c0e6814920e905661828fc681bf018463c83051905020e3c487a280cf11141ff40398d9a0d1c0418fb5030601843658067007209041238c8718f2320406f81d106063f2c0d081b101b60c4463a40df80ce3f7404180611916321406f85d1192104e6012838881bf018463f81c700ea3f7402d86cb0e2606242bb823f00ff008c0d040678106060c03086730d0e1b2c0d98fd71f9606840d88023066601fc03382e3190e34846518cbb1a66093483282f91a220a84182829280cf19cc3668fb5030604e47eb86cb0342008c199867b1f9606c417b82530d821a0c12686cf0ade0a8406f868705f2036c00e80d305aa02bc0338a5304ca06347a684390522061c0ac82631a363314149c2f11475063636784030319099606f826519ae32fc0a68292831b05640c643338d921b2c13d42f780c21b3c6418c8b18f231d464283070ba2078c0a68c91128e1c4c1df840312810a461488d3685270744341867b0b2204d439587290fd620043a8878306720a4c6978fb31a850a4e306829280cf1b24033426580a2014c66640838e4609940418061048e31ea132c26501061c8c0308247190d0996391808305ee06cc1998247062a3f7403086830cf61b3436786c90d96322c64882650ba23d34124865d0b1e2e3217bc08300c20bdc1238c8a85ef020c0d98333048e0c5419b86870ce6090417b80611902034c36582c721fe1ddc2148c751ea20bc454f433780c21c4c64680d30d9e1b2c639840307c62dac7a8842921fd0cce0418fdd00c2091c642418980c232140c48c8d19120abc205805506aa4042198cfcd04d90a4e36486cb05260cbc3c28b8885272d743098b6284cb01846428f51066e323a0efcb3d1682167459d40a78e36) (ReplayFast.packedGroup 6 0x56c696c1511b2934ae02c8d2100ae348e6d0814d1b2d34860b0815d02aa38d268ec23b1f9204ea3fbc57d111d1eb66958d1d099a02b426185171a52348424f805b00ae1fdc3d68d231a4a194c12d47ad815a145c02c80570f5934ae68e80ad0986145c69084cd093e016402b8d270fee1eb644788d9115a22fc667845b03ae1eb2694c05b00b2015c6ee81551ce1349e056805b0aee18bc6928ee71db615e47744d259a4a3c842bd8f229a4b15f42c08f329a47016c7968f1d0afa3b82690c05900ae0e9474a81551bd9347626b8d1c8fef02b402d86ad078216542cb86e30fed347e02d80591d220c1476d4d1d906e139c41a4d1b802e007c300860504591eb629587ad1ee933f61838eb499f733ec67e4d1780b2015c68b8daf02a2370a68bc16102aa396a3dec5490b291eb63d687bc842f07dc3c887970ce63ef43628217046e0c2c2d34d158e0e1e5485e838e866b17942f3858e838f071c19a415982aa056237bc6f70469344e0fb8d11856a08d23adc4310eb61ea2686c6250aa2163a685c0ab0c6134261ab83d29a0f138c0ca4d0586be1a3a332c2ad0475198633086d30cc9340e1c380470935340625e853719423cfa67fc1f119fd178621385e106be0f5267fc44b0a7933f6412883101fe20a267dccfb108a03f44254cfb81f603e44364919923201ec4824cf9929a167c4a54cf78d961b5a67ac69d0d7533ce266820899e315142b04cef8d361aea676c1bd037601040494cd38a92334a675c60b0a8e174a674c605011a0a7a673c36f06fe00a209cc019027133961a382b90c7d338e39187f299c31ab466fc6e707813376110829a99b71b9c26886c299b30c0c75e4cd783de0d2266ace8b060239d2669c5b10ad9334674383051da9333e0998e5f02c236ca666c6e7199717341e044b5898612d2663c4d30d8512fe25f84b4998b07bc1a64cc3888614fa660cf3b0db932fe16a8666997b1a2c5de4cbb8df21dca65cc5450ac51df6387877c9367104c4d94cb78e52206a106c2c70699082e105820d0d1d32d6347820d065532ce29885169963035c22b4caf882e0d542c08396995b16041ca4cab81c20ef220ac075082a1c72654c2b303aa405208ac11505f9329e1918198994b1a8c36e4ca383fe09ca40ac8151005328602c8496993f15142b243e387c60f7c7024c9d8c7e326637e880a901320241c74c9787a217dc1e94c9181aa031c7054959881a25641ca4c8f808e04a2646c5f70b21322e07881a0877b01441de4c89815618b2526c2cd0c0a022414f4291854a0af41488a4c84d30a940fc827f04d1318620d8579072130260758144903f0c8c13947b38baa0cb412f83248e271c4c40f87b30e1e18342e986690db50a5e14b8b7f8192024a5becf3d0dbd2dd604681c0960b2c141a64b0b89ae1662432c1ef10c92c160a5853e953f0c0c7374a878a86158a2f5cfab0bd523ee2c286f10f8523de1108bbc91b7044417c48cd86da00a2450c11905f104b637183c0824f04b400c812690af183436e482386ee15b2264c37b0ad901be037885709da2332037ca9f11b601bc47b86e50992208c45048f38d1215b2264c8cd0992139c46d44c980de23dc46684c9191123be2218f7c91cb1b9c36b48c18be61b5a457c0cb08ad22860f588658a7e14ec0a5834c907b11dc33f86c28fc7158439187dc8fc31b8c36b478d8bf6199a3bfc0cb0125188633e856e896b1abc361406f98122dd4457806f093e233423f837516f901be5ba88af00de23bc25a8805107a239460488fb0d361aec2cd85a311e617cc54f88db098e1ba422784790a6e197423086210a310a260f786ed0a7d01be03788a116fe20f4472806f11422c143f087131812323423c84c709e2236a037c83d11ca2c143ee87230a8a12d440288fb0d361dfc457806f0d7611c42b0406f907a23942d188f30bfa166c3bf88af160a1f8c38b806f00e613bc46d86e90f1a0ae4165828910c91dfe41e88e5160a1f843898c0918c112d641e88e50fb612d458288ee896b12d43bf88db0dd21f6c54386c9119a13a4585477f8efe30244604c61991a0dd423e44b58efe302425a88db118313bc4578c8d08fa13c4630466b898e11e225ac83d11ca23cc2d1877f0f8a302447d807100ea2dd44578c8d08fa11e41b184b50ac223043358c8b1199323647d807100ea116423088cd1182322e28284e4991313a44574c878b7a15b2641c2e505f131fe1c0847c90f31bac16a865e907b31fc46d8c8310f220f426784ef115d320e63f8c09190a22bc27788da98ff320c63f4c8586f611fa43ccc0910f1320e60484d5190531fe6048c7f190720f443cc30f10f2320611382fc83271ba40c94c7f83de302463dc06d030131e62308478981330244664c758dd231ce2fe82d50f1931a6263847698c30dd44504c5d8702126a604c4ed09d230244574c398dda30ce34b86d68baf18342eb4c178dd21b5a608c6ed03d60d22604c857023e044c43c830f10792e4603683b6971f1bac5c6c2d506992e2e34287a69713088419c4b878dd61b5a5c1c11d08f92e062a7854d00512dfe27a88ae96fb13ac4504b778ce21b5a5bac4e911992db60f880ae96d7047c17d4b63822611e25adc37b08ed2d562638536967b0b3c1a64b1984de1642586c54b0add2c2e4578b098d2a1b5a583c2e506492c1603a80730bb1)) (q (ReplayFast.packedGroup 6 0x2d042808cce953724f41868a9a9ff70f6c20f84069db300a40918ed897071404603438387062e0a7fbc7dd0e4633c27a8c1eb1ea13fd6012801b02513fce4ca830916853fa60108fe89fe31a4437286d69fdf119c0144fed9f562ba25c3c6cb0d262e1a7f4c0ad07b5125635884949fcf1abc24a4fe386162cfa7eec46900513f661858b2a9faf168467a4fd58d1219f424a4fcd86ee334a7e5c60f0b423e927e3c0eb03353f162d1863e9f87109c3164fab89ce2b722d7c5af0a923eaa7e0c2230ae135762d78d5c9f7f0b1c11182a29f6f16bc6704fb58d46183c36d4fb382ee07ca7d7c4e715792fce5f98bf89f5b17042b64fab8d5a163a5f9c60f17e53ea6306861318913e9e306861317e93e8e27f8501178d3e5e01482ed1eff11a434747e18d221f827bac44914a53dae2828cce9ecf1ba429e4089859e3d841ed802106ae0224869840681130b3c7b08089015d3d8621e84271b051ee63dc817e91cb1a444724bf78c162fda7afc60d0b46361a7aec44309a614da7adc60d1f493d5e387881d0db93d4e22380d89ea3110c29e4f4d8a9216c42b74f4b8c1e32927a0c2cf1b053cf61858b469e6b3144796c30b16953c8e2be8d869e3b2c0c67a4f17858e0a8a77cc5bb0b253bde18589da9deb0c2c5944ef386162782778c31b0d7525ae253896a9ddf22cc18588849dd31a6c68ac6a115351d6e05e875a8f3308943cc4331839a0cc23c4c0e30f11017e0b0805e91f7167447d46fb88321bea683c0bd1a29326e0618c9a9953014c6544959817a2562410c1d310411fd620d87f4830f0a9c0c3407d817a01f2656c1cf1a0d1fb620d8cac8f1f07443f6450d8dd21e3a207c0c1081d0616209818483ab0754286473b80aa1cea1a9c40b06a52cf63758b3c9dc31674543472b8dca1caa01cc6c9004202b41ed8f99007112fe37284be9db30d5c23e4ed582de3db2766c5810ded3af62e583b09d67084c1454e9585720d3241ec6d310793a1e25b84769cf711dc33f85749cb71fc431f4e45898a125a6f0d05d000200344044d43860a356a3d6c0ad1de2016c76687ad0afa3bdc2c08ef90aee172c31747ad8f5a350c7438ef100b239ec02b8de102aa210426184d3106612242d54d439a861eb472d8ef70b46015c02d80591cf6378412d815505aa20fa3d6c0571d0e3bc402d8ecd00b239ec6f08147060a037472281751d6602e40e281591fda02947de87ad046d350e6a1805b1d9a016473d83051d2a223275ac68b0b293a567438057003a005c0568e5b0762378402c8e7b00b63b3406e8e4508ea0c1412c8ef10a92089c6b18129110e135424485171de93a2e2a585f50add350e74380591cf6015c6f081551076133c26a8d429cb73a1c778805b1d9a016473d80571cb63782743c0ad1de2016473d805700423bcc1da84850b9616ec47888bf1a7a23e43178ef90c1a23b464bcc970b21396e1cf87831ddd389e05d86f68f070d4401983051c4e1c047e78fd30722029411c40dd860a055406e802f0f0604d4050809704723f0c8334783805e1cb47b48fbd0e0e08e404c87829c7f0b9419347b982861ee40c04e35884e179431546f78f5a1bda713c15500c919960fd86649bd313a46f44ded86ca327a6f4c4f709ea27c26cac90909d213d44b0490992da13b4484415f82be36526e1c32b051e2efa6cfc56719c618fa6cbc529086d36360fb82b30465200606288009b171a3c1ac8d898aaa00a26c3c69b1f461b6a4dbc955127a0c2c4db4d838dd6198a1a9c35307be0f126c0c32b067535fe10282749afb058405c906686d300ec2af83689af7109428a4d798bee155c1e683c29aef163c35881449aeb07f411f48fb8a862a1c30788fa808b01140474d739b3e055471f4d71894a12a42558bea8df701c402a8483039e1bec3df4d6f9ade22a425388a49adf12b425188b89adb02b405480570042005c2e285cb0712115c1d74d6b906e016425084ad1066210424b84fb0b5534462c08d109a6b02b42fe8d349ad314b42884d6783a6122409b4d658ada1a2423e4d6380b61ac42ca4d5f860e1cca6aec5490ad9356e0fb82329aaf0164344867d093935560fd87529aa70ab480e4d4f803a005c34b8695025135363ca900f1ed2405400481369a9715242b74d3d8d1219f424c4d378a861582694c2b32225165e3758cf68b27165c33e85929a4f3f9409a4c7f88c231fa692c69b0db532ae0e58caa9a3f219c43f821311d1256e10985668fef17f42f983d48f5b004c002895a8b5734f42668d290dce34f43d686b50b9a0f043568d371a9635346928d1f0b561fda692c4d7105516ae05e8d270c6610b402d8021002e10346a78d251dce424c384870b0d8a1b1c2d584330aba0f741c44d259a4e02b469286310be632fa6a7cf170afa3b626a6c4d71075352e216805706c60ec23fbc05b00ae1fdc6ee4d498066419c1b486850e0534ae02c80571a55351e08f81f29a8b1c047e7838e9a5317343738d3d099a01641e086ad1a6e350469487f71a8615f40aa8e9c9a8722b427788d88fef016402b8db31be20c143fb4d4180b2015c6f481551d2134fe0998e969a7b1eb421680570b9a0ed2407c351101d34ee05685149a73016423084989a6f02b435785169a6b17dc3154d3380b2015c6f78db3090a37a23d6c7ad1a6317342cc4d2f82ae3682695cd211a56) (q (ReplayFast.packedGroup 6 0x432e344868d06ba2efc1ec86010935432610e8c5ca1834304862cba717663082860c3752182431486484e719e630da864c67f09ce30dc66d8b3f218f0c244c850c598424314863847d02263f9a863d0c118a219fc66d8fe69ec311847b04bb389d62eca862c4ed1441430e35e856ca1833cb4859c30b09ce2cfa819c5c50ad92ee61c0847d0c023fa4345854f06be42bc1ed80e5083e42cc0cd46e38362066a044c0891fd22ee481986e3216f2b94847c4e715b141ae09f849ca06742dc1eb8427083e1b8c8198ba7211e3142819d0b70dc63cb45d3c4f109ce2e9a80cc4f320653f9e5a58309133927de27984f113ed2e8e5d984f914412e0e27f8b82971b13c42738ba28dc702245c686e3099a40627b0c4b91fcd3d062808de8971b02247f48b8d17733d8485283d9004e009400d835d1771316e2a38c5a976f3d0427584e7176d3d0661284f117552e3685b83d7084e107c7a08b8c8cdb19b41794b8da16e2e3404490c107b20f5c213841f06ba0d5c23e83b921860cb483590bea1871bac7bd81b1069143065c68f1ca17f42fc2738c591f5e312a85fcc311f5e30fa85ecc2909ce3112064c0410192023a85cc50509fe305278ecf1d184a13b45124f1d89ce13cc50c4c87955a13ac5694b8da16e0f641ab835d0036009401383d7084e107c5c68fe901120ee46438bb91db22bf423e849f022642e454d8f1d15ae41ae2da906aa173424454850b7a14a022281ad0b51f5e2b5a3f1c545206a167c3f14ad795c6139c56b50b595be139c57550b3870600a41ab8407216306d423e50af84ea0caa56acad509ce2b8276cced9139213b45694ed989ce13cc4e34b8d9fd2022485283d707b2107c013802500360d745c68bb98dd63eec7b381ef1db12e3685283d906ae0d745c6847d02262ee2856c30b21570c3c4a54bb986160c3c4a384e712912eb65dc84e709e22eb2854c30b214f2d1c2738b3a971b42941ec802706ae0d7400d80251fd21bac76c847d08ee05d45c650a58d2a42162fe859697732ee42758c26975f2ebc2758c1c8ee33d1435d472389f22ad22b2c7710e460bcc8428564963b0c2458e49dd86162772851c30b061e2412850c30b1629427e279885aa13b153c10e856e8b5b17ec2a485ad0ad9425e358868ea10b0d8c07b847c9f733ee44fd84f114493ee627c84f3176d2e1e5c384f109e627d25c3cbaf09f228724fec9fd177213e451349fd89e213cc4fe4aaf86021f743928584942b285455684f91391285627884f3138510f655784f91395022650a843d1f7217f45ed80890dd62e1c2738be6811302247dcca15087a0f5c213841f1f72423c5fd4fb9887a285477acef5158510f67dc843d0d9640fe2fe87e09f7310f41eb841f084e423a7d7c613206a3ee4652412d8b8e04b221ecfaf0bf610f2643c5fb190e0f627d7c6eb142a425c2fe8faf01122e1c81f904597be139c5f5503f8bfa1bac0448b87142a0c2c536cb2109ce2c8a535ca6b09ce29b2044c5fd01113ebe84b85fd0dd628541dc8abb158e2b2455f85451f5e2e1c55e84ff1bd2421481f8ac09f5f285455d85fd0dd60b3c33190451f5d425e50a83d7212e2f7c5cdc4eb1735425e20f90970616426658884eb1641425e3758abb20ea27147dd8fae9e8317fc7a049ff93fe139c2768a0093ff2f5427989fea10b174c7dc8d249e3b40d42cf8f1c9bd340d47dc908c99ff13dc67f4a15942a1b4c2fe908507ae107c7dd8de8a1230c34499508f8b8e41aa842ca150bfa41e2529c30b1625285627b8a53210a3d8427486e91f762852842ca531ee940ce2738a149eeb13a42778c2094a740cc5294cff89d213bc5074b879ec23eec67f4a53970e42147b08a531ee93d8620f8f609eeb3dd47b381eb19fd3dd68478de894a7421437484f7077242447ba84490a6e127c7a08609084e294c04684e9142228642a285d30fba0c6c677859b05961432848d08509ee13a427a8a1b175a1124847c1eb1ecd423630986a30db5421683d9085211713a42778c24a10b13a484250898616292a842c4ef21070c2c59c50818616292281fc609207d41fe03683b4a0f713a42778ad2a0f313a427a84ef1741401627484ef184d10f664383db07b210f421390049ec311241eb4cff8dd6112467f85971ece3d8433c833d1ef60c940cd802304e93dd61eb8427083e3d0267fc3db00363dd467f808e972f13e45cb5077954e13e44e2507589f22a9a838c593048e0ec2836c6c50f2d41ae16a8660a0d3135c698506589ea2a22831c5010db5418627a8ab6a0bf13bc4ec505d895a2b8a822c6e910da4112826c30b1645412e37582d5068d411e2778a24a08b33fc0574d8385aa360a821c4490a79410616c834ca07f11142da865ca073010c04a50058dd64012682c35d1a0940de1858a44a06b151c30985d2a0671a443718cf6a06316f42b749efa06240cc4f784f1140140ce27984f9172940c627a84ef09ee27ca817c043012140b665d82f299eb167c67a502b84460a72331c41f084e198a812c30b13a5408e3098ca5203b0cb41a350198b8e3d5280bc6b10b1d404618f868ea017109c3184c8786be0d5c643500786ba03cc10183daa00b16f432e500387de107c23b846307b53ffe273898e95fb3cdc23b847906ae2be6085802895e72be457d8afd1f962bca581cceb16063f5a7fecc0d1326) (ReplayFast.packedGroup 6 0x15c02c8fe907fe05fc0bc83a5036a15b434590ae9e830c2c4454f2d8a9a40ca5b0c601174e11ac04584df18a1126e34d86a10d3a2d82235c6890d1a11ac24d8197177d3cae02b805b04b5087e1bd821e9d5f21cc6284ea795ba129c5654e87951a39ee186892e99e72a3c18689309773127c23f81131bd22ba456784a9127523ce2a3860b0ba91af6316858e843f087c26ec2e505df047c17c421f843e0bbc24f84770d12170426e86d30ad90bbe10f82ef0b36133426e85ef88ee1b4c47942ef85de087c7e686bd190e2b442f784cd0b823cba568cbb915be13f45684bb98a0213fc56546bd8c0216bc35e8bb919e5087e290821e9abb357449c4d578a2a355a717c935061a2a4a6aec30d152d087e177821f1aba047c57945ad80ae02a405685ac9bd337a449884ab159937a625984a71259357623e868d05f20bbc10f8af38fc2321a2d6c4570761087e10f86010b5a17142b685710d1615345794bb98c021a24346846318ba2bce5df81b5174d16b630082ef08fe11f424f86890d1a118c2328a5318ba15b45df8ba7074a022c1ff83b91fd2401c7a481ff064a0cb481a8af2843f144c17785fb0b5a087c2de856d0d12153c2a6847d07b2042c08e811f0052080c438888110d621ec43988770c6213fc30983bf1e551f8627884e71555087e2fd87e11772022462e82e5043e08ac08f8bbf200e11f2692cbc5064d31465e28029186b065c8574bc585d60bb4014496189e2139c4b04bad89e2139c5894ba79ff610125cfc69f0d422cca5cec30910812be6185830f129d23461ab83d4919f0c245a748cb861642822f7c5130bde3f32177c37b05dd17be1c383730a2611847b184b908f2042c26f82030a29137e34986cb05d6153c34742ef85de148428944dd899a170473d42ef89be13741bd82ef175914862308e8685df14841778601080a139c0458601187e23545cf4527861e26da290c4e719a5137e1bd84de8a3b151c30987b31949137e69288cb09ba1b2c7a084df18a22e9c306851d0a021a9436d881d0dfa2edc47286d30b8214843208527099a17bc3148f308a430ae466f867f0d0219f41a6847d0a3e06c45df451d976e3f342788b9c89bf0bbc7a08601178a1014216808b119e2344306851d09be16ac5cf44df91a62be45a1856d0d4e137a28ec2ef1e8218045e2842d080a022c46788d10c1a14041778601080a3abc04585af0a3a148461a8fcd0d7a22dc3bb8af921863aea61acc0f185b3e147f94c0b86122652468c08b0c02234461d8b9f95f23eb2467cc35186e233c7e68d5d15f2302c616856d0a021a945cf4d2589ce137263fc4cd1a61232e26e88cb09ce13c4187894712c131462788ba897670c3c4c849478226133c23f48cb85de13747a08601178a1014216808b09ce3f8c5d9860d11961fbc79d8d2506160c3c28089471f0a2cc2465cf610c7a166c2b6854911962be25d9c30b16812e7e2cd860f17851f862fd86930d962f1420286550ada15c4344868b21622efa26ec37b173e309c17784e518b22eb436587e118ae314c30085af080a357435e8629189a06d430584dc8fc317ec3f04b9f973e0dec8418c2516722ecc23f84d107d12ece08983e9861226321f2c3e907ca38ba57cc6890a9e153457c847c973f0dec5d98c511e820bbc63f8de90c1a13ac5db8fcd173e1414352845f0db6206c58a82dd0e52151c7db8bb09bd313ac5da4c7f978a18042028eaf085a16bc6f4860d09ba06d463f86bd1d4e1a9460a4eaf94a618a2753c60108fa31fc34490b90ada137e2cd8bc289bb137479584df1d4d137626e84e11d5d37a662a8fcd1aba304c3148fa9189214146f484e11d5e06d435ec47f08fa1af44794c5186f60bbc628830b0e25175e306880510061f6c79d85d709ba3492628c601080a022c185830f11162524089847d0d12432479b4bb398423cb462886e70b5e2eca7e6c461097211da7b0c60f0b4218f27a0c6930bf6165a26dc37b0b590bbe6bd82ef09b5294e3008fcc8b5f1a4c3008cf689b7136c86083b914a63d8480183d7084e16bc5d684e709e22e747a08ba4a0071a4c365860107022ee436b856d0d7a400c23b847f080e06d48654a538112430426d8a5309ce30fc669c30b1689294e27884e7217e334c5298bb699a71f1c66950d7861e251a669cbb90c020e042b6859b0c1a0ee486b830b181e14046f48cd31861435e5a18b310a02129c6c350bf96820c2c61d4afd8486164a3eec3091341136e7f486cb09b6239430083d9004e006c2668afc8e272ce42758b1489b7136c62c84e586162d4226dc08921ae13943898f8508c243041dc84eb0fba0f645db8b15004a1a6c16e813f09b612743588bb08fbb3e141dc860107022ee42b690bf05ba1a9c18584db0fb942fe5a790a1861e2522272c4e50e27420c61244e5a182022486b83b909d6428419690bf173e117c2828f7b0e26060c27250bfa182022486b83b90c020e0485f82dd0d4e136c5dc856d06161f762d98c4a89b733ac2a38de90fba136c39450bf8c020ee459985051bd23f345a450a189d642fc8508bb6a17f18047e68faf217e0c2c5a450d78d96308c2758bb50c02239462a830b16992ee63448bb8a1ab183435286dc940f281c27790d4940f2f9c2798a0699c316e467050d589ee2882860d0c121a74334868c4ef09ce2f6a866cf7517cd)))) (q (q (ReplayFast.packedGroup 6 0x24824b6ca7f168a1a8465f492f92da229c5ed8f85125e11641868a8c97b711644b68bda985b1bac6394bd995b60c345c781e3125d229e22c896d036a229c5ec8c2d19a6129c1858b3099a73f8c34d9081197f084c18584dd0b462d048528bac985b06d44b68459114e334c5eccea715b22b7c5688f5f15b642943f048a788b225b461588a721b12cfe2778bd8914f3f8c840869b167e084c26e859b0b4611ac2778fad0bfa1bac45390c3197d2f1e15c8256967f129c2568bc688b3139c3b681b512da11646168adc88b31db40da896d14fa30dc6078b3f15ba084c2808b430d4a151434a82dd08b23fcc5db908518752cfe0da8c3e88b3206440d84590ff525b617784ef12d926464c8830d167d3dae34f86a116613a7e10d8225005134fe186899292db1db446d896d199f25d41868b2892db1db46158ccf12da12cc69f496d91b625b44a184ff177a08445df82f9197206c43e18b8f1e763fcc4bb4d3f8d3631ea667c8db0b462ef45df82f903622e3c8584cc1977e06c417c4cb7932e0c345a24c7ba1da1372617c4c518f51db63b68c2e986b119c2a99096985f06d48224a7989d229e260ec30b15cd301e03683b2980b09fc86f4bed948e0c2c51f4bdba1b22f5618590e894e73fdc86f497d8b4625da3d9c4e916711db60da908a8e430b5c229866089bb1aec7a28cb8843f12c4251897e836b080c0da821f168e1c845f18d3f133213741848ae08e43087c0da82030d2313a460e43e999821fba10fc1b5043e0fa45728f7517ce34fc7f343e9843e06d417282f9023e433210fcf81036a1c8410f83e909d62ab458a846b1a7e0c244b143e995a62ce41f4846a843f1c84373869104060b9410f82f9036233dc1a682d50c0d1c862a281b50d9640fc39087b30eda29cc4be8a4094e706d439087b30eda13a45398b33159a2f2469f830912fd29ce0da86cb207e1c842a287b30eda1a9422f850514e6084c5ea86db1032206c3e2872919722d342ce8ce116912f56670856494e706d439087b30d9640fc3b6850509d2144c5478ae7157a183469f8ffd126204cc67086291d3d1db65698a79180a2ce410986a505ba11cc5ea83e99a7e0fa2239c54508b6189c3e1876d193e11cc179497d94e6292c4be8a808f672d445758b831a7e0c244d147218d9640fc28986e7036a0b947c4821f1ffa2ef417c8211023e06c41a68349057209341968b830e4213a45e48b231ed625ba390ca790f661c846114b83a00a2fb2565c02318691c863068545103220743e287210fb61bf464f828d0ba6432c320497d8d4a117c2828c068f67301461190d5184d1b8604581c08acb3ea43d98c56836b3e0410181b517062b5486d8d3f09ce429c184898e836b06d4273856521a22cfc69f90c68acb080c0da8acb09ce2f6c69f897d1a7e1b2c2b2903f175a0c244b045658a02139c2b28a491682084c37088190f8a33840ef8cb88acb34fc273856504260c2449045658a021514273856510361b848468ce1185d159616e872908b311642b24bdb836a2b2c27384ef0d9611ac5358fa3207e084c7d686e110321f146708ee117b125f6598830912f92b2e0da8c2b1a7e139c5a28309132d1ca616e86ab0e5119a62778bfc836b080c3658cb7036a144c5688669207e1f82334c6910dce436467b860709ce43247fe8aca836b1b9c348820305ca3e2410f8ffd177a0be40da81b10422047c289834d069233dc15c824d065a139c3348bda996f42d417282f9023e30ae27384ef17c1301e16e8cb697071b9c10182e51f12087c7fe8bbd05f206c4289834d049a139c6158b3b131e301c5c18cce9ffb30240a0802305da42ba65bccb71fe534fe66d867f21c52b2e5658a8d125e13342548d3e8dc33fcc87546698cd22e3c30346698d9640fc7fe85450c1a43cc3708669103219043e287db085a43c2879c60d0a8a140445b8b310d4e1b7486188190f8a1f6c878cc9f0ba60d8c1dc84008bdb1abc26185eca1db08445de50eb96621a9436d860d167d432e03b83630772432a606c4ff0a023032874c4ef14d9439e2778a6aa1c7044c2688478a1c313fc280897c9eaf3d5c86fc5450ba932d62e6825692b71b2c65a90ae8517084c4ad828b21bb1c5c3e54fad89de3eb286dc4ef09ce2f5a86cc4ef09ce2aea865c42d080143261ba8946a18710e488450c18cce09341d850bf808204a2858cb2b21430c344bb4fa187723e8247cc69d11f141e617288da97b713bc5ed5035884a0f5a803c2270a3d400e20f83d68b5f0ee41b183fe843f0b945df83388407087c2d782029ff714047da4c4d86fe147a3d9c60b189916be37385af08d519a63f887ef0fb63cec36d86e10cd21eca553c4ef09e22a9a7f9c60d0d4e1b6a7e6cce70a3d3ede21283d48407080c10f846a9aaf152480b4d158a92147a5cac1e3171d2e4e2fd857088d741e42354823837606fc063809288d711ac27884e7172511ae5ca84eb17a90e161148570840718041018fb71045080e300846b070a080c411c5c510450e16300801b01160e145d34c518d7633bc68a4203832e153c2a682031aae31427dbc68b0a9e42ba235c37708d53eb62738bdc9ec70c2c4154f2d83c606ec604817a96c330240bf44df80b2015c0be446b8c02087c5298f2d08d613643598b6100ae17141d9446b8c023cb45d3846b14a6078c3598b6109be) (ReplayFast.packedGroup 6 0x264660481ba92c3167c2d18af4897f1b4c4b084be92fb265427589689243079429f44bf897e06c429d48638d021b0a388c5450ba51b7e22183ae897f11fc1fb853685df12fc17786df1dea13a438846df897e0bbc17286df09d2236c4c846df85ca236c66744bf836a112c0da86df05ca0bbc43184be8dbf1b7c22581b48dbf1b7c17784bf036a218e37681eb09d225f41858adb12422b7a25fcbed13d612fc5958a8b10c62cba25fc6a106162b1456485a3097e31424f5cabb17ba2f84431c2130b461a6c26e46df836a07ac5c781b50d961bb461981eb05de181c36f886309d229ec4908a7e90c71b7c0da86ed03d6218c274897d96822d14490c5a31eb6175c196907c90c71b7c27486a111b6218c2d186bb09ba32dc2eb88050c1a29c2431c8db1a7d1b7e46d892110c61b7c59585a3165e1a6c67784bf8bae12fc26e46df91b606d437681eb0d4225f44018f3b0dbd218e5ee8bb316411b7e4f58c0111620d2419688630dbd27ae2d18c7a92fb1a8435d830d12f91f7627484f516251ca625e83b28e233f8c56c46ab897a0eb2337ce9f1779175e3068c9d19dd12fe13f85d685df06d4177844b83d62e3a177c4bf089619e40da86cb05de171e3038f4e85df06d43ee82ee88e712f466142ef85ca0b6c0da85c705de2e6c5a58ae509d229f4607821308e50bbe1728bd117f6300c5ef82ef0a0a1ca22e3c6ed03d62b1c57d8acf1532151422d86ab0cde1c44221818b1f7624ec27d8f72889706d4340844a897f171c4f584bf070527ae2e381b50fbb110c37681eb13d512fe25f81b48b8f1f741c181b50d963fc430385c70e551f760da87dd03d62b7422485fd1ece1464056842507fe100c0da84490dda17f40f58f670a7e021c1cf8e4a95bb2b745fd8b9b89d230da56ecb4b15ba0bbc5cd84e917a12e6e2828b9b09d21ca6352854517fe2b1c30686db10361ca45964b9b8a0a236c2748bff12f22cb4306813316a12b765ef8a7d181e30ec352860d17362b74109847305ba2d0a5dbc06d09aa0eda5cdcbdf181e116c0da86ed11b626545a1813316a213ec7a84b518d4a098436d4b4b980613a461f428da1ba0a32572c6a50d4e2cd23eec7dd03692b5674a863e94e31f6c60247a79a321e9a2dcc6ad0b71258628c843b0a7d218e27d82031f7516e637284d30b7215d23eec1eb0dca134c661445d81561462225c6e5198d0e0e1c184e917350e0e5ef84f51755062e221818a85df117422f8bd08407112c21d80ae836b0e0c10182ef036a311443187dc8fc70c3c4cc47dd84060e0c0da82ef188a1f743f148cd86162b82431c2e50fc73cf457047dd87060bbc10181b5188a236c5a38459861a2662177c2ef05ca11641c1820321522b52177c3830406139c59d84590706080c177830b15a90bbe17783830406436a3b6c76d21562a423b6c30b2121122e18489a888b3080c1c181b521790e0e0da845905ca122c1c18f3515c90e0e245845905da0bac16d868d0eda0e0c24f847908ee03dc08e83630fba302c43188cc8fbb1db422c868d0706127c23c811d08ee122c17282eb06da3aba1c1c7dd07061db4245908904260c2c5a887130d36429426e85a316991f761c1876d091611641728b4b15d50e0e0da848b08b20b94574868d0eda2d3c46f82ed05d62edc1c1802906e211f408987dc8edb1db424587e3091611641728bda8917258453890b3091529c64b0845905ca423a4b0c48b14e225845ec8bb89817084c8168c9e97b30c2c3e38bac97732ee44b0c45905ca122c53889611f0a139c743496192c211625ead03520d52e7e375904096630c2c187894294e3122c5cf8bd51662139c5388a7f094e334a598c4e71ed60c2c65f84a716612f565cf8bb997aa122a5cfc45905ca122c0da84e715a23a9c56f8a8d1ebe2f624b0c2e521b124be04981bc891706d422c82e50eda1a347d582ed05d6139c5db88d316860e0c014837108fa044c60544598916116449781b51e6924be4978b9f1f0a258422c88cb09152e7e4b08459125e122c844821306162e7c2d18b4d214a1c4a5cfcb9f09ba232c24f81131e5925862458459036a24bc5a78bb706122582565c6b10d1e26762a98d8880cf17f41ba806692c343244d0492f8eda122c22c87e3a09a13a4841451d8aaa08f42ca448b88b2147424582ef15c9122e28e869512c2122c22c8acb036a1b2c4ce887315a630d424f8bb908c231e423b811d06c624bc57187c70fc60efc5564bb997720dd46434c358a3a11644ce848b12c22d2e5a58f8519e52d2e5698acd0a0a3d7c57390a5190d2676177851d8916116428e8ae511b62d2c186899c8a3b116428e8bdba0f62af228ec48b12c2116456586cb17b6236c6398bbd042230d465c87c31e761bcc28e8d8b096213a44c64c3598e6127c34b859f1b1612c46b58c351335362e34b88a917ca30d661a8e9e98e7087c5e484ab12dd2f6e24589610d36116446d8bbd05f208445df84dd0362168c5c78b4d061a267a5d9c5a30d4231ea4b6c37108f92586245845915d6236c4d1830d16a1122e22c81b512c22ba2130c26109152586177876c88b3139c22c492f8d62362a490c91d061a291a3a3c6c70e8d229e186893888b311644538bdb1f0a1184490849f096611dc1ba8960924324bc5ed88a71f0a11645d9892f114e2f6c7c2845912da1a6c65f8a49061a)) (q (ReplayFast.packedGroup 6 0x1a6402d8edb00b23a4418288688d3300bc1c6886f11021404056851710e6129c02d805900ae1a647718ddd1ce223640aa882891b3133c277886c8d331a6402c886904c2116c243886d1d2e15fe267857e906f16047914261906e3e3c182826091af0c0c76848a9915223f2439c02f10e6235c27788b291af0e3446ac5ab119300bc46a850109fe22da45cc8430a0220ca454c42f114521ce1c6802f10e616ac445c4e711a521ce63f885192021404462483780b6016425dc303060239c21c6c02f0d5e0e3425d887f112a0c244208f85213d12ee1c684bb005e0c2c187882b1f0a13cc42344bb815a161c25d85151941161e434857f861a20a21c6c6af005e016402b801d002e0e342bf887f10da12b42c38829025230122c3c05900ae007400b85868aff0e3441b885100b2015c2bf817f1ec515fe02c8057003a005c2bf8f6290a30c3c41bc38d0d5e22543ce84df17391e7602c8057003a005c09581290ca7078c0bf438d8d5e0e3443f889506121314420438d871a21a418684c510510e36185830f098a20aa017cd3f11be00bc1c6458782fe15fe3ce817c805f34fc46f802f11720164445830d106e161c2bf868d1f1515fe69f88df11160c342bf88368b0f34fc46f888b061a20dc340857f9142236c46442ff896e34e20ccc05b00ae0b542e5825a805f222c2bf887300b6015c01782ff04b2089c46b825b0572066446c85930c1234fc46f869f060a0b5446e85a31f8a3b743f984851de10bfe45481998b0e222c17f805b00ae066412c458785fe34fc46f805b00ae167c46b857f10e6089c12c457f911634fc18588de85ff222c17f802f026620dc69f88df061621cc57288e105f90bfe2cd8199842200bc69f88df0d3e0c141858873044e235c2a185630f861be4378880b0b0e121467a402f9a7e237c0178837061a222a017cd3f11be0e340cc8653005e21440ba888b06020bfc64082fd05f2235c10886810d16351c2cd857f115316ec46c457f8ca600bc69f88df0d3e15fc54387c3099e189c22d88a89a8f34fc46f805b00b2015c12d8595067a23642cf8e8890a3016402b88508333194c69f88df00b2015c445830b10e60664428cd4702f106660548059003a005c0ba81e31c76320c17e885103320884727808f0352386a6a3c11111c30464464c85109ee22a2329c4811a7e237c05680590ca620dc25588e10a2e232474b465380b2015c0bf817d0ca622a46a3811109ee21426a3c01d002e1e760f1812a8ca7016402b817d1a7e237c08c838d9e8221ca017c481015a016c02c8e6b005e39bc24185171ce100be02d8059005e38dc6a381471cd6015c6d284cf02ea22a472a80b921261c2c36386530b7617141d2839f11b2235c7368e69071a0d943a4465380b2015c02d8da50172424c38586c71cd639cc12d86531cda103427a84308ca7016402b805b1b4a424c3808fcf1cd634fc46f80ad073239a41a88c611cea194c46e8cb10b460f746a4402f80b601646a381471cd6015c6d28d3f11be02b407b802f02fa133c03288a90e021c0c7e786851a9a39cc12d8d73073239a41a88c611cea194c46e8cb10b461e726b9c05b00b2015c6d2802f1cd639b420684f50eb535366a3805900ae03dc0be84cf1152016c6d2802f1cd616ec2e283a5073e236446b8e6d1cd20e341b2875a9a8f016402d8d3f11be120441b84ab1cde136441b805900ae016c6d28d3f11be02a40ae8161061e38dc72a8d4710e534fe2d584fb1a7e22e447088c98a0a232269fc4c3194134f62ff86eb059e197a692c3df0e21341e15c8346963317e458c4cff890235bc45984a111bd165e2cb833a91f71a8c47d4c9b8556326a0c3c305030d30b62e58c2c99a71bb47dd49ff99fe27fa62ec60118b9333e0288fea90cb1bb44324cc780a23532404c3011b191d762c0875d1a211cd60a78d071ed21cd400880031011330e26283b49983326465fc69f09561aea65ec0d7069932de2b6909d19cd32ae17482f8993b132c23c4815902a33ba647c67f0d0203d2062c0c50125321e2a683730ad931ee2608d3c98f316343474c7383d60702628c1c1037a03946474c25809204a257ad0b915ea3092622c029032e34925cdc46706c108ae1158b9a850f098c1434c358d623dfa615c5fb206101fe03f8272981f303c7758e2905063b0a607cc0f04fe0a147114c0f9c3e0a0475f4c059ae605740a68db0980703ac09f4bfb837a413c0e04bed86ae00a25f0c05901de3fbc0a24bdf8d1a0be25eecd3b19412f663458d3d11b60be4084813e979b12246554b9b9e922d2c5cd4b8398562e0a5dcc0ef0d1d2ece552826315f52e6e08482f896fb32f42b74b69821200a25a5c2e705d200a25a2c69b19de0cb45be4af58a02303a46ac8e111aa13f44634ae582220bf24c6c49b0d7525fe870898d0a0a25fa4cbc99709fa262a56ec0551bc1039e07380e90d1d2b3e34d8ae494ff03b424c433183f60cc2534ccc11779247e00b802100ae0e241d948ef836a0bbc24f86ed11dd0fee1fd84a30962261232bc4ab12ed12fe25f84a30962247a25fca69095624721fdcbcd095625d2177c6cb036a0bbc34a86ed0dae0fec30384c7036a1bb40f586cb0a7e195c1a643fb836a131c36581b50d2a1bb436b81eb0a7e0fdc1fd8477037a118425f4a7b827e1262538c5cb075927ae34d86a116d1) (q (ReplayFast.packedGroup 6 0x3d2c50e88190c0617d411486010ad61f6c510862913e602541f28cea90db05d44e4886f0da60d1c0ba8b0d139105d61088227143a21b4512817519b6288a0bacce105aa2e3c2f985c919be166434082f902ea3db40f9863101aa1982436c227143a08440178789143e21b451182d5171e16dc45786610c4602bc0f68b9c915f110406a80ae90db08441138a1d0f12287c36986330b462b94436832d0b760d1c15c824d048222bc2c94ae58d36089c50e821b044a08440178cef09ba201451087c50bee159c4f9836306ca280479b847d141b276408c830d121921b61138a1d0b46086c1128211005e127c43688190f8a159c65c8363144217dc4f9836515ca2802436c5bb093e1a6c01786dd10ae182451089d90aa20c346a3890d1d3e01b480b83b3141a0db42518a008f131b4c2cf8a870f863cec3108a2310a233d432fc32d1a0d188636982d50be6408c51042bb8c422c2c4e4865f1a4a0aec51186eb204d0aee1088227143a32d41138a1d042234944368a250b461a6c32f8221137a08940178d33057616ec69f8d490d1615442a982f914423a7c08284dd0f1224340ab8ea09a9316ec2bb802f1a8e3a7c1a789d9061a243403690171e4a163c6f98a0d0d02424c450870114023f3c25183910832361a6a3c2e905f204145ce4d3f8b7608843068a2113b215442c8830d121a3e447a38f83140213a45074d33844e28741088d2510da28942d1865f1a6616ec7864d338422089c50e8d2510da289432f860d1442154440985910b7618345108227143a168c10d8225044200bc4ec830d121a3e447a38f83190628040828e9f17da35e4781836513e5349632f8227143a084415c824f05aa09045118cdb144a33d42c98a1e99eb183c7708ce31f89197e1138a1d04360894108865f0572093412782d5144622bc5128cdb99c232d650f89d9191323ec1808850915f288c3048fc50b461fcc6cf831b06c633bc24f83b28cbf197c4368a250c121a5c31985a3115e32d4644806b0c5e1b242a885bb04b616344ec830d121a07b41a2832d06763e94172849f0d1e2f840bf48af99b60cb445789e9065e276266dca250b461a6c30488510dba287c40c86250f8a32e45104cb5805e02ba5cec90d061a276232fca230b960b54375802f0cce197c5b1c4231f192c2e43785cd16152c361278b0b93b20c24585890c95cb3cdc23b462193b21884512830d061624344e482fd023227fa46ec8dd13b105ce51289d9061a0c2c48689c9177a0bf419c82e7047e0cec1a2817315ab16ec12e48dd861a01b448648b986760d1a437c86f144922de2dd825890df0c2c4ec46a386162722310c6a3143a170c3108cde8d471a8c4378a228d47338450f85430d46167430788b7057218fc3f987ef0e4a3cec2c28f4b0602276245bcce1143e1b9c45a881d203a3d2a45ac60f0b3a150c35187050b0a08bc65a486f8dce0b542e4886f0ccd16fe37582d50b7e197a457cc831c7e21ce072819a90e327cc27a8a0090df16641d3825c90db00bc67086e7143e0d1c1a6832d10a2288c2e4866720ae197a428cf4b20523b8241bc60d0d360d241968857103a1bf456a47fd8dd60d2a025c04b17d90fce1f988ae8f470a9c713479d81aa2c3a135c0c304d51e6e027908686d30f7c1b44787860a05aa396c4190f7d1c9e24287be8d33034402b90088ccb104c1aa838e8ca7074c3cd45f18bca18b22d5c5f50b8a2c32264c5f50a961714264457f867a05e2254c375075d121e277802e88bf1e1c2d64261816626ca0c7c63d1a4a33c2070c05b1df1037607080dd005e063c277886d0afe21a20c7c02f0616237c27784cf1109038607088d51189038607080dd031e00bc2d5850109de133445a418f90fe05f6184889481c3037401780e102fa16ac27784cf116505f607080dd005e135c42840e188be00ba06ec0ad0a2e0134017805900ae03840be80dd031e098422fc841117216aa130c4a91809063e3fe88c481bb016402b817d01ba20cc2598c0481bb016402b817d00b6129c6028843117234cc78f8ee31d2e390441b80dc81c31e7407088c7009a00bc0c784a70952240466d8842831f0384056851700b601644648ee31d2e0c1444b40e1803a005c07081290256016402b865281c323242d580e110de231445b830f1066044c276884c81c323242d580ad0a2e00bc4458d330d4a00bc02d8059003a005c2538f1f1dc63a5c41b848704c203840d181230336051c75485f10e5a3ef43d18237013200143c040e18d4a00bc253805b1dc6016474b8f1f090e098441b845f1a66007400b801f0d32048c0cd81471d52072c07085f10e4e1cb47e88fbd031e19941898efb030e09cc1638f068d33044c01784e7061e20d222fc6a50b5600bc02d887f10e2129c22f8ee304c221a21c6c41b03ee1d72026c04d0d32237c439404d973a0e3446e8699005e21cc0268ae4846313bc442404d828e02b428b867f0152016c02c8057009a008400e8017099e08247718e971bde3c7c5b183d30122066c7938e311d5201d41aa8413005a02cc0e590670e023f3c7f2871d072208c42f84b9d805e21cc1c684a709ce22da572c6b509de3bba424c4f309e22122425c4ef09e6212a470c4e709e6213a46fc30b061e20aa46ec38d11912366449842f1105220610882b904a91a66017838d10de02b428b88810a02) (ReplayFast.packedGroup 6 0x103430b85cf0fea0e4480787a9086e146c6bd41ed83da04fa3fac34f1ec91d8600682ab0c72030c20680552176439436384f1086d186e64d8579055618e4061840d0eca1d843b5900f0e361b1c63083950fea186c1358437069e0d5428085cf07ba38247db8e0e8f27380415586390186353470887931ab31e5c384911518c1353615580c311ba37f431c82451bf600c4664d09500c531f612582511bfa0e346fd470d8e1a1272042c085038131de63b8c7d02aa332263bc16102a231da6a4c4b109662f8a697cd2f1b8a055472e4d2f82ce34ba6a3c0b9207934fe6ba825c9a6733e44a94d2d84820d12692c16102aa395a691c40d1b2d10ce1ef843299a30ef46638011071d12ee25d8cd099fb398467e8eb09a431a2c2f18d8082b734840ad8d229a130ddc5fa491b86ee246a0c9c4c70325341e1bd852099eb131c642429181860a42675c24307653396340868b0b1d336e375878c9987180c7df4cb58d16147a652c6811d69157e6fd855f1c09309e39d8d59195930860a88dc097eb18042b64bf18ee233c2505d0471415279e27984ef140527964f384ed09d227924f3c9e709ee2dba4f4c9e916f213cc4f349e989da139c4f44a1b943613cc6134a21a03228842768c20973b1b44260853e96fb14940e481e096f70f2c1e14b5186162d4a598cf451dc12bbe2778930935b167c4d64aed81fe2cc24b0c96115da1684577453b83d614ea55fc30b157d05ce0b98a26961b2dec03243f987f23582585c1ef171d2b966b788c494cf2f94259897294cb12b4258899a81fb282c07e89ce94c712b4258899e94c304fc4d1c023047d19de5f8859f17e919c6338867700b212624cbc1e303012606258898092ff25fc4cb89a2863b0b7c131831c94bf215c8148cb886bb0d741ed4a5d81ce00a252dc32d062d295e2dd901694ab088c301856e948b03340f94a3d870211da514c42921dd2896214842510251fce05d863b0fe50af615e906e818b168c514403d807a03123bfc0430efd283619782e1062d280630685d4939310a431649bd8c9e38d248dc6010ae1243622483fe920717d481948dd88363b32059c0b300c51eae31687ab0c5d235e7028dfd1c0e1d7620d81f706a21d720d6c1ad03523a8a468c15102c205946d848b58bea3d3a457c0e7024521c62128d08857b41cc15e486f883e2342436c30b1271056e0ad81d71a4234b2430cd2b10490a460fc827f052120f618589028fe70a9416147898602398a390c30511ad1ab6498892d0a0224f2351c0eb0281188601f81288c3b15ec68987550dde169210bc57d042e0e422dfca770722135e00680130ea513462fd85be88b7107430e43c181c605020c7c3c114ca063c81b8a3c8867102c21943c1831e28f42cd86e71eaa29141e08a5509a20c2448d43c18b361b9c7aa84ef09a6296a0c7c18f14ca1b9c2cd818f14ca0f8452e8a67148a0f047aa86ad0d5e127c52f8a570b3a298c39584d7099a296c48d8a550a0204cc22d8b510c12184c53085f310f10f861138bbd0d021a2c1e086d30add063e2cd818f14be167c2d08a5d14c6089c2fd8b7c831f166c0c78a5d0b460f8453145c9969600a408282f887c3291443082d5171e0f8431180af03da0c3448d43e18e42198422080ae877f1ba45aa431b80da330a0c7c59b10c2063a15dc119099e11ea0c7c5491f3e089c17482e71f9905de36485f711c905d63078a8710a21f1419687f119c905ce15d817502e605dc512831b031e288a18dc2d50b922e3c2cc825d019a3eca0c7ca1f0da6183c18d82b9058e26f41df89f30c0217dc50e8a210b3a063c72d43bf8da6287c18d82b90c1e0efc51085f5143a150c2ce863f0fe21f142b0836306ca2804266883c877f0f743698a1f06360b1c15c860f0c66173c30385c319be16644ec86810cfa147c1df8ca5065a0cbc4f483a1064a0cdc12c43bf903220743ed86fd19d60f84320431b868e0cb47a5881d116a28742e18cdf0b32097433e83a10a3d05de0b98a1f057605d4369831b144605dc2fa8601144227cc1df82b9068e0cb47a58faf103a1bf41f08f60877f1684307863f0fe21f6c67583bf141d05de0b98a1f057605d450e85430636288c2d0860f0d6a1b4c3c4817710da17e42fb87c5137a27cc2b0821306ca27245008a0d05f90c6e2ff85fb0be626f450e8a210b3e184c0c788190c4105ce15d817519c228940b9904b0676276419c86a282e7338451282bb02ea05cc30089d9061a0c2c48689c905fa04644384173857605d46708a2502ee15440b986090b76276418589c9177a1a042c74173857605d467081770bee28945118a1d0b461a6c36981730fe61fbc18d8f3b0d761b7424f832d068e338451285bb115e21bc4ec8cb1061634344e48681177922be46e825890df16ec12383b482e70aec0ba8ce1144a288c50e8fc5057216ec0b9825690db1a6c3f888191f8a197c36e4177944a288c50e85a30d361b4c510860d02ee18144de818f0fe220647e283e58cbe215a0c7c7c50fb632e486f821304c6272419c89e882ef288c510860d144a28742d1869b0da627cc30382c7068e0cb442b8819103a1f143ed86fd031d05d60ba89c902ee3384437417782ea27241088a1f07ca288c16a85fb171e28743c48a250b9216644ec8309121a05dc2b5cd7504b50f9650f82110c66183c436832d10a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81419b858d0b1605546fa833b17c24042219c09901ae43fc211841f1c0e384c7048579048e363c20ec2411b1a37ea1eac0d303b90f1620680311ac21c2c36380bd078a384c31a8806878b00c46b087011f9e109c2148e091c1e40043328483091238346fa85770062358438386bf14c205bc1b48df88777064427c83c486d302f41b4426b885a092c12482450b12363c51d8dfb0062381c6b087070d7e18bc13584291bf2383c1b4c16116f90a4e1248e00846f38141a885a4842f091c1258e010c3638420face0901870d541c84015860637d2007c3d5001e381c00a8e11048637ec1b48e0b048e380402b8e0506a20a4a007ce07077638343518e0f074238140fa8dfd002a384406680570afa0d4420c8391201e1ea40078df503ba415c2138e0b1c12085c70080c30c7610ca007cdfd002a38442be83bb1c1a0e8470283510d46383c20c83910f2e3ef43ca8f69060a08dc007865287df415470543bb83ea0eec705805720ad0eee00a83bb1c2107d60fa83d58742383400a8e11073a382c1ddc3bb1c0d07d600a8e111bfa384c2bd82b5083a10dc70683ef049a380435c85a90fa63f4c38d823507aa07d42e787ae886f005470883a71c16148c703441d9c0a00547088dfd0af618dc700824d1bf6157c689875516ce1bbc21b8e0d0d46383c20e8e0706a21e9221bc6b90b4d0fbe6fd855f0c39005670383ef04a609446fe8dfb03ee005470082a71ab61d545b38c7d1c261a646b787bf074638121f7c0cd00ae090c123824b1bf6380470880af1c0e0fbc2118e0b06d30da41dd850287df015c70985230af218dc7058899074e107c7078e0d1c121ae4241866520da16a2149d0571c2618dc2d2416d8afa381a00acdfb1bfa014c1828df50ffe0a4c0b682571bee036c0a183a3075201c42408e051c0e382c01d840d06a21f5c00a43d58186382c04c80b104720c146fa87b71c26326c70342158a32383a005c009001634720fcc0731c0e01542c48e11016202ac0fc8d8f01a203340d58e0b1bf23804206863b054a09fc16082bf03921dac70786c702e2348c70641f983f2084470385891c2215dc05880ab0062018c4d987010e061c247048757086e19cc3b48e01054a09fc1348215057e173c2af863b06ae382c1f783d4886f035c70587e501a637e406b8e0b016202ac018857700e632546498e0712b2358424087070d7e10dc05082b11c26162c2c68bb91bea053c2448e0f1aa2145a5dcc14501da2ee221bc04f0e9610dc38e40cf81ae382c3f28e0701a637e40678d8f029e0714039804f01ae382c05880ab0e6a122483784811c1e1c04385871d0d8e0ac470987b10c66343c28b4e1f828e053c70dc13f1be937ce152827f0579378624084891b1537760e981cf039237d46fb8df90ffe09ac6c747e780d602c43f34dc59f9e0cdc7038dc18aee0e526d8c1591bf9367e2e7827a8023004400981371f9208d26cbc7950f2e3da47de8137001e08d20d5c05703551f962068e0684cf0a9c1338e008f83108c6b447a5872215f43f246a380ae03341d38e071c160eac7088e490a4505c60e281c31bea37dc0b8848f0d450f8e06081d700aa102c03a82531c0236241f19015038a070c30b8df487c7403c332848107c6071421bc1c3086d0f8e6c4805500ea102c060871d0f4a0eac060840b1c1a0f8c3e04d89854e36221f1c3a307c510561c8857d1c2109ae02a8e01018600c403187011f9e09ac6fe82a710de384c21484271c1e382420a866503a6073c24084379bea30246fb426b9c02030c01880630e161b1c3808fcf04d615dc3c98e130852109c7078e090cca12242418df51c1a05bc530426b8812030c8008e09084e384c31c826b086d363601889b29b1705146fa469988321a647074d89849637f263ecc7d07460d447024d7384a638026b7cd6f1b1235cc6fa4d89890a2e2a6b9c0cd03b935be2148e0f09062e2e1d58e0c86d30d4429182171c02030c31d8d6f084e38242198b8b06d135be0668057015d358605e8062842f0eec70683a11c0a0d44206824d1bf6157c01d82170fcb091c6fe4523877638341d08e0506a2384c30d86351c0209342d243bb819a015c29183551c120eec21380ae8d8b07746fa43bb881a384c2bc86c5072a120424283bb1be91b1631a85790d89148e2918e130af2318431a86c58f2e1b143f24523819a1034291838f090a120c6fa8e0f08520772291c0cd00ae02bc80787a90f2e3ef420684291c1e148c3b08e01049a37ec1238dfd1012355619e8e028ec3030c31d84368a0738341d08e0484d7106c3989001072a1d84704850304d6383a2d2c5790abe318483685a48f3f0d540c2879f201e31821aec42506b91d4e02990bb0ea6020c00983c6999301cc6aa4c9b8752384431b858108360e9c70686b90b521f4c7e78fd319911d966a68765193535362c0841b201e4124664c39110e3004c688486f81860ad446e47f59c0a0fbc4374699881a1a6470541f58c6e0a9c0fa801303f637fc13a827d057e1d948078c611c0d1ebe31b82a70f5e104420e8e0b1c1e1fd400286991992363a3fac6370af60a9c7b78234830f061c6fa47e7a126363a30bcdf703823f1a0f4c6171c0607340e88df71bea3f1c0f48d7a8c2f3254649834084d7103430b87e70e36403c3d2839104d60d441ee88711c09185e15586390186) (ReplayFast.packedGroup 6 0xf6c198c0530b9e179416bc3311bfd075616b81d51c1d0b5e64a8c931c0e103470582d70826382216bc62f089a11542f0868f0926145a164c185032203ac6fb81cd013e37f40298071013a029c3f280ed030a03ac6fb81cd00e2027404f8dfd00a60644053801d0812075470787670ea20cb40118e0b0296380416186331c0e104c704862f0aee354c6ff85e5055d075620c8e068323007405880bd07dd06160758df7039a0cb404f8dfd01da027406d801d0046384c16480b1017a02bc7058421083e381c7078e090b021b6427181d5090638340c887e90f42116c0c282d18b9e0abc6ff4191817a382c2108e0f083e3824271809b0e721b040c885090346146c0ed8ed51bf1075665785a903a90b261648e12859b160470342c9813e37f402980eb1bee01c404e81cd0ed6405480783191f7a381c2c0830104771ed411d42af864e09ea0c4c31903121852147c41b042e363c3c982490dea15e4708409f9c0e324c64a80ef01da008c11f82151c2615dc0758df7013a027c05f8d8f05920a3c0e78e0f084a10847048e0b055e1e4a164c41b01b6008c05e80bb1c16380420f8421049238247078e1106aa138c1c8879f0f2237fc7e88d19195a0ade1e383131b3d0a3e6498c95042a02fc6c78e13083615dc03886f4817f384c20d805500e2003c3db824b1bf2380470881c3017e0c6409dc7690a45027e6498c9501de03b4011823f042a384c00e80af013e363c10b80d11c15027e00e80af0162324c64a80ef01da008c11f82151c26106c2bb80eb1bee01c404e86f5003a02bc0e18df9192243bc3c9409d80463254649809d051e384c11f809f1bea03b40778214813f007404f828f1c26008c04e823f0c4a02bc70380a101b60adc0358d8f02aa04de6b381371c1e120424285171c1a14c429682d301b104d632981350276383c24084850a2e3834298861c856f027c1478e130046027411f86250aee381c052872f16ce16941ca8e0f09021462158ce0b192203446fc8d8f029e424a147c09d0132008c30482ab1c020a3c70482af9c0e08fc12085770f6e37ec6c68d8e851f0aac70082b11bfe0adc70186091c0e027c04e8023047e09043db82491bf6363c708833508662a0c6478e0b05a60f140ee41f980620d6c09a409f813a007404f8e1305620aac6ff8e011afe0a3c6fd82490592091c70880af1b1e10cc31a8e0a813f0274011823f013e381c2138e0906aa10a4707809d014a036c0128019003a3254649857707221e447e881f906262f14656821501e637da0fcc02304f637fc157833b1c05027e04e801d004602bc04f827b1bfe0a9470082cd03f2142a166c2d70c55027e00e809d004a006464a8c93178a027c31882158b1631e204fc0250626036c07780f308d237d41ed8df71c1218c42bb8e07184e085204ec01d004637f415a82a7055a384c7008dff013a027c13a82d10c59027e6fe82ad1bfe0acc701809f0646009400e8019178a027415a8e130046325464985e3059a383c28c84691f2e124c07a42cd9bfa0ab46ff82b51c26179470485cf0566380c04f83231bee0c4c05280db09c632b439e808303ef0f1c1aa8e06813f37f41538e01013a007405782ad1bfe008c1668272813b37f41598e0306760ad470984271c12381c1aa84291c1e00741338e0b055a37fc1538e010566380c052809f013a036c012801906262f141918df709c632b439b873d201e020c1e383530b9e38146e18dfb03ee18640188d8f07461052133c2b51c26108c13347a59c6a37fa3b5c41b1c0d1bee1248e110c6a0b4c87f405f83a2014405e87010012000c38e82b3055237f470082471b1e09041248dfb1c2218d487f805f01a637e231ac3c51c0d017e38386bf03a2053c02f861189e6078229cc0310a1709046fd440f9c0e103c2bc82531c21103e29281c903ae13ec7038351081a02f42168391201e1ea420786351c220eac70685390906142c30886d90f4a1bec7018073117637dc6ff849706463ec21eac425035610941ea8e130ffe37e47038e05085a363c1d888070b021daa403c40d017a058440747ff9c0e103405e800f01a6363c87f8dfd0b020ad437b43d5884a381c702842d0356363c1d883af0c9e1ffc6fc80d307aa43fc3968df50f0637f23ffc64f084a06ac6c7840d017a1ec42bb880f028e053c6fa848f891e050a3ebc0bd1bfa381c0fb8d110eaa1b1c0078df911ae348c31a83a31c211f4e3aa8fd316ce1c041c8800700c91ede12982470b251ebe70883c51bf51e9605e8055001e0e8c6fc8e050392404a396c72d0ed709246fe472d8aee16043d88e128e3707440ac46a3998e0e3a060d0930e023f9432c40bd817a030435146ef83fe0a3c13a420b841609ea35cc0bf01761a8e6fc800f1b1d148e15585228ce709146fd461d82a237e2285c4830e5a142c2d4c6c10f29169e0aa8df48b4b12241ca455f8e023f943c745038606380a15ecd8f1c060aa405c85031bf600c415e827d04fe37fc102833704ea381c2bb85e513663822291c6370585140e0eb8d2c886f15e45868394819f0ac470982a51c0207e4067441d814a026402d8355083a15dc19b823f1aea37fc0118dfb054a00c470080630e023f3c1c78481028a37d424480cf1c92383a20ec099086e1074700443786aa02941c88b670e16026464a8c93054a26cc8498dff0056)) (q (ReplayFast.packedGroup 6 0x384c07a8579026f092470840bb9c06381c06d80831bea0054329872f16ce002c6fe81d309120274011903b001a0e5c2bb823e801702ec70381371c2616040418df503a6122404e80db01ea002c81d4137826e38040418df503a6381c244809d01b606440ac903b02b60c1c0c4cd551bf10566012807300ea37fc0ac8e0882b706440418df503a6381c244809d01b6063209bc0831bea074c7038489013a036c35c81371b1e003c6fc81891c26056c0c6c1510779056e011807300ea37fc704815b0bca09ea0c4c6b9010637d40e98e07091202740c1c58101d5056e05f8df71c0e020c6fa80db06260c8c70183070ca606340e341378d7204da0acc4270bca0f6a09bc0831bea02740e9815881d729dc26b8396817f381c0418df500a2027403881cb026e38040c486b90aee02fc84d8e0e817f02fc70181371c02007435c8195015e020c0c1802500320cec5e280ea817f04dc70080bf1bfa020c6fa830702b504de09b8e13017e37f40418df5039602740c88195035605646c74195826e384c0418df5039601c47038051013a10242138429217638247078b6706aa12241c74189810637d405f8dfd060a380405f8dfd1c0e020c6fa801d031210242068699015e32446c787331bf1062670086b9026e384c0418df5039601c4703809d01b6007481d8481091212147078e0d085239243d88d0b0f8217cc28b8cb301b214bc1d5866682b71ae409b8e13017e37f40418df5039601c47038051013a00740ad8b650e8606247e88d19090212246ff8e0f032a061622e80ae82b7381c0418df5003a102420680af1c1603446488d8f1abe37e209bce07017e37f42c080831bea04dc18280f4826f020c6fa80bf1bfa0c14703841b010637d40e5809d00e2014485d8b6706323ef405f8dfd0b0208ea07ace07010637d406d801d016202f40578e0b0842107c70788211c1102fe05f89a281d703d4234845c817f060c0dc80831bea072c0388e0700a2027409b8e1301d602fc20d82451b1e1c746fd870102aa41ba09bc15b1c16060c0dc80831bea072c70380db003a108c82b80af1bf20ac406887011b1e3f940a7813682b7056c70081830372020c6fa81cb00e2381c028809d081a0a3c18c8e130ed21624708863b0585056e0ad8e0b0482091c6fd86fb1b1d056e0c18185037201c470380831bea027400e80d7029641540578e0f01d610245e683a9067a056a0dcc0830d720644700824901d506160c28e1103721ae414941b9830a384414980831bea380c0c28e110b12384c00a8e070836072c04e807101b640ec24084851c1a12247078023031237fc0dc831304e63f6c13e85f9144a381c20d80831bea072c0388051013a0b0431c85170a5a382a0dcc0831bea01c40e5809d00a220420c4c0831bea01c40e5809d00a206220c2ce030306381c0418df5003a166c0758185081210340578e0b1922035c0688df91c02363c0a782bc830b020c0c1859b01d606446fa81cb00e2381c028809d01b6029c7b480150ca6383c214813481d7323c672858f0d1203d205dc083060a37d204fc817000a08ca00ac0150107381c05d8e13003a020c05780b1013e37f40758df7013a160420d81851bf2070c2df4185816203be00788dd1b1d02ee0c28e0301d603bc0768c95192606e405d8d210d1d02ee04180bb0c5e18cc07580ed030a380c0dc81cd1c12007405780b11bee027406d833b06260b6470082c30ec63f44656835b1c1d02ee07580ed030a380c0dc81cd1c1215dc05d8e06839b17946c041b9810606147018025192618c431685771c0e02ec70487f70b2d02ee00e8083015e02c404f8dfd01d637dc04e84130b7e070c6fc800f0dee363a041ce07013e37f405d81d51bfe102402980eb1bee01c404e80db0372384c21484271c1e38240e784e306aa029c85d873901060eea0dcc1fb081203ac6fb809d1a2216043aa8cc916ce073c0e68e0f06aa109470440bb830a380c04f80eb032206e46c780bb017238040edc33d1bf106e66fb80bd1c16107c70484211c1e138c709800f0372076c1d4859283b7003c6fc8dfd017a382c70385811426076c21f8c1e83ab102404f8dfd01d637dc04e81d5039e070c7078df90852003c7098e071d9a363a0eac409013e37f402980eb1bee01c404e80a70632405485d87391f7a403c04181951c26381c2c08871039b10241c841958812036c0118429084e381c7078e0909c632b41aa82b6830b027c6fe805301d637dc03880ed013a036c011832d039a06140c882c90e7206542048429084e42ec7038e0f1c12020c2718cad06aa0c5416883c6832b06140c880eb1bee0734196809f1bfa01c407780ed013a008c64a8c93032a15dc70381f71bfe0abc0ea85cf0bca383c704841909c61d4a0fbc1cd013a00940fd83151992354c209874d1c1240841ed85cf04d9075615785e306b61a3a0cac01d015e06140c880eb1bee027c6fe80ef01da00940ea81f7032a38241988f64832b06140fb819101d637dc0e6809f1bfa03b4077801d015e07541648739065a036c01182d7055e37fc18a84e103290b5e0298c951926173c1ad868f0bc60b5a1adc4930a3107de0c2819101d637dc038809d039a027c6fe8053004a03b4077801d015e075485d808305921ce419680db0046383c1ad8e0909c632b418a8dff055e173c0fb435b9bee) (ReplayFast.packedGroup 6 0x40045b3870b201e01d42148e0f081202f40298dfd00c6003429c8d8e80a700346c780071952424c7018e1f03b5003e13f82be801b015470081ab1c0e0154700824d1bf6091c6fe800d1c22015c00780bd1c160054709857b1a261d545b3809b083e07d2007c0551c02091c6fe800d1c22003c6fc8057000e06ac20480530142099c15a82b3055a382c7098e031bfe04bc214816d1c0e382470783550a4a0e443ca86c11bc2141c2718a831bed014e0068e1100aa38040d58409048e37f40078df900a6384c2148e071c1e15f40e485be80a7003470880551c0206ac20482471bfa014c1268dfb001e37e42bd8d13209201bc80a81c91c1e10840b88e0b0fae3832037ce111bfa15ec304859300dd015602a8e0b01a2015c07a8e0700aa382c0068e110c6e04d41ce8236826b01547058243193637f207ad0551c250156703800f1bf201546fa8151038a1ae40068e1100ae186c70980f50a4a383c0358e4881eb10340f087470ec10156003806d027d003670381351c02362402a8df50752382c0078df9017a2e2c20681c502a6121407a800d19a103d60a980f4826b056409a8e1282b30ea4705800f1bf204bc70383e31c1104d61d18e050752382c0078df91c0e103c1f18e0f07aa3822097c4270355015600783a91c1604bc02a8d72825f37e40e1861680ab381c1d5800f1bf20f8c704840d00aa362405e8e0d0a52059412581e11bfa1d043a2873f1a9a1da438e85bf0586384c03985770c661e9207ac1c5090a1a8a06dce071bfa0a9c02a80bd0812001c3b28e13084e10a47048e0f00ea0d5406d80070392074c6fc8df5001e00446c7866516ce1c2c079d09301e3051c09f40ef8572384c2138e090852383c1aa807500aa02f4204800703fa08146fd8dff054a377406dd015201e37841c740c3817643fa05fc3ed1c1d02ee06b8e0b04821bec6fd40b99be637fa053c007090212146c5409d9bfe329c6fb4097812e380435c8e1108460ea41d2839b1b1e381c7068e0502ce424c3808fcf014e035487f8dfd20ae077404e8df501461c9a053ce110c9a108c05c80a71bf902e670883a5075206046fc80971c02363c0038e1b060a1cca053c5890c5d027602b80590133061c6c740979c22025c70385891bfa0ea46c78577073638143c18df500b2005204bc4231c221934317408380b202e46fc86b91c0202f4705809b013202c482a814b0106384c7038e0f0f2e15e47de8011086e001401882351bf609046fe4011800e1204241814102de3832001c6b91c0202f47058e07013602646fa85a700061224707814b00b637f42be83050fa608e2001c5a71bea1ae470080bd1c16381c04d80970132000c707814b00b637f42be80111b2e0e42001c5a71bea381c04d80030106169402d857d1bf9000e3ca8b671ed21c2c6b3800300c9020e05880bd1c16415470980af1c0e107c63083551c1101463ab808300a237fa041c417066e3f3c2bb80c31c0d01462e8829304d219ca00ac0d720a9002e6c7809b01460294005805b1b61002e79f9052800f0094703800708121064209840d1c1e382470583d3088635ea003c00b1c1e02ec7098159002a029c0418df5013a036c0038df9038a0632003c0bb1c2605640058e0f002a029c0038dfd1c0e020c6fa8051013a00740078a291b1e380438f80bf0f2e2d9c7de870b013e04bc84940bf9c0e001c6fe801d0176384c0058e0f145238040078d8f0f4615f47088577010637d404e8051014e00540ac871f0f62191421480af0cca07a470440bb8016383c70380071bfa160400a80a7010637d404e80eb038a03bc6fc40a78016383c00a8e07010637d42428e0d0902001c6fe800b1c1e027405381c51bf2003c0b18d8f11ba384a053c0831bea001c6fe83051c0e020c6fa84851c1a12040058e0f013a036c0538e1302b2058c30e8cce814f001c6fe8e07010637d4028809d0b02029c80a900f209208ea053c00b1c1e007403a8e09084a0612003c0bf1bee03cc0788023192a324c0c880070176002c70780151c0e020c6fa80f51b1e1cd40538df88263055484940a781ea363c703801d0f26090412487af21dd001e05d800b1c1e005470380831bea027424084851c1a001c09880a71c2603d46c7814f1bf214c40ad8e0900ea0a3a053c0831bea001c09881330016383c00a8e0700a2027406d81590852029c7b48134800f02ec05f8df701e603c40118c951926001c6c780f50323384c10a823e81eb085c70340079c0e020c6fa84851c1a120405d800b1c1e005404e802301ea001c0e281d11bf2380c0b18e13067a1e4a0b1c4291965056e212851081eb002c707802500ea00047049067084a0f4c385851107ba1b1c867400780a242ec0b18b67000e08fc2bb87308177002c70780151c0e020c6fa801d1c1622642108df9015e07140688d8f029e02ec24084851ad2383205dce07013a2b7200ac01d016202f405784211c15002e05f8df701e603c470380831bea008c64a8c930912002c6fe823f042a384c00a86b91c02090412482471bf638446c7803102aa10da00ac0bf1bee0054011800b1bfa08fc6498c9501e603c410a8a831bfe01cc7098577010637d40e98e070912014404e80db003a0ef485d828f16ce382c39d8e0902a21e746fc4015801637f4703801d1c06005405d80b1017a1ae47058e0120aa))) (q (q (ReplayFast.packedGroup 6 0x419c380805f1a4d002e6538085103d00260028001000e0acc1568e031bfe00246fb81c1194d00260088df5000600346c780051bf2053c05880c0800b000400180d31c020a946ff82ab1c260a9c6fe80a5002237d470380050e02371424080a7091238340b18e0e800b000c0068d8f002237d405881308003000470380111bea0034206841b0832382c709800b1c1d00060088df5001a363c0aa80111bea00ac0028003192200ac00787090ed200446fa81cb1bee00040098dfd00a6002470080b1001a363c00380311bfe37cc6fd82450fe63842018c1e7194d00ae00080131bfa014c0048e01000602c40068d8f009e3f8401580330062014470240538006001c64a8c9300e601c46ff8df7040a0c8c653881f1fb617e41a08084802700346c780111bea055400080111bea000c058800d1b1e003c380870700261afc6fc81c50c22351a009cfd31fca00446fa8003000e079c3c386590139003e3f38002801300446fa800301a637e40e280b1001a363c0278fde800300446fa8003016200346c78e0303a2000470080d31bf2053c0048d291bf900260088df5001a363c00180011c02034c6fc814f1c0602c41208dfb00621d2c83380090abd000600180b1001a363c02780111bea380c0e88001202a412438e8701001e37f4183809e801f00446fa8e0303a200346c7804f000602c4000871d0e02003c7028013005600c4028cdfb03fa000c054800d1b1e001c11f857717da38243a78e06802700446fa8e0303a200346c7804f000602c40008ff8801f00346c78033001d000670180111bea000c054800d1b1e001c0398075000200246ff8e09002637ec0ff804b1c0a003c3808fe502aa1e3a007c003016200346c78007001e419c64880628027380c0068d8f002237d40aa800d1b1e00240088df503a2000c058830303f10046001800d1b1e004c0698df902c200440298dfc8023381c0288fcf0006004c0698df901ae382c0088481016200346c78007081a1fb433283951c2638242bb857d1c2226f46ff82ad15ba072405f4053800600346c780bb0025014638080548027381c70080511bfa0a9c008848100aa1c047e78fd300ca014c11a8013072501960068003000e07b406c4055801a363c00180b1000e03ca028c007027e381c0a38003016200346c787bb1f9e00440a3848100a2383c0068d8f1c02000c05880550aee34fc1228337017237ea02ac4191f9e0e52028c0110902000c0068007192a324c248849307da081c648823f081a3702008c0070289000e0018e06801f00cc6b04005838a37e2001c0070006028c008805109020512001c00f1bfa0014705805300060a9c0068d8f0d721bda029c58100a50146008805900aa104c0288e0880ab00147058003001e37f415386b901d6060c029c57d012e384a028c005161e382a008c003001e37f40068098800b000c0078dfd054e00346c786b910de036c2068e130dee15dc2be8e11002237fc05780591bea014400280751c12172c71a4005809e1c7480a879b0e3e1c048248005212604cc1194011801e37f40068d8f00060a9c20686b90dee15f4708857710de384c06d80110d8a014664a8c9303a6383c3d8864b1ef100460078dfd03f601cc206800d1b1e000c15386b9009e001c38e90150e3e1c048248481212608cc0a38133028237d2007c05b001e382c5878e091c0e003c705805b002240247074011882601d40078e0b00b6000c35c800d1b1e004470880971c260aac028879b006219ca028c00d1b1e001c0e98df500a204fc38087748023000c35c800d1b1e02bc2118e1302763562007c05b0006003c70880af0022381c30d80ef047d00467088e070aee00346c780030c761ae430d8e13084e189470490010f2e1da43f982c51bfe09f46bf400f80060ae40068d8f1c0e003c2c487931c25003e7038003057209146fd800d1b1e00c46b087090ed21e4c70986b904d618cc00783371bfd003e152800e800738040018e111c0e004404b8e1300a637f41cd8e0506a20e341278dfa8023004470380551c16019470480af21fe37f402c8df5001a363c8008b670e1602f4037807d0566380c19e8d2b212501be0e281d103110196705806f002243fc6fe8e0700aa019470980830be237fa041c40d001a363c05e82ad0ded01be00890ff1bfa382c70380031c22193c7098065856a00346c780bd11b9004600180551c0e02b4708800d1b1e093c1248dfb1bfa00c40328e131a261d547e98b670e0235f46fc8d611c16052c20f8e0f1c121cec65780111be901960068d8f0062001c04b84291c16383c6f0895880ab381c00180531bfa015470582d5001a363c708824f1bf600c43968d611c1e1c043838fd30d7e20241b4818880c7387c6fc4055812e0b347094053826e000e0068d8f0006014c6fe805b018609046fd8e070af2384c00a806280a705b4001c0530006016c0068d8f1bfa01646fa8155060a15fc4154003801a363c02d8dfd00b2000c6fa8e0305661c6a029c0531c26019402a8dfc80cb014c709800d1b1e001c87f8e070106382c20f8e0906aa31845b3870b048237ec018806f00ca03c40014083817a142c037c00d1b1e00c44d98e09083e018e1e28e0a80ab02bc15a800d1b1e102402a86f71c0d01560068d8f000e000c078808280a700346c780151c1602bc2138e091c0e) (ReplayFast.packedGroup 6 0x36a2198c319055d0c8602c80571a4a36ac0a88dbe863b016c02b880510161f1437e8563110218fa18cc05b00b20c5e18183011ce50abe02d8059055e3b5a18ac60b0c790bee2a1859d0ac101be3e187cb0ef21c5c38c806e85df1aec40287c509ba2a1c47642bb899e073e08c84df11421a3417781ce829730240a541cf839e17241b682ba85df0b9c45042d98c020e046b242d78b820dec26685ef0ae90b4633f84cd16b50ace56882b315a50a1e38b8286859f05444bf42cd9e3618e478242678d3e099a164c5ff0a190b16263847e81333cdc23e407d813201f215dcf37057508ee11d84671fb9026e302809a85871034208840b1e310b062278a70809f013c2138b1882e713c427c8172857f088417e42bd8aca313a15bc4a30cad09ae13589f909e62ed2040c22f149e0202159caeb0a0a2b32158c30519b10abe1828e88855b015c01f8a5c85570c2c49542a989ea27e2153c4f712290a4e14982a712a6128c4a242a7894a12c459a429392862c7c2558b2c851f31ac638859d18bd0a365288a430612249a142c41b101d05c6369892082df05c40b742818dda2db41a6427b8d1a118c2328e9f16d50116201804507fd09b6232812281ff28f43448c5c81fb133c03240fb80b6016444b88ff120223ac2d18cfc81f303fc07e80fb01f22b1a07fc979122a03fc49d426b89e213e4511420b809a34e20a2c6810cf2082a076c0ed028909a6340820b8d0e1a3410542678d421a6c59b424595ea30fa08bc69b17e1041e08381170051078609d81e084771ac47c540a7844e029a11cc6a520c508de2ae88ee846b157417741cf899e073a119c6ed0a7508be20687be81431ac4050421f8bfa2432059c54b120500b601680b2842f107c1f94207884e17c2102c6e51eb902460db8090840317d432d41ff8b860f82065c0cb07f107f6265886483f70b9453441f9893e35aa0fbc0470401021619181a100fe0394042416d856a05b20a6c6e7029907d608984cf190907b62dd831a83d310b432141e1831a06d20edc32f1f95075616a878c83a734f45b180b883a30b1c1a241cf822e0df423d4189831242da0e6c6af071506260c48afb038f17343954189831224dc1868a948313071c0c441cb8dda2c1205dc5c5017507261b68476838f132c43d8864838b13540c041c38c0a2c220dcc5c51f8106a611181958b8a246a0c8c6dd178219020c6c60519ed062656184e915b1061e35e8423202d061637490428307180c163902a82a7158c65d815282e305c4633861318d905c6306860f18c505be6358c710c1631ba0b6c41b0b021d7a0b2cbd30962262a0b1c62f0785057e1f4863c80e7183c039415b8932038c53d4159845e2f1a0a9c2df05e5053e11f8254829b218c5de414b807a05e209dc5f719ed04de28d90e6826b078c0888c2e826304440c0412f85c21fea07ac2130f8a1dbc336856281b30b643fe4037885200dc5cf80d90da21b5401b8e4901ea11740978d7b197a100a097c6d108e503d601b8e4908ba036401b8e49037a070482986d10d2a1b5434b80e50852068419187c907a63fd465e8b9c81b300dc72481bd03820394827842906760c8428c90530dda035c07986b101b21a3c24680f4806f414c0de81c1006e1bb409787b10c9e0d32097c1bd038216ec01bd05300b210a401b8519025e31ec6b180d6806f1bb402d904f0852353c06b834d006e1eac358851881af10a43d880d70c6104be33884c11a9d03664ce87f9007e191c32480d881eb114429f40378ca2192436b4035805a00d401b8dce81e71bb467b40f19ac210346a240ef84c623ca075c0e91fdd036e2ea877d062d024606380410121035e37480bc81a72bd462c40d180da2b52067c02704e5030e1468562818310bc31e40bf898a301a05ec6c9118102ee65b909d1702339c1c240b98dd617fc1678666814f3e7c2e28cb4814b147c34582fa814715242d88c4c8143154c2c740999ae2026425884b31791027e5328a66800f001c7158e2104fe389204ec6d3068d02666b880991829026e2218406813335c42578bd0812f025c71e815d1b5d025e0a681551b39022e27e8c1a8107308c6068c3c80fb01f44d089790942262203ec07d043e25ba03ec4ad12d501d603a8e5f02aa371a03ac16102a236ca039c59d0a8618f4671856080e32344697406f85be084c18e82631d6606a4179406586ea11fa031c67f16b5017e2fa827119ce196a02ac2631419014e27a8aac80a326440bc404f8bf209bc2b94031941613dc2798bea805717dc30281b48027422c82240118da60ffc20280cb011d003e07286e2801b180c1118f4c801730140ab816702bd00265ee80dc800f001c77682831d89001e14282811d810016314862f084e15ca001c08b188900060088df5000e140c00182d3001237f40088df5001a363c0028df9029e000405280030162380406c82ab054a384c6ff8e07012e0cdc20e859b0aee1634704880f066a1fd2003c0091bfa00446fa800d1b1e00146fc814f0002000c0588007001e380415282a91bfe380c102909300161c043c28df6801f00246fe8001002237d4001800f1bfe033c285400f801e380c0048dfd002237d40068d8f000a37e40a780030162001c102800b1bee14e43c0400f8006035c70580091bfa00446fa800d1b1e00146fc814f0002029405080b10a72)) (q (ReplayFast.packedGroup 6 0x166c19c807b00e60b541ca8059108220fc4188839107620b44158403025e127c24c8390825f150c7eb88050f8a04bc2378d368267030c09985c500e6093c1ca82c702fa347c1f98869111a084c42f417d80b2016c0398017072a01ec00e81291a560cf40b38895061e21a20b3c2b10f123992099c017072a01ec00e8129001601cc16382d500b6015c00f8259045a030c695834303d6117a061c395016f06b4420407b801602b403d8521071e0e4c06e8519046501ee1ba837b001601cc163805b00ae005c00f807b072608b412c839b0416025e3768f7c80f701cc16380170152024c00582d5015a016402b811f05fa0704639824f067a00bc658802d006b025c46c830d115100b61ca884100f20cc4415400b872a059c01a802d072a01cc054805900ae007400b800b024a12dc17f8ca100e21a040f98533177a093c1da4035806a04ca005c0a900b2015c0058d2b097a07ca01ac395035a0c3c1ca8586805b01cc163802d02fa06bc03d8035061e217203dc17d00e606bc16a83d4806b005c00e8395005a048c0d7805900ae002c1c9817d00b2016c0398017003a0e540168123035e34ac02b800b039e025c0eb80dd093e146c05482c7011e0ae467d8001016e01ec15780c304b2166c1cf83e3006a202c40686fd0dfe18fc20884310eb61ea46cd81691b32412415a8d4280f701ec1f742af90d60c2c44141af82fa0e5401681ad91be20a20bec02d026721fc1ca817d1081030e03982c70072005c00f822d1a3634ac34987d4805b01cc16a839500b601640168c8105fa0be41278ca50186210447e88c5112a23a46958133077a0cf418c8e88818701cc01682fd049e016c17c8ca50fd6084464082d5072a0e5c061833d055e0c644158893111a223c59883e2818701cc1638395057234ac4308827107220ec2a180c3035a06bc72142af80ae0abc6f18e4702ba20aa1aac07305aa23f4474890110a223d20ecc15502a23722016c395005a059e412839509da20d203cc39500e60b5441f805b00ae166c2d18259044e20e2016c02d072a007400b8125061a211c03c805900ae01c427984c7005d01e6016830d110e12ac03982c710be211c1ca801d002e0494054808f00ae07cc03c8155098e379c6c9848900f637bc4418533095101e602c8057098e387403d888306ea1b7a016c39500e60b1c420886710b6231444a8133072a007400b812508da02a403982c7011e016402b81d902c2059c1aa83c500e2385423a807b005a0eec381868500f20d9a1e2c39500e602a402d8059067a07cc2638e85060239ba1aac0a900b23a3c1aa8e58877702a402c83211d1a0d5626381f283b3016c02c80571b4a0c041aa833d00e2368426381d9005d0d9e1a88366873b00e402b83b507661f6448f4395872a0eea1cbc22705aa0fe41cb83f907890e561ce839507a6103a1fcc59f0b4623c21e3c6ed19ad0e5e16a822711cd0c1e34d88f880e701cc1fc41cf815214d40f9407380e60e5c376834d0a6a14cc65080390d2e3cac32a81ef07c2166c02b805b04aa08441138443060e16ec0e783e3100a1f141e3840887c70c3465f8886872f3cac039802f072e0e6c1c788e0872f0c1c0178f2b0b36015c02d82550422089c0cc85bb08060f8c35d88050f8a13bc1cb43e3805e12cc2568831072a212a1cbc8ab11623b8445640739e5601cc1fc83070b361bb402d805900ae17142e585bb04aa0f4c1f08403069a08441cb83e305f21a34340870d07221aec40287c50812104c17783c7082f00e420ac5f71871104e27b88aa872f1bb41a3832d07c21a5c02b84c716aa0ebc06b836306ea0e5c44f84f910a50e5e27d85670f861be479d880b1f1e1aec47f8397039f073c417439780b2015c0b381571b4e36dc31c8dae839f13ac41a407387f20c1c02d8057005e0e5c1d783b506c6166c2e285cb0b760954108840308260dd40e78415096620fc41c883b105e10bc0398842882b1aec40287c50ace13c444f44138b8a166c017841309de20c445584b30ee2159a209c395081f212c0174397872e0e7c7954397805e0fe4183805b00ae0ec41cb8395098a029c75e85bb04aa103c279884c881f08441ca859b093e1a7c35d88050f8a13cc204c85910a63b8442a4397881200bc1fc80a9002e0e5c1c781f3011e0d343698407109110261838487110a0c3441844038d421a742dd888e87f30c1c1fc805b00b2015c00e801704b609540cc859b0b8a16ec108887d10ea21dc770869d0df2202c35d849f077620a400584b302460f8401743f9860e237c1ddc3d307750c1e02d805704b606642e285bb11d2225447a88fd00ae016c12a8211015a01641fc832d120218bc30788fb060e33521fcc05b00ae0954108885112010fce186830b10510f8e00e80170dda0f841f143ef908e0c2c42243e3998a04921f0c6ed203d0f6e67f8ae4878f0f1c276889c87a713541e9439580b2015c0f1839487ab0c34449439780b6015c163839687a7016402b81ef02fd0e461c88833094620c2105c20b01b90f1e27c84eb109d0f162d088e2877b168c2ce88f48547023430282a28777016406e8d3b1c890e76267811909bd0e5e1108254872b04440bc4393896e131c06e4391896212ac452438f823e2f7c23e438582aa39621b4c4c309a603721adc05b00b21c8473f435580b6016402b8dd5060a) (q (ReplayFast.packedGroup 6 0x3aa078c009133903860048aca81b3002406c40038012000a06ec009161d012e004804a802b002400a40d780122e02061c0090b9102ee00480ba817b002462240b7801208aa057c009169502b600482028153002486140a780123a7a040c00919cd01ee00481fc80f300243cc40738012392202dc009015d01660048f3e80530024014405780123cda026c605186500ee0c6813b046d00e634b80bc806b1814472403399720a1c3e5402f801202bc1698280805b1a3c010c00905c5007e004866e803b0dc423b401786460672005c00902362da2004c0090016007400b84d30299005e00b8008803b0024373801d009a0da4361401d8012002c3738bbd0d02332a005c00b00121b9c25a8211003e0da446380090dce12d467088bf033207fc46188bd0b3a05d2005c0091a62002c266800880170024005801786d234c2005c481001223541ca80090dce007400b84d30d86002c34081eb024a0be200fcd310011002e00486e70bd5002602c80570042005c039839500f600cc01a83890076093c00f8009093e01c41da8831088607e2004c039002e0e5403d801d001204a4039803b049e0164016801f0066015c03883991a2e002c608802f006a0b54056851500ea149407d84ff11a60c344444039801600cc00b807b004200d41c4807300720e540048d4f0f9e0fdc03c8cd309f617dc196805b01c200ec108801d02520d54183839705de2054475407980e600ec019801700f6008401a8389001600e41ca80091a9e1f3c0548299003e06f419f801d03c2068202dc01f0076002c019801700f6008401a8389072a00246a78073007202a400e807900b60cfc3e781e1053206840de405b80f2007c039803b049e005c1ca807b003a002409482d5015a016c02c8057005a01c431787ab0d62136203cc033002e01ec010803507120e5400e80090252002c03982d50886105c4e48cd2803f01cc01d824f00f60e540048d4f006a0e7424f8033002e00841c4800b00721f542fb834303d6078400e8129067a00b410882d5015a18b4070801e8077002c019801700f600d41ca801d001204a4056805b00b2015c5de8259025e1a34340839f02fa126403881eb0a22232474b81551bdd00d600b839500f60074004812900b6015c11385c504b100260048d2b0186002401d803300f6002c03980390042005c64082fd1a560e2412781c1005a0ff43e74009807600cc03d80730072016c0108017067a0d0c0048c8105fa0be464183890422093c6528c33073a00b42fb849f003f007c18683970936223426e8890803f225444d8355065e2402004c00b03d600bc02c807300660b54056805700120ddc65880350185002600581eb00e600cc163805b00ae005c00f822d04b20e7c004403b8066002c03982c700b6015c00b801f0d2e1a4c116803b03d6096406e839f0ce100ee34b83951a5602da019c079007601cc02d805900ae00cc040824f1b9a0554731408180f200cc0e7800b03d601ec1ca8057076613642408081061a035a040c00b03d6222c01740798266029c03982d5072a0ae402b8841107e01e409780f10d42093c1d883b3085a127c3218c990d7500ce040803b0266029c03d807300b2015c0a4830d060223a44598167049e0ec4019816b1b5500ce02b8073007605240b3824f076204cc053830d11d20b5447e869700160e5401c805902ba06b419e834303d63a241ad8e7d1c721b5c2d6859d00661f7c1f88e1904c23a020d6c07b0266029c45988e9064205ae1b288a30886121a0b3c05b00b2015c0b38da3067a058472941579b6a0584730414980f62214274888881030c1404080f1872a20aa040c305007604cc053807305aa0ae402b815702aa02041d883b3085a2254446889301ae168c660864281af01ec4428887097a121a040c07305aa015c2cd824f0b7637444478895111a224c2a18fd70b020c7201dc133014e1a5c03d800b00e60b1c1ca803900b6015c00f821104b20bf419c8273025e06b41d280d7005e1364240816b067a09940d8808100760c14118403b80b203c40d7803b1cfe39e40a48e4e835f016474187ad02923942078c0591cfa39dc0a48e4c8077103402c805700760d443df80f10f2e36a47de88088103016c02c81af02aa39b47358e171cce020473441af80b6015c6ed8d911bae37646e98081850602020b5c133042201ec0d6839501ae1364240805b00ae09641d280a7025e007c03982c7067209cc1908d1702d601640e7875d035e05841c241cf80b601640e7816102aa39520b5c05b00ae084412c85bb041600ec157835102d603c46ef42af80b2015c74981551bd505ae01d8351081a1efc07887971f7a05aa105c07305aa02b4317416b80e60b54056805900ae05ac3178db682d70c140a8816b1b79035e02d8057042209640d683a50266029c097801f00e60b1c19c8273177a1a2c2dd8697001602b405480590042146c0f58cd30642345c06b803b1916325c6768fe907ba0b0c3ad81af039e1d746e581511b6d073e02d805900ae36940a88dba835f016402b8c211b5906b60998211177a1a3434080a7025e05f402d805704b216ec005869700f601cc01c80ad00b21264038834303d61b5c6b68d350a2e23246a08ee31e2a1d74798417d80f6002c02c8057093e126403881eb07b504be5de86810d1a016c02b82590b76) (ReplayFast.packedGroup 6 0x294c2204107951e12b454540cb96ae167c5ae40198196019c2cd810707e61804221844714a60ddc5fa854d088a00640478ba6889b0c2c1f144458832168422284ef09ee287a222cbe509e628121f9c10707e6111422689f1070e139c4f9444d89d613c41c38a0e888b13e427684f3070e2e821b3c367138a13d44e1436789ee41d2154c2a906cd0de625684a31599041e08385a306f2110c21ec439139613cc570443986160f165a384f313b50de608385a3087a0c2c58b84f913b5041e0838067088606e60dc8379183906e61bc8b4c820f019c1e240cb8196041c0dc807b083a041c0dc806700f60efa0dcc107088606e220ec5a30ed906e60338282820f041c065c1b90196330a083c4450b46041c20e8ae0820f113421c84450b461684033841d1882041c3f1444d888a168c5c3444580ce111457384e715b51116033830b169a139c5a040bf8d6202fa21cc4390883168c0e7443980ce106220ec4f31dee272a1bcc4f3027b278418589cc817f166c05f851d06d60de4014813d02b9106620c8a0909e62fa220cc4ef09ee288a157cae7095a2b12071c18101c605fa083c439099e03f41048463020e08f431682ae8393015c0e4416b82d62e1a141c283088a168c1b3c36717310a0e15485a30505104659585a316490f4e211862c86a30dec5c942b186ea101a0e4c4cf08f2133c0e4810683ab0cdc14e40b989462cca033c0b900cd064e035841882670bac11f40d9929212c4591406780ce064c2cd84d105aa336c220863080cf07541588067089e1ba42638f7c80cf07540da82b10326166c37580d900ce104420b8132856307542258193056230b4201830d06a2167c4b884ef13310ac65ca81d58b361074374844f03aa107422782b1089a107458583d285630ac4825444d8b36064c2108132888b2e5c50144379692167c5a3443387aa0c2c50a41338eda167c099843186160a7a099c76d0b3e33e41878a9280cf17f4222813300cd10be82e8ac085c73524171442180da106a20ec1930b362e3c20d806d1489106e16a84198ad6097220bc11f071e0be4209c37d06da02ba208c9470226078c80d81c0881f0c2c029caa700a62af2201c403162a13d459143fd8236089410d83fc880713c42778b108327064c2258402826301b4098440d81d6056a204c68d05d229ea08dcbbd05fa046c0574403832606d40ce40d98156079c19d80d887fb02bc00582f887ab0f5427984f916290e5e1cb8b2309e62752141c4f709ea27d20f8c9191281064e0f8859b171e412c16a83f70436089414183d30326015c7b681f308a601ac20143d387fa412a141c2d50dd6166c7ca828307a6016a201c33b04b60b9414043fd835e0cea1fbc339067507c661683f703e2064c50a43d593a613c44ec41f1985a0fdc0f8819302e640920f8c3f7185a0c2c27c84f3162a064e16a859b089e064c33081f107a90fde61683f387e60fdc83b83f986160fca1fbc4f709ea0c2c4e143f387e62c4427c89d487e713dc27a89d287e31ac43de41cf93ce073c5f143ef89d613c460f43e3861e2532183c30705390f6e1858b26853f0c3449a40c7818e0a7a1eac62300b50f4e3118660878b0f144fc84eb142d0f1627c84ed17510efe1dd83bd8616229a1ddca97076f0c3c4a8414b9f0a044c0f181c1029606ea1cec4f909da2c4a1cdc1ff05f10e662748ada855313dc154439789ee417a1cac13714f229aa1c9c0e70249010e021804703810e061c08bf4870f0dec2638386814b089c05243878b360c741c384768723131c634831d070f118c1c2c46506610dc6263812e86d3166c16cc60105b2042c05d41b98c0606e21b3c4f914110d9616383e086b72b8c2778ac086ab2b142778ae686a325cc277899a8417082c4cf433f94c62fa42598976866308a410e8028829b015c0a6432183de060218ec51f0d1211da052c59b0a3e02942a6854f03fd0c6605483b085330a6428f42ff897a0ed20a6c1071939006600c838705fe166c64386930ada1a24341867d02990c1e817829e85ff166c2b8856f070e035a099d00b0cb902e659e859b1a7a04cc05c41f783ee26045e542ef89ce2cfa171c999095a25c2165cbd709da280a161c11f08d50ad6267907e82f7133c0bd42b18b36064c15883be856725fc18782b2856307c419e80730cc10abe2cd8592807f0df41db803f08fd0a6612183b085071104229805a8503198449282150daa1b4433341ff824207fa13dc4e909de2de20a6c14d08f90986130892b09562ae2130c4a3096224b211dc2cb059105960b284a3095625ea119c4ed132508c6187891284570c3c4bb420b89de25da101c203182612ac4cf42038966129c4c341fd897a166c0fe41ff821a00a20fec05920fd07e6276898e83ef12ac251897083d313dc2748a1083c3135409741d380da044c2678996839f279c27b8a1c8397205440584fb0dfa07a466940e188ce03820dfc1f11f2506be1728bbd044a2efc64180e5024906b6148863c8357187c43c419d8676412a0a4c11f029211e2080c6ed020106663768cc4825f07ac0978232831b189402d417d85a6016a0bac7c30de6437a0b5c5a304d5059e0d081be8133095c0d582588013002404c415d801208ea0a6c00903ed0526004827a820f002408341338012415a097c009039503ee00481d280bf002402f40eb8012))))) (q (q (q (ReplayFast.packedGroup 6 0x127c07886bb100a1f140528681015e0d841e486bc814b00045de8211144232e405d90a6812b0f54186890709e6258a00fc68d08ca118c00f406793ee2e8a021c37d06da02bc03185550436010a031c37d06da07fc02b866a808708f413b820e8077272483540098c0a0a0a000c59b00ce002401d84d5014604bc000403b808600ec2d08063012a2c9c2778b48812b010c031812900cd010e004806703ea03b40004009807616840318095014a0254000800900ce166c1c38042801300ec2d08063012a00240524149861e2502004c0670012018c094ca53080502fe4a4830f151d025609480668013018c01d85a1012a0024052c3e315250026033809506f6166c68a800104620874004810b0662152402b836106d2152480183d70532109c2c94095814a019e031803b0b42168c5a9814900ce13540b8812f017d019e031803b0b46019c5a3809502e3052401d80630b46071408c80fd167613ac58b41498076168c3b6803b0b46018c2d08b5300ce166c0b88149082213dc04989da829300ec2d1806302e205244ed84ed16750576358851d02b905c601d85a300c6019c5a380950b462d1c2788b1706ea0e3c2d183c4812b13bc208406380c602540b881c583a600020b8c0630576025205dc30d017504c6306823881772664279890e812b018c05d803b0b461db4186841703f2243a031c063017600ec2d1809502622afa028c1e300a104c627788cc812b018c0fe80630176107401d4063826202540b883f300ce018a0b8c131017600ec2d181710373436c5f141718b4613bc22c415d88122ef417c8225081904c604a815d09aa04c405f415d8176019c2cd815d01271bb404981eb07fa0f84221853d06d62724838415d817600ec2d1830d018b25c427b890e812b02ec01d85a10b462fbc04a84ef1881025601d80bb00ce13dc06280948263079409840c580ce16842d1830d134a062c04940bb817605740628a5306162bca062c0c502bb00ec2d080bb025206e40ae81f50861057601d85a1017604a4185835a81db133c08c8c848177019c094800101da05740068a5303e213540f2806d038a040c05d817108a22d8467641f18b3604a40008387008603b20aec59b03e103b6094800103c204a401d85a1086100ee033803b02ba03b414b81b903a605e60bc8b4c852f019c076815d169a0a5c20b817989de2caa076c2970076074c033815d056e0bfc14b815d0076019c190806391b60ba4088806d03c6018c07681788643105c22984ef0ced0bfe01d8297025207d40ae8067056f0c2c1aa429782ba00ec00082bb07e5030e0618023003d07f60f0800082bb05740fe803a84571354221845c838b01b40f281c484172fe46008a6f00aa2dca0aec03b09aa07bc03687b88077019c0ae803b0775057603383bd0077057420b803a8293131c0a4403b80ce0bfc115803b00ce082c18684ef169900ee17f80670456019c01d82b7052e00ee03382ff02ba0c841db803b134d0ede190806702ba0bfc1868b5700771a5c3768c1100760cea190c06706420c3427a89668643019c27a8b1a812707ac1f083fd058e0b4c012801b0c0e024c61c8f9b037907c66ab83d303e10bfe0948067052e0ade4368950852f019c186830f152d04a62cd80a3844e2ef4040c68b05ce0ba404090068087294c0f583e10086352c0518297038206f40728128808731440218295852a2dfa052c37b01490a2623084b705110576033815d00ce0adc2768b40856f019c119c30d04650aa626386ed0d2e33dc5c483390c0e086c11280570411032e065830d135a269a144c6b102b6102417c42838d2e08841638b8911ee09a414e422ba14210420aec913061a278205fc001018a0fcc26a806d00ce045403684d50b361ca4358831b017e04e421f86bd01e231ec7ea80490a660fb208ac1ef0f7103162a4859b0462401c7cf836f015d018e2cd831b0d62147400c815d01e20f4c6bb4019844a0452000c00100c6006406285a11c5d031600080671ab90066000806700c606e44b083870032166c5db837f0189018e0dc80630002294c1c3836683e31524349859b05fe12f435883f10d56147412180811e9a11a43678a7f0d1d031626a806d0505018e00081b9003203142d18a9100c64242062c00100ce06e400c8a9700c6229a04ac4410b420312031c4d50511000603180950b46168400081b9070e2d42031c0950b46166c00081b9098e006401f81f1215a131c34a8cf50a923e7403188ae812b0c2c04a81f1800206e426380190511000600081f10b420f6c27b89dc83e3019c7ec806709ee3bca04ac067076d0006115800d14a608c404a82a92146049c1878aed061607c400042a980da06e426a822b04620a0e0f7832101c604aa118c229014508ae11585a30eda06e4033818b050508ae0dc8067055208c427b822a85530aa40c5c6ed03de062a15ac2b7179e12c44c341b9856a00641f981b908b628520dcc1b90b4610f215ac3f30372168400c859b088a0ad41bd84470899111622282b587e606e400c830f0b460c2c2cd82b5129511761bb8b9081b3036425684b3128502e622e80b91645117625684a7163d116e1bd859b0c02101c1d881a920a111561858b4d095a2caa0dcc0670371114e621859f1891111e2678b90888b294c18583d4888328bc2cf8a2a87e7019c4f784450832) (ReplayFast.packedGroup 6 0x127c1b080dd023607f60008f1c82372ef4021869705fa1a1c340868b05ce0ab415b8339199a0ae416380690f9a104c24f868d06c2037478e898d100a28840e2877b0bae07f427981fe81bb0f340ed40a5934a0c345a9404380860b542e5825c80872ef4173804304ba09542dd823e80e305bc0668f308087010c20b8bbd0642028c174833905ce046c052825901021a5c3408ccd00fa13642cd82c7014a08fc169868b0d0e1a341ad80dd06c20dac30383690faa01c21b4c2b90f9e07644a7895512a6175c4a840dd86ae03721adc2730d1600142fb846a81bb1a2c34683af01ba0d82190cbbd05d2010c20b811b014a096416986810d161a340fd839f06c20a5c135c05b02430f2419040c998aa13bc5ff40a585a61a04666868d0b76339403384d907660ed41b584231961019e0c6803a80872ef41698681199a07cc03380430192136405283b2819309645de82e705d21a2c34680c308260ec4672836107a6108c1e68cb08087019c12c8bbd05d2010c4ff406785fa019c09089fe80cf2ef417e87cd08260b1c064833905ce09cc345868d00ce083e19d834883b709ac7dc823313fa27a40ed820e80cf16ec2cd82b90da6001423b849f074a101c033826b1f72175c4fe4039807206d21a8c5570c0d0cc60dc80ed1706434c3068a72812317e40484259977a0964173823e86432f5401283d8863f28b42768c2881c31b242a880e085ff17cc33340e1986a038401441118222265a172c69710e6256a007c00f1c7d0b6e2758a7c8553328c1548572853728d42768c3680eb26d40df8074819b29d45424091813a0d3404880cd05350b2e057839a856f094c1238ca4856b0a64154c33b01390a660c68813052f0f3c02d4191959e0642002c0050b210a4e010859085131b9c1a6428380920e4a0d3ceb71d4a38b40d38de4829f2ef4173814e83b3076418283011d09076654f8ed282af07640ab42818aa6164c7e1836084f73ccc78085d11e5106fe60c8c3b0a0a31c20afc6ed037d022e306815e8107022c6098c570a0a020a045cc0d0116020a06ac0d508ad011e5de82f9008e3d62052c0a505f909e62e2837b0721083e1f78ba509ce2ec2062c20f09f2031213bc27709f213ac4dd4277937213b452c426984d2271c27489c484d313dc2768aba847b1f143ed8cf10b5e1c420f4c1e9059508ee3ee9098847327642768b3884672eb43894137826e292a118d065151506e60dc90db0d2108ae51f84ef1481083e4e184eb138d082e1bc8ab9094e2af208ec0a907fd042e49584ad126102de1c78373016d02267b2808881af047408580d6801b00341118603053a0cdc2e282568407291c2748a4883f71a0420441f9873a274c27589d683cb171411540818b8a02020cdc3a915f905762de8350828b172c11d41418d92105209ac6e71545033618f8144816f02dc08d40c589da2aaa052c0490f99028e1e08cab028100262dd8b89058e23dc11086970012028a00cc01904420ce405240bb86c219fc2ca40a7a18a33c45c68bae814b0064110869705060afc5de82c700121b4c1348cdd01220d32051c25d04d2200466e40438d62118425b8a7a803300642d980a28033010c0528019171e02ec013819d05ca320c00790ae814b010c16a8b8f20960fdc10d819d05ca07ec5df81af1e72024c04ac06318d1024e2db8f6d03e6033406a828104b5010e02180190176009c012809303ca0b9483c819b215d024e02182bb012a1064088809300a301b4028409380860aec04a81350831010e04a800113d6010c06282b50d7620143bd80a5035e029c19c83e1049e024a052c0a509de13dc0fe81ff0b76024a062c043012a057420c80c507f9029e0da8418814b082c595404380860b946418339023e0292021c289003e02544f5800100861aec402877b0406029c08f81ff09da08cc5a040a7803e0be417e868705d230e40fc80a6840707f4279841703ff27b451989e1137e015451c4043893e080c021847683fb2a046278b4d18ae01545c241f992da181a0fbcf5b0cbe175a0f8c66918a5079619d83c6838b286c27384ed144d04a609484f709d2275a094cb2109da2752061c1ff014e0bf204ac0950b76030c04983fd036a0314094818780da04440284129804e09e42dd80010d6a04a40b2c4d901da3bf2062c553004a16ec35880c5202e119c35e842920d503b61ca80ed1eea098c13d40ed81da098c5b784e716e1041653684ef0f6503b68688be68187025406182e5035e0ce46418bbf020a066a061c0950b76030c00c80bb0aa6031407684d513fd03b600c80bb00da0ecc08a836b13dd03162dd86b1030e0c6a061c0950b76000435a80c5072e057413382930d76200c07680c317e213742a28211177a0bf416d87cd0c4e01a4237825d165e0ae42eb40ed964a13dc4ed40c5812a00044ff86ed02ba059418680ed018a07140d6c6a10d76202c37e88050fb613742a28f5b0c1a175c500832f035907164ba84f712210596350800102ca12fc0fb83fb061a05cc3e2877b19e20154238895682e718343f8881907ca18fa0aec4bd02b905c62a0868b21da158a0aec5bb02b904a62dd849f02ba01f2076c97b09ee245a061c9df09ee2ca205dc0af0185025620b8095003e0aa40218c68814b21cc5df4095803e0aec14485bb0002099c0b9809506ea11f41048121021a)) (q (ReplayFast.packedGroup 6 0x1c10d800b0022010c17a869700ba34c435980a706d60cec04140b181a60c340824083868e020c3668d04814f0b0c004409f8aae0f42048c30502da3cc2041c09d068a06dc202405d805a002408f804309b21b9c45c404b983e13a45f2402d8012012c00382210086086c00581b5021204fc008823f023e00b424b90531af211aa016c1b50aae02840168b9a8097002408f805d1a62004c02e8009023e001c11382210436002c5ec80110422012c0008083067e027c3e186f303fe0ee45cd836306610176004811f00ba130c009405d893e001c110821b0012002c08f8011044e012c000898d100a1f1402e867d012102861d0839f04b5024624f80838002263440287c501062e6c1b1836b014d020e000898d100a1f6c03cc3b903fd0176003821b009608940758009023e010c17a82270676000434b83470d9a1a3c0b881b88097001c112821b01d60024084802100f2105c021822100ba012c154405d86c200b61e6846a8023001c00480790212105c17a821b0442089434b8ce10b7600b426c805d036a00441b5846a80bb002420b8ce10d2e001c112821b05ea042403c85bb005a01f426c80a301e2010c11085130106006406480d31b0a3c1c797805d0c6e19fc79882150676076414b4083810609cc0d08d8081070d1404e81e7053101761ac8ceb0b2900b607586b101c200ec05040118b7600b400883ac805b16ec1d9401180d606340cd400993fe001c10d801f021a030c1b684770106002426686b3093e0434003821b01860db400f804305ea0884112869700221b2c01682e4802322e4366868f06be00440ed400999c23c74003810d0436030c004805d003e0db411280f106c2089c00c83cd02d500262dd836d003e08941d983ad00d6090c004405d99c23c7424f810d000e086c061801f06da089407883610b7615dc04180a300860bd407b82210d2e006436483cf079a144c81c805d001e016c4398d81016201ac2ef82070682055c4bf81a71e6637c41428f20801f003c1a2405d91721b4c02e8273052618247d281c480bb067c13386bb101a1bfc28986c90b9e0cb41a281d719460a4c10a825b012201744bf816906060f52052c1cf09ba281a04fc2e31dc2027a041c007043627fc08680c306da1482021c007049a093c02180790106105c23540998106181a048cf131d3a3b9c75681a51e01020e1b5831880e301c418f40759776020c048807509f228b2048c59d0b4613e45184083819613e451b40758b420292038c59d0b46019e51884ed1861010e00380430436089416589fe8087001c127824d044a0094092836d0766001c1128025024a0db400f824105a6093c12682f50d2e133425b80a307620024359806700861bbc010836080cf001c1128025024a12dc266824f05a6090400f836d0d2e0bd412683b100121acc051849f044e088403386cb160e1a3c3e780a906a1019e012812506da0904169824f049a0ec421680090d66010c1b0855707a6093c038834303fa019a038c513049e093415c81db00220d241968067000205bc147819100e9019e289806702de034c79940678a2628840e281f7010609ea021c34f06be107c347905b0622037c199816d00c1002601280f10b260a0405d8423079a115a003c339033a026434b82fd177a1a1c340868b05ce010c156806b0672001c033825700120a8c038829d1fb60ad419b400984ae1a5c17e8bbd0d0e1a0434582e700860ab4034868d067222e43e6823f0da6104c004829d066a0d82033c00701321a5c17e8bbd0d0e1a0434582e700860ab41a78069199a1a341d585bb04960ea41d181fb06c2028c0338417054601c478b829d036e38d403e85130122033c05a80d381a6139c12240cf9e3e3b8c1c68ec6816b020c4bf82cd061a05b476f86391d9d02462898e9b1e620b3c75d40718da60242033c4770f99001e19c809900e2095c7a38007082e2ef43408ccd00ce01f426c80a300860b9c17e80b5047e0ce412b8f470d2e0bf45de86870d021a2c17382ad00d633343468ce5056a0cec00c8fc3068a0d84132836b181e0b6c0c740b58a26068c77e8e991d923c2479782a5016a25fc7198151036e3ae2038c007082e2ef43408ccd00ce020404c869705fa1a1c34582e700860ab434683390b3616ec1d18361019e144c1dc807d09b211ac1e683c90c5e09640b780711e163bfc13f8eca80cf2ef404c82e7008601ac17481fb0756095c11f86810d1a019c6724007977a1a04666809905fa010c03480810d1a0ce482888b90f9a1b4c2098477074e0eac20382571e8e001c0b58f1c800f001c13b409981ba105c5de80430d020b9c15b8339058e09cc1298ccd0102077c04c807d09b218a4289811b00fa059204cc1df177a010c34b82fd0d0e1a0434582e7055a091c129868d03f60e841b08121013109762738c3084b3263440287db03ff06e407685d921a5077e06e8417177a010c34b82fd0d0e1a0434582e7055a0adc19c82c704e6091c129806b199a02042e781ff0146136403e833b03b201f426c8c8b04b2077c12e8297965a13bc5a7425d89ce10da12ccee51dfa3a6475581a51e2107fe345868d03f60a5c1d0836081bb010c0348bbd05fa1f34209868d01ba11da08dc00102de0a3c57a8f3081bb2ef43408ccd008601a417e87cd08261a5c343868b05ce0ab415b83390d1a) (q (ReplayFast.packedGroup 6 0x275a050c4c7058101be0378cb8812b02ec5498095053d00b62bb8a870f861be479d880b19de041c050810b012a02440168f4a81a318241e1400981a20022067c5b501f50336003876c81970c2c49f40c989e2030a062c8cb19e5030e18581488163000400380a7016202ee2f985b7035502d68308ac881631ad4185830f1a6502be03688b6814f10741df40a38146001c06240a5800e0efa051c30b03f10286186830f09622a2a04fc2ab1285027634a8018803b118c00e408585a20b5a00bc085002d02562e58420812733c469b8c6481232acc27a8ac4811f078c1a640818d12035c23e407d82560602031c2d500c501c60f58cec80ab0154006c2c7001901560478233010216ac047800700e20c2c04880930d421aec402877b061606240da87e10616290403e805515410246003840f011f02041b8809d00e2001c040808f04760c2c0f586ed0122025204ec6930d9222d204cc37f06de02f2048c189012220dc2758ab6812b2b6c2758ab28127341c0fa8de881232b6c41b8ade811f17ec3498c170d0630aa041c39915890206041808107f1020e040800706cd02060408007086502062e2837b098e0c7203ec4e515d501d635a8527153501c62cd8e8b000101a6054840680c717ec2de850c80c30f2c02d405d82ea32e2007c00f143213ac4fd400f89f2003a025c59b04020002023c3151f422c0a021c5430b0900ee31e842d047900c6177804a805f3eb461184e917d1007e148863e8023007c27782bd0aca00440f8401f803e3e9c5f9402d860223ea00fcc0117ee2ff200cc6c90f15002e2748978800f001c0058199078e135403683f7049e045402c831a8023183c623400b800e002c15d806d022227fa005c007057613140c389fe8013075412a40078012412c2e582d5000e113c1fb821b0dda0bfc164844b0676007c0d74009800e057c34b800b19020afc17e82f91906089434380af0012023c00885c706d6110c20083c9005d0046005800705fa320c17c80090d02333410d801f0061003e2768baa8017003c11382210436001c34b801107c2002c127824d0032002404c80f280330f840f58c11044a057c376814100120a5402d81bd00b20f3c191853d006e027a008c007001e086c00f82f5044a089c110815f0dda04940728019049a0d3401686cb035e0cac02d814100b204e400885311872177c2ed842a805b001c00780190dda093445c402589f225a200cc00f044e001c10d801f044200640d78141044a049402c81390762001c007821b003e088400c81af044a0494072815f05ea016c19586cb0dda1a5c2dd85cd01e6177401280e70a1e1aca012c5dd1a021acc0734019800e003c10d801f00321bb41a38225024a039417a822104e6360200cc00f000e0064012824f0dda0cec1a485330769009637680590a6d0066007824f044a001c10d801f044e006401286ed0a62083a012c4bd0e561acc092802505ea011c34b803b0a6a00b41d883890282156c314816f00c2039a01dc72b0dda14f4221802d007601d40ab4019801e001c10d801f05ea011c19d84bd0436007c113824f0e56090415c82210422057c37683490a6214d402d83b10b260d8c3128019053607a409489e5193e12ec3e582870199007e031801f18d1003e0038697177a0ce434686870d021a2c173809500120e4c034800f15aa053a007c697177a1a2c003868d05ce0ce404a86810d0e00241c980690506003c02c83ae801f0ce419d800e8077245427b8978801f001c19c8697177a1a2c34682e7012a1a043438009072601a400782830102333437683490a6214d4003815f00b6028c15c83b10b3616ec12480310c5210ac1dc803b005b00b448484f709d2242a01dc16f053600ec3ed87f1025218fc0df84ba80771c4462d85d2806305041c18d95005b0c34094400f977a1a0434684bd02b5002619d8c10800f0024641819d0012320c19d8009001e028c17c8681199a001c1108225015e320c10d8031082e136401d807d09b208fc01681d9080500ee34586810b76010c67280830d7a108c12183b48063002417c868d006211e44ff40318012003c17c8681199a1a3426c841308f9003e0048c830676001c10d8221044e089400482f9190602bc17481fb00621a04345868d001e00ec11f8071049e093402e816680e30d1405081e704d62e6a02ec29506d62e6c10b83b0801f1a2c139800f0342208a01dc0430076295a018c6810d161a34018833b199a12dc02e803b0002295c03880c880631a04345868d067600c2041c68b0d024162018cccd096e127c108805d0076295c018849b014901760218273000a1b4c04e834905a63db40d981dd0939010e2dd85951a1a09041218f4705520d14007835701aa0ec201cc4e7132900b61b580a900230eb412883ae801f0f343e84009800e088400486eb209600440048b8f05aa001c17a822504361a5c0ce800f0d9619fc34480570725004601c833a801f172c0f9809303250026003822104360024005805d036a155c00882f5047e1b2c01680a3023e010c1128697001e020c6988ccd0512028433f81b106820d842ef832a810706d42ab86cb069e1acc1ac8d05010600ac08e408380fa136428981b50d96020c0d883410656176c0538e971e3e024477140a7816225fa041c34d0da615cc0b18323015624ba02ec02d0012) (ReplayFast.packedGroup 6 0x5c23589ff005209f40bb86e719c2434c0da80ed01e2337c096859b0b86004402881b8806b0c2c082402993fe11ac1ca80750052004c00181b8805300d4003822b20d204dc1848028806b11ac01a8f990269007e42b881d0dfa3d5c52f801f0115019e033809f013a2d7c0f08094813f001c57b409d84ba312a04ac309135d024e23a8c24805b00b45784015802a10a429e40918c1e1a9c79d86f11e960c04021408f907a2412043c1c1037a039431040838426001c54c40818d260bda03fc4c700c901ee22182b080f3249c131895c80ef01dc3d3835280ef102c1ef874880eb0b1c11182a280e70cf4063830680ab065402a40578996053402b837308ed01be35d880b0dfa011a029c37706f6014a035c081070101a63098188803b007407f8385147901860308db902aa394a030c15102c2368a02ec60b00b90146109805c809b17dc05583cb08760112024c97909d2265201cc039134100de109806e805b2bfc2ce8af6805324742778922804724c42788928804308241368064801302345ba81090379000e0038002800b0234376804d03d62fea001c0bb0aba000c2cf8001000a2e540588094800b02ec00185a30aba029c0f081d306aa168c1858178800702ec0018365004602ec0f1800502263e140148f86800b008400180bb03c62cf4163808f068a1b4c1968005012202d47748037093e02e40368051001205fc087821104322f840168a5f085e062424a855103da13ec52b842d0c122f0a01bc231012206b47d288151f960624304803709ea13c455e4037955a2ac4280855114ae2aa2002c0050043000c05d81e3011a06f4163810103a1000e05d8061025e131c00180370092030c275802080c300dc0628003019213c4494830d15110126118830d013e00ee27a8928806f02ec0f080bb0006052c0018053000b0c2c20140038176000c01b80050dda3044097807b013a0cb424f83bf01ae3d6c03a4037a14a0672014cc0902f500160028023818a139c010c0a3061639ea002c003219202ea001c0bb000600dc05d8003025e127c1f082b918220cb400283bf00ea072c67740058316000e61680bb0006078c1df800501b2079c03a8cef10161bf401081d70046120401480870aa202f2011c07501b2144c1598b45004500a6677880b0dfa1c1440287c50d36150c5438d371ec23f2c30785850b062024806822e8047036403a8cef101a1c5435a814309b20acc7878d871e0e3a5c31c83030a5602fa010c5f705720d0c0be8fc51ee201ca002c0bb0006078c1df80d901ae01d467781f70c1a201440586d30dfa00ea001cb8f00060d8c002807501b233bc40287c50ace008417880168043039c00bd0d917b5001605d8023000a065c08181ba800b008c05d8049002e000c01085f706d601ac01480bd04e20012011c0bb0092000c00b85f706c601b402880f70206008419d83450572020c24f86b702fe3ec40be80a901a206f41e5842b00ee15cc304825f1706008c08382af01c20cbc1f48fc480470c2c1458136802f2e3c0018363002e01d406b80d9022d005e05d801701ee014200bc0bb036a005c1a282b900060d8c011849f0d6e02e4085806d02fe3ec40be80a9037a07b41fa8629002210ac7e284fb0fe21fbc3e28f3b0db6024a011cb8319de1a6c4028bf101ce062200bc0bb036a0cea001cb8f017601e40348075077e1a6c06c86bb10161bf4011801700060d1415c82d31f8a1824030401781b20cb47d28fcb0c12021c2a880bd191a005c7bb4023817601e40348075077e0cec1a2802300fe06ea043c44d15ad008e15c869b0bee03dc06c86bb100a202c37e8fc50c861824307842d080e039c85f8ad7004615441398c8c80d302ec03c8049015e01a40e081bb010e065c01080bd01d603d43174069815e02ec02480790bee040c01080eb01ea02ec02d808700d103d62fb83cb08460ffa057c0bb015e014203fc5f702fa01fc1e583ff084610d2057c0bb009201e42fb80f702060cec1a282b9010603d405c4083970633bc402880b01ce1bf40418fc50c1e18241498f47194602bc56b4079971e01e2028cc2f00a101e603c8075077e036434d8cef10063cec06b88570c1a0cb407d407981ea01e2085c45506a903d6262806d01520eba05cc0b90616082a03cc0bb036a157403687b9093e083c36982670d7620143ed81b5015201e41ff40e7861603d4101406b80d6039a047c2c7011d04260728c2481b3036418580dc82032a0c67440fb900a1f14678836310161bf43ed87110c7a18fc1dc842d05720ffc369834a81e319ec5bb40eb9af232341388028817b06340304049821e1b82001c5590aae000c05e80eb00920702075c5590aae1a2c2fb83250006179c20240e7810e0b4c7a940dd821612c42598abc80c317dc03083c281a317dc28a905316f501ce1e580d0806f07ac0c284490bfa0b546c1810100e6021c01b40d3980604fc17683268177001c00cc01901760c2c76c40bb803202ea051d0d71519006637680dd0146006406980d48033028c06e86950dda0062070caa1095a2a7206ec00701b9037e376833b15450376094830b04d1035e57c818881a70dd406940d588860dd45aa84c718d20b1429f835d0eee1002027c6c90c0a3d3c33a804e81a71bb47a18c68801301b41638008809f09bc0278a4d00b502ee11c84f309ce)))) (q (q (ReplayFast.packedGroup 6 0x12434a8f4f007100d600f8064805f13ac4ca402b8386049c0468c50802b001c006c01506120c34006802b1a62146c03a402b802a0c24186800d038e00c200ac015028e17340194015828e00cc2e2804b061e005402c802a802b051c025830f006600d4017812f03d60f841b283ab097a050c127801500c100d6025830f0069012e0a380330b9a051c019800d0b8a0172023c04b008e007c008404b9a62010a023c1c70085011665c80070426005a021c95d000e032c00b4009801211fa01dc59b00e100c60188ae900ea34c2018ced900062a3c570830d00a624c44a380108057233c00640298b8a0b6200ac01514a1007e26784cd098e007c01c402785e60b744a9401f899e007c05286eb099e01ac2de815d09b60dec01383a70835008e003830b002d007e26384cd099e014426784cd003e001c4db401f899e127c34d84f1003e1aec4018f3b004600a401581311ff6259452989aa80570dec25b84cf093e257c4c2860114a601bc4c140298992008e00184cf1ffd007e26785a30052033200bc01f006224e401d893b005624cc00b8022807731fc00fc92b007600c449c83dd003e00442dc8443040a134c49a84fb008624cc2e0872a808700c449c893d1f6a20643e282fb06c617341d6401f927600ac00f8932806300c402181c70021010e018893b005624cc01ec063002100c649e8043006224ec015893300c616f426d837b0d5a37a41008935009600f2018c085099a00c449940438bda24ec01589330086341c49540438bda24ec015893300c62bba01ec0691b0d00c60158d31127500ae2ae805c804709e4011401f9252005e00b8a53126a1a7400f86bb10161bf41bb86010166011c0c4401f80561f1c00f80dc805737a413c8260803f171401640178b42168c49a8a53126500560418b58801b051c0038b01001a2bc42e2807100be17140a38a53185a005c033400d800e0054003801f15fe003401e814716022a64018859b0b76019c30780910f861fbc17d83eb0c79007e0a3801f0b9600c200fc007002b022c006c0071fda051c0218007001a2c0454c86ed02be011457f801f03d60f84015823700b61b5433a83cb002a0f0a00fc1470062166c0af86ed0a360c4c3538007005e013c1a382530492016c056804d03123dec2a2801f0c1a05cc601830306021f143ed8e6d1b4a13b42b080770ba5013e189832d00b6007c0268188808b057c37682d50bfa112c224805b0cc60112021c33b000e010c8258afe808718cc0038aa5028e00341468b0115322bfc027804300cd013e197860f191216747a5809110321fbc3bd863f04fe2832006c00715322c043538147001a2bc404980310dda0d942cd820d1546025404c8aff01be0cb4189801f031217e40278072803f183400f4099828a024a04ac6ed15460cb4003800d15e22c0412f833b04de06240038a990d4e3d5c306861315fe033c03340438b76010a049c0071fd9022e02f8ae8810f098c17086a90a8e182c0778aaf01b5017e278803c8087001c019830d06123eac03840178aee00cc184830d000e2bfc307805f1e96206c40e87250dfa005c021808715e1010e30786a91912010c10881590c7d021e0038033061a0c2457f881d0dfa01c4060803d10321f6c0168d090352021c2a0828d031228040458bb2802f00cc184830d000e2bfc2bb860f00be3d2c40c87db002e021c0c488f304be060c1468bb3000e00cc18685770612005c57f860f00be3d2c40c87db010e0624479825f030601c4016808b836a13cc017408780660c2401680530401017e019830d000e0c24196830306020cbc552808b002e021c6018329064e1a2c17682eb14aa017c13a408780660c3400380871cea18a42a58e8b0402342410e8099007a13e4017408b80660cb40698317010f0cdc099832480e300cc016808700a20c24186800715d101464d088cb000e24c2019c02d006601440388087169d01c61878070810f00b42cc8075899a0042038c007151d01ae003805d80061db2028c02d002213cc273805100b213342cc405989ce2d0a028c0330d6a0c3c0178003019a02dc546403380a2254c001894b005a2524019837b09e213cc4a0806b1209014601984cd12aa00cc0288945005a25243ac838b0bd2254433f894d08ee3fec1b188190f8a0bec042894a80a312e40e64033802200b60198031005a0144395891480a31cac0188033007f13b44ca403d963a2ad2018c007007a00cc3958309005a00bc018802d00a2131c221803f004101463958033007a0c240168723005d00f6019802d0e5600bc01ac4ed168500ce01680ba806313dc563402f805e0c241868007139d00be4f1830f000e2702016c3e102fa01643958c110676334c21281eb0dda0f8400a80ab0d96025c669848f093e07ac376800706ca00b4040802b0daa19d41e183ff046a0e843b68c77135100b604b84c703d601c40cb802d0762406c0498c72805b00f4043402b8d96020409d82370eda2d642458af080530dec02540278bf6430200dc027003608b200bc96100590026093812301d211da002c00503d60234302818b00f6002404d401385be084c65c826300661f0c15c877914b60d1a008c02904fa27fc2358007002e00442fb85fd0c0200ac86980ed005e06e4109803500263384018859d00b900460038017002200d40094011800e) (ReplayFast.packedGroup 4 0x34047402381c601f2009c00d0025007e006801e8037074c00840138066008c002400b801a001601c897d0dda146c01789b1000e005c01f8005124e002c4d482370025002e00d86ed01021a0c4ca8c5d0015006e00d802501ee25f4013808d18e5009e003897d009200964be802500861b2c00d86ed000e070c4bc82a70dda07ac0158b74804b001c00b8211005e26c402589a90a8a054c2cd802c803700bc4d8804b135215141088007002e249c01d89b50036011c03c82df004a009c60581530ee6166c150870f18ea3acc2ec83e712d1009600d8047124e012c4d4851b005e26c40038017009a00dc48a401b807626d40038017124e012c01789b11352006c026891501f24294012401b800e005c01d89b50096254c16e801b005e022449389a9042226c40138c0b0ee60d8c37c821f12d237b405089788077001c00b8927009600bc4d889a90422146c319804f004e1dcc37c803b0089013e003804b124e26a4376851b005e26c400b804d122a03e434a8037008603cc06a8606806f00ec01b404d81ee1bb428d8c73009a004e023803b0025013611b82350efe127c04b404b805e26c403189b50a36088c493804b008e01c44a9859b0b66021c033404b8d26146c079856900e100fe01f8914809303dc01a80f8805f00bc4b485f70d92)) (q (ReplayFast.packedGroup 3 0x2400840018616000c4e58055045208740068017003a000400581c90006272c02a8229001a005c03689c5003e127c256802303de00c200fc0031396274401e813d03ee13c43768030803b0c2c00189cb07ba13241b3400b800e0622004cc7f000e002c00f80088017009c00e806a8013180400e800b06ea11dc03280090d12340a00ec0290042009c001800b003a10e2014c0fd023200840058ed8804f002c0108f1c803b133c00e4021804e062c01040278da618142fb80d4804301fc03d8041098e002c00380208017105c005800d0069002e014811f06ea251c02e800a802b34c426684d30021001600a8004804b) (q (ReplayFast.packedGroup 2 0x6000800303160044004800480030004007400580023ee2001c0050003001c00081a300310006000800b004a000c4ed8055043a08a4036800d03de135402b8022801b0724008400b801a002c035400d8d6a1714005801280030004006830b002e002e0f0801a8003003418580170006272c00089c303ca) (ReplayFast.packedGroup 0 0xa8003000a074c0004005800200440f081c70005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33504 : (runProg 6 (evenMask 217) (s33504,get4 s33504 0) p33504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h87 h91 h94 h96 h99 h100 h109 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s33504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1972 u110 110),(R Z5787 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2815 126),Z6890,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,(R Z4310 u127 127),Z270,Z270⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨Z2189,Z5976,Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z7259,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,(R Z4730 u127 127),Z461,Z461⟩,⟨(R u28 Z1346 28),(R Z5417 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2407,Z6308,Z2407,Z2407⟩,⟨Z3351,Z7685,Z3351,Z3351⟩⟩,⟨⟨(R Z598 u92 92),Z4870,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1755,(R Z5564 u109 109),Z1755,Z1755⟩,⟨Z2632,Z6684,Z2632,Z2632⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),Z5038,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2012 71),(R Z5819 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z6957,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z314 7),Z4535,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),Z5333,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z6060,Z2243,Z2243⟩,⟨(R u57 Z3022 57),Z7292,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R Z4776 u109 109),Z486,Z486⟩,⟨Z1485,(R (R Z5465 u91 91) u109 109),Z1485,Z1485⟩,⟨(R u46 Z2458 46),Z6416,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3412,(R Z7830 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4887,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1859 100),(R Z5725 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2671,Z6749,Z2671,Z2671⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),Z5201,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z2062 100),Z5838,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7050,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4603,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),Z5377,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2275,Z6152,Z2275,Z2275⟩,⟨(R Z3119 u92 92),Z7510,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4802 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1642 96),(R (R Z5485 u91 91) u109 109),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2507,Z6488,Z2507,Z2507⟩,Z3471⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4937 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1885,Z5744,Z1885,Z1885⟩,⟨(R u100 Z2706 100),(R Z6786 u99 99),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4210,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1025,Z5264,Z1025,Z1025⟩,⟨(R u121 Z2112 121),Z5863,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2927,Z7200,Z2927,Z2927⟩⟩,⟨⟨(R u1 Z398 1),(R Z4670 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5397,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2304 46),Z6236,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7624,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4851 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1706 u99 99),(R (R Z5502 u91 91) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6604 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3545⟩,⟨⟨(R Z783 u32 32),(R Z4963 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u46 Z1926 46),(R (R Z5767 u109 109) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2757,Z6824,Z2757,Z2757⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z5018,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z5791 u109 109),Z1977,Z1977⟩,⟨Z2825,Z6895,Z2825,Z2825⟩⟩,⟨⟨Z289,(R (R Z4338 u91 91) u109 109),Z289,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5316 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2207,(R Z6004 u99 99),Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7263,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,Z4741,Z472,Z472⟩,⟨(R u28 Z1397 28),(R Z5424 u91 91),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2425,Z6332,Z2425,Z2425⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩,⟨⟨Z606,Z4874,Z606,Z606⟩,⟨Z1763,Z5578,Z1763,Z1763⟩,⟨Z2646,Z6704,Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z906 84),Z5042,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2023 71),(R Z5826 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6988,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5364,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,Z6084,Z2249,Z2249⟩,⟨(R u57 Z3033 57),Z7392,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,Z4788,Z490,Z490⟩,⟨(R Z1497 u94 94),(R Z5469 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z6436,Z2472,Z2472⟩,⟨Z3425,Z7840,Z3425,Z3425⟩⟩,⟨⟨Z657,Z4892,Z657,Z657⟩,⟨(R u100 Z1863 100),(R Z5729 u109 109),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6755,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1003 84),(R (R Z5214 u91 91) u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2070,Z5844,Z2070,Z2070⟩,⟨Z2908,(R Z7155 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z363 71),(R Z4622 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R Z5381 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2280,Z6174,Z2280,Z2280⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7562,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z547,(R Z4806 u91 91),Z547,Z547⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5489 u91 91),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3489⟩,⟨⟨(R u7 Z714 7),Z4945,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1898,Z5754,Z1898,Z1898⟩,⟨(R u84 Z2710 84),Z6791,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3780⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4254 u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1046,Z5268,Z1046,Z1046⟩,⟨(R u121 Z2125 121),(R Z5867 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z7219,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4686,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6252,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3304 126),Z7631,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z568,Z4857,Z568,Z568⟩,⟨(R Z1735 u36 36),(R (R Z5507 u91 91) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2599,(R Z6636 u99 99),Z2599,Z2599⟩,Z3550⟩,⟨⟨Z799,Z4972,Z799,Z799⟩,⟨(R u46 Z1933 46),Z5771,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2766,(R Z6866 u99 99),Z2766,Z2766⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5030 u109 109),Z864,Z864⟩,⟨(R u7 Z1987 7),(R (R Z5795 u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6899,Z2834,Z2834⟩⟩,⟨⟨(R Z295 u69 69),(R Z4354 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1105,(R Z5321 u91 91),Z1105,Z1105⟩,⟨Z2228,Z6028,Z2228,Z2228⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7275 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z478,Z4747,Z478,Z478⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5454 u91 91),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6368,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z4879 u109 109),Z621,Z621⟩,⟨(R Z1788 u36 36),(R Z5585 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2661,Z6718,Z2661,Z2661⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5049,Z935,Z935⟩,⟨(R Z2052 u36 36),(R Z5830 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7031,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z334,Z4578,Z334,Z334⟩,⟨(R u7 Z1145 7),Z5368,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,Z6108,Z2258,Z2258⟩,⟨(R u121 Z3058 121),Z7421,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z500,Z4792,Z500,Z500⟩,⟨Z1568,(R (R Z5473 u91 91) u109 109),Z1568,Z1568⟩,⟨Z2487,Z6452,Z2487,Z2487⟩,⟨Z3437,Z7850,Z3437,Z3437⟩⟩,⟨⟨Z679,Z4899,Z679,Z679⟩,⟨(R u100 (R Z1867 u99 99) 100),Z5733,(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R u100 Z2695 100),Z6760,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5220 u91 91),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z2074 100),Z5848,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2913,Z7183,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z367 71),(R Z4638 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R Z5389 u127 127),Z1224,Z1224⟩,⟨Z2284,Z6192,Z2284,Z2284⟩,⟨(R u126 Z3200 126),(R Z7598 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4810 u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1663 1),(R (R Z5493 u91 91) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6572,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R Z4951 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1918 u109 109),Z5759,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2735,(R Z6799 u99 99),Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4282 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R Z5277 u109 109),Z1067,Z1067⟩,⟨(R u46 Z2147 46),(R Z5872 u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2949 121),Z7224,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4698,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),Z5406,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6272,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3319,(R Z7668 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z581,Z4862,Z581,Z581⟩,⟨Z1743,Z5544,Z1743,Z1743⟩,⟨Z2610,(R Z6652 u99 99),Z2610,Z2610⟩,Z3566⟩,⟨⟨(R u96 Z804 96),(R Z5004 u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1953,Z5776,Z1953,Z1953⟩,⟨Z2771,Z6881,Z2771,Z2771⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R Z5034 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),Z5814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6908,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z305 7),Z4402,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,(R Z5325 u91 91),Z1121,Z1121⟩,⟨(R Z2239 u99 99),Z6044,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3018,Z7288,Z3018,Z3018⟩⟩,⟨⟨Z482,(R Z4769 u91 91),Z482,Z482⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5459 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6392,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3385,(R Z7822 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4883,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1855 100),Z5714,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2665 u99 99),Z6734,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R Z5055 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2057 100),(R (R Z5834 u109 109) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2888,Z7044,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),Z4594,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5373,Z1182,Z1182⟩,⟨Z2271,Z6128,Z2271,Z2271⟩,⟨(R u28 Z3091 28),Z7484,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z517,Z4796,Z517,Z517⟩,⟨(R Z1578 u32 32),(R (R Z5481 u91 91) u109 109),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2502 u110 110),Z6472,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3446⟩,⟨⟨(R Z699 u94 94),Z4926,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,(R Z5737 u127 127),Z1871,Z1871⟩,⟨(R u100 Z2700 100),Z6779,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4110,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5260 u109 109),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2083,(R Z5852 u127 127),Z2083,Z2083⟩,⟨Z2921,(R Z7195 u99 99),Z2921,Z2921⟩⟩,⟨⟨Z386,Z4654,Z386,Z386⟩,⟨(R u96 Z1228 96),(R Z5393 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2291,Z6216,Z2291,Z2291⟩,⟨Z3231,Z7609,Z3231,Z3231⟩⟩,⟨⟨Z557,(R Z4818 u109 109),Z557,Z557⟩,⟨(R u65 Z1694 65),(R Z5497 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6588,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3519⟩,⟨⟨Z771,(R Z4959 u91 91),Z771,Z771⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5763 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6811 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨Z264,Z4295,Z264,Z264⟩,⟨(R Z1074 u69 69),(R Z5285 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2185 u110 110),Z5964,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2953 121),(R Z7231 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,(R Z4706 u127 127),Z452,Z452⟩,⟨(R (R Z1337 u92 92) u94 94),Z5412,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6288,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3327,Z7681,Z3327,Z3327⟩⟩,⟨⟨(R Z593 u92 92),Z4866,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1751 100),(R Z5559 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,Z6668,Z2619,Z2619⟩,Z3589⟩,⟨⟨(R u1 Z817 1),Z5009,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,Z5783,Z1963,Z1963⟩,⟨(R u126 Z2807 126),Z6886,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1974 u110 110),(R Z5788 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2816 126),Z6892,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z271,(R Z4326 u91 91),Z271,Z271⟩,⟨Z1082,(R Z5309 u127 127),Z1082,Z1082⟩,⟨Z2194,Z5980,Z2194,Z2194⟩,⟨(R u121 Z2958 121),Z7260,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z467,Z4735,Z467,Z467⟩,⟨(R u28 Z1347 28),(R Z5420 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2408,Z6316,Z2408,Z2408⟩,⟨Z3352,Z7710,Z3352,Z3352⟩⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨Z1756,(R (R Z5565 u109 109) u127 127),Z1756,Z1756⟩,⟨Z2634,Z6688,Z2634,Z2634⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5039,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2013 71),(R Z5820 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2857,Z6978,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z315 7),Z4546,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z5336,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,Z6068,Z2245,Z2245⟩,⟨(R u57 Z3029 57),Z7305,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z487,Z4777,Z487,Z487⟩,⟨Z1487,(R Z5466 u91 91),Z1487,Z1487⟩,⟨Z2459,(R Z6424 u99 99),Z2459,Z2459⟩,⟨Z3413,(R Z7831 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z4888 u127 127),Z652,Z652⟩,⟨(R u100 Z1860 100),(R Z5726 u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2677,Z6750,Z2677,Z2677⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4046 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),Z5206,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z2067 100),Z5840,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7080,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4610,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5378,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2276 100),Z6160,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3120 u92 92),Z7518,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4803 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1652 96),(R (R Z5486 u91 91) u109 109),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 Z2509 57),Z6492,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),Z4941,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1888,Z5745,Z1888,Z1888⟩,⟨(R u84 Z2707 84),Z6788,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4226,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1032,Z5265,Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z5864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2928,Z7202,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z415 65),Z4674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5398,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨(R u126 Z3301 126),Z7627,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z564,Z4852,Z564,Z564⟩,⟨Z1712,(R Z5503 u91 91),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z6612,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3546⟩,⟨⟨(R u96 Z796 96),(R Z4964 u91 91),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1928,Z5768,Z1928,Z1928⟩,⟨Z2758,Z6854,Z2758,Z2758⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z5792 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z6896,Z2826,Z2826⟩⟩,⟨⟨Z291,(R Z4342 u91 91),Z291,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5317 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨(R u121 Z2962 121),Z7264,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4743 u109 109),Z473,Z473⟩,⟨(R u28 Z1398 28),(R Z5426 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2426,Z6340,Z2426,Z2426⟩,⟨Z3359,Z7729,Z3359,Z3359⟩⟩,⟨⟨Z609,(R Z4875 u127 127),Z609,Z609⟩,⟨Z1779,(R Z5580 u127 127),Z1779,Z1779⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R Z3990 u91 91),Z35,Z35⟩,⟨Z910,Z5044,Z910,Z910⟩,⟨(R Z2024 u99 99),(R (R Z5827 u109 109) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2874 u87 87),Z6990,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 Z322 71),Z4566,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5365 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,Z6092,Z2252,Z2252⟩,⟨(R u57 Z3034 57),Z7393,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,Z4789,Z491,Z491⟩,⟨(R Z1498 u94 94),(R Z5470 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2479 u64 64),Z6440,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3427,Z7841,Z3427,Z3427⟩⟩,⟨⟨(R u46 Z661 46),Z4894,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u100 Z1864 100),(R Z5730 u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6756,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),(R Z5215 u91 91),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2071,Z5845,Z2071,Z2071⟩,⟨Z2909,Z7167,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z364 71),(R Z4630 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),(R Z5382 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2281,Z6176,Z2281,Z2281⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7563,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z548,(R Z4807 u91 91),Z548,Z548⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5490 u91 91),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u121 Z2538 121),Z6516,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),Z4946,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1900,Z5755,Z1900,Z1900⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6792,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,Z3783⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4270,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1047,(R Z5269 u109 109),Z1047,Z1047⟩,⟨(R Z2131 u109 109),(R Z5868 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2945 57),(R Z7220 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4690 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5402 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6260,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7639,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z573,Z4859,Z573,Z573⟩,⟨(R u100 Z1739 100),(R Z5534 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2605,(R Z6640 u99 99),Z2605,Z2605⟩,Z3551⟩,⟨⟨(R u96 Z800 96),Z4975,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u46 Z1935 46),Z5772,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2767,(R Z6868 u99 99),Z2767,Z2767⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5031 u109 109),Z882,Z882⟩,⟨(R u7 Z1990 7),Z5799,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6900,Z2836,Z2836⟩⟩,⟨⟨(R Z296 u69 69),(R Z4358 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1108,(R Z5322 u91 91),Z1108,Z1108⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7277 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z479,Z4748,Z479,Z479⟩,⟨Z1447,(R (R Z5456 u91 91) u109 109),Z1447,Z1447⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6376 u99 99),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3380,Z7794,Z3380,Z3380⟩⟩,⟨⟨Z623,(R Z4880 u109 109),Z623,Z623⟩,⟨(R Z1789 u36 36),(R Z5709 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2662 u99 99),Z6727,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5051,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2053 u36 36),(R (R Z5831 u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2878,Z7032,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,Z6112,Z2261,Z2261⟩,⟨(R (R Z3069 u91 91) u127 127),Z7429,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z503,Z4793,Z503,Z503⟩,⟨Z1569,(R Z5474 u91 91),Z1569,Z1569⟩,⟨Z2489,Z6460,Z2489,Z2489⟩,⟨Z3441,Z7852,Z3441,Z3441⟩⟩,⟨⟨Z680,(R Z4900 u127 127),Z680,Z680⟩,⟨(R u100 (R Z1868 u99 99) 100),Z5734,(R u100 (R Z1868 u99 99) 100),(R u100 (R Z1868 u99 99) 100)⟩,⟨(R u84 Z2696 84),Z6761,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),Z5231,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2075 100),(R Z5849 u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2914,Z7188,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z368 71),(R Z4642 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5390 u109 109),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u100 Z2285 100),Z6200,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3201 126),Z7601,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z553,(R Z4811 u91 91),Z553,Z553⟩,⟨(R u1 Z1666 1),(R Z5494 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6576 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z4955 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5760 u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6806,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4286,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5278,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u46 Z2154 46),Z5956,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2950 121),Z7225,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4699,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5408,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6276,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3321,Z7678,Z3321,Z3321⟩⟩,⟨⟨Z583,Z4863,Z583,Z583⟩,⟨Z1746,Z5548,Z1746,Z1746⟩,⟨Z2611,Z6656,Z2611,Z2611⟩,Z3568⟩,⟨⟨(R Z806 u79 79),Z5005,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1954,Z5779,Z1954,Z1954⟩,⟨(R u126 Z2800 126),Z6883,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R (R Z5035 u109 109) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1996 7),(R Z5815 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,(R Z6910 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),Z4414,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R (R Z5326 u91 91) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2240 u99 99),Z6048,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z3019 57),Z7289,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z483,Z4773,Z483,Z483⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5461 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z6400,Z2454,Z2454⟩,⟨Z3386,(R Z7823 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4884,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1856 100),Z5715,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2666,Z6735,Z2666,Z2666⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z5193 u91 91),Z943,Z943⟩,⟨Z2058,(R Z5835 u109 109),Z2058,Z2058⟩,⟨Z2897,(R Z7046 u99 99),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),Z4595,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R Z5374 u109 109),Z1198,Z1198⟩,⟨Z2272,Z6136,Z2272,Z2272⟩,⟨(R (R Z3092 u58 58) u64 64),Z7485,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4797,Z519,Z519⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R Z5482 u91 91) u109 109),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R Z2503 u110 110),Z6476,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3447⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4929 u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6780,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5261,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2086 57),Z5855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2924,Z7197,Z2924,Z2924⟩⟩,⟨⟨Z387,Z4655,Z387,Z387⟩,⟨Z1235,(R Z5394 u109 109),Z1235,Z1235⟩,⟨(R u46 Z2296 46),Z6224,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7615 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),Z4822,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1695 65),(R Z5499 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6592,Z2556,Z2556⟩,Z3528⟩,⟨⟨Z773,(R Z4960 u91 91),Z773,Z773⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5764 u109 109),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2749,Z6813,Z2749,Z2749⟩,Z3803⟩⟩,⟨⟨⟨Z267,Z4298,Z267,Z267⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5289 u109 109),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2186,Z5968,Z2186,Z2186⟩,⟨(R u121 Z2954 121),Z7233,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z453,(R Z4707 u127 127),Z453,Z453⟩,⟨(R Z1339 u94 94),Z5413,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3328,Z7682,Z3328,Z3328⟩⟩,⟨⟨(R Z595 u92 92),(R Z4867 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1752 100),(R Z5560 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2620,Z6672,Z2620,Z2620⟩,Z3591⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1966,Z5784,Z1966,Z1966⟩,⟨(R u126 Z2809 126),Z6887,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u110 110),(R Z5789 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2818 126),Z6893,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4330 u91 91),Z287,Z287⟩,⟨Z1088,(R Z5312 u127 127),Z1088,Z1088⟩,⟨Z2198,Z5984,Z2198,Z2198⟩,⟨(R u121 Z2959 121),Z7261,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,(R Z4736 u91 91),Z469,Z469⟩,⟨(R u28 Z1349 28),(R Z5422 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2413,(R Z6324 u99 99),Z2413,Z2413⟩,⟨Z3353,(R Z7714 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z602,Z4872,Z602,Z602⟩,⟨Z1757,Z5569,Z1757,Z1757⟩,⟨Z2635,Z6692,Z2635,Z2635⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5040,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2018 71),(R Z5821 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,Z6980,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),Z4554,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5338,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,(R Z6076 u99 99),Z2246,Z2246⟩,⟨(R u57 Z3030 57),Z7375,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z488,Z4780,Z488,Z488⟩,⟨(R Z1495 u94 94),(R Z5467 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2463,Z6428,Z2463,Z2463⟩,⟨Z3422,(R Z7832 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z653,Z4889,Z653,Z653⟩,⟨(R u100 Z1861 100),(R Z5727 u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6751,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),(R Z5211 u91 91),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z2068 100),Z5841,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2905,Z7113,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z361 71),Z4614,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5379,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u100 Z2277 100),Z6168,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3121 u92 92),Z7520,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4804 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u57 Z2512 57),Z6500,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3473⟩,⟨⟨(R u7 Z710 7),Z4942,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6789,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4235,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R u121 Z2119 121),(R Z5865 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2929,Z7206,Z2929,Z2929⟩⟩,⟨⟨(R u65 Z418 65),Z4675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5399,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u61 61),Z6244,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),Z7628,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4855,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1729,(R Z5504 u91 91),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6628,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3547⟩,⟨⟨Z797,Z4969,Z797,Z797⟩,⟨(R u46 Z1929 46),Z5769,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2761,Z6861,Z2761,Z2761⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z5022,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R Z5793 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z6897,Z2827,Z2827⟩⟩,⟨⟨Z293,(R Z4346 u91 91),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5319 u91 91) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2216,Z6012,Z2216,Z2216⟩,⟨(R u121 Z2963 121),Z7268,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4744,Z476,Z476⟩,⟨(R u28 Z1404 28),(R Z5427 u91 91),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2427,Z6348,Z2427,Z2427⟩,⟨Z3372,Z7732,Z3372,Z3372⟩⟩,⟨⟨Z615,(R Z4876 u109 109),Z615,Z615⟩,⟨Z1782,Z5581,Z1782,Z1782⟩,⟨Z2657,Z6712,Z2657,Z2657⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,Z5045,Z915,Z915⟩,⟨Z2030,(R Z5828 u109 109),Z2030,Z2030⟩,⟨(R (R Z2875 u87 87) u127 127),Z7014,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4570,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z6100,Z2254,Z2254⟩,⟨(R u121 Z3046 121),Z7395,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z492,Z4790,Z492,Z492⟩,⟨Z1553,(R Z5471 u91 91),Z1553,Z1553⟩,⟨Z2485,Z6444,Z2485,Z2485⟩,⟨Z3428,Z7846,Z3428,Z3428⟩⟩,⟨⟨Z663,Z4895,Z663,Z663⟩,⟨(R u100 (R Z1865 u99 99) 100),(R (R Z5731 u109 109) u127 127),(R u100 (R Z1865 u99 99) 100),(R u100 (R Z1865 u99 99) 100)⟩,⟨Z2693,(R Z6757 u99 99),Z2693,Z2693⟩,Z3716⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,⟨(R u84 Z1008 84),(R Z5218 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2072,(R Z5846 u127 127),Z2072,Z2072⟩,⟨Z2910,Z7180,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z365 71),(R Z4631 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),Z5383,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2282 100),Z6184,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3195 126),Z7573,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4808 u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5491 u91 91),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u121 Z2541 121),Z6524,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),Z4949,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1903,Z5757,Z1903,Z1903⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6793,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3784⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4274,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1049,Z5270,Z1049,Z1049⟩,⟨Z2136,Z5869,Z2136,Z2136⟩,⟨(R u57 Z2946 57),Z7222,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4694,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6264,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7641,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z577,(R Z4860 u109 109),Z577,Z577⟩,⟨(R u100 Z1740 100),Z5538,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2607,(R Z6644 u99 99),Z2607,Z2607⟩,Z3563⟩,⟨⟨(R u96 Z801 96),Z4976,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1937,(R Z5773 u127 127),Z1937,Z1937⟩,⟨Z2769,Z6875,Z2769,Z2769⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R Z5032 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1992 7),Z5800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6902,Z2842,Z2842⟩⟩,⟨⟨(R Z298 u69 69),(R Z4362 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,(R Z5323 u91 91),Z1114,Z1114⟩,⟨(R Z2236 u99 99),Z6032,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7284,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z480,Z4749,Z480,Z480⟩,⟨Z1461,(R Z5457 u91 91),Z1461,Z1461⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6380,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3382,Z7812,Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z4881 u109 109),Z625,Z625⟩,⟨(R Z1790 u36 36),Z5710,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2663 u99 99),Z6731,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4018 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5052,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2054,(R Z5832 u109 109),Z2054,Z2054⟩,⟨Z2884,Z7038,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z337 7),(R Z4586 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5371,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z6120,Z2269,Z2269⟩,⟨Z3071,Z7459,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4794,Z514,Z514⟩,⟨(R Z1574 u32 32),(R Z5479 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2498,Z6464,Z2498,Z2498⟩,Z3443⟩,⟨⟨Z683,Z4901,Z683,Z683⟩,⟨(R u100 (R Z1869 u99 99) 100),Z5735,(R u100 (R Z1869 u99 99) 100),(R u100 (R Z1869 u99 99) 100)⟩,⟨(R u100 Z2698 100),Z6762,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5258,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2076,Z5850,Z2076,Z2076⟩,⟨Z2916,Z7189,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4646 u109 109) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5391 u109 109),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u100 Z2286 100),(R Z6208 u99 99),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3204 126),Z7602,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4812 u91 91) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1672 1),(R Z5495 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R Z4956 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1920 u69 69),(R Z5761 u109 109),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6809,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4290,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5283,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2177,Z5960,Z2177,Z2177⟩,⟨(R u121 Z2951 121),Z7226,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4702,Z436,Z436⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6280,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3322,Z7679,Z3322,Z3322⟩⟩,⟨⟨Z585,Z4864,Z585,Z585⟩,⟨(R u100 Z1749 100),(R Z5551 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2612,Z6660,Z2612,Z2612⟩,Z3570⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨Z1957,Z5780,Z1957,Z1957⟩,⟨(R u126 Z2803 126),Z6884,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z5036,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),(R Z5817 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6913,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),(R Z4522 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1124 u94 94),Z5330,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2241 u99 99),Z6052,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z3020 57),Z7290,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,Z4774,Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5462 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),Z6404,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3388,(R Z7824 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4885,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1857 100),(R Z5717 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2667,Z6743,Z2667,Z2667⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5197,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2059,(R (R Z5836 u109 109) u127 127),Z2059,Z2059⟩,⟨(R (R Z2899 u54 54) u64 64),Z7048,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4598,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5375,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2273 100),(R Z6144 u99 99),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3114,Z7492,Z3114,Z3114⟩⟩,⟨⟨Z523,(R Z4798 u127 127),Z523,Z523⟩,⟨(R u96 Z1640 96),(R (R Z5483 u91 91) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2504 u110 110),Z6480,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3449⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4930,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1876,Z5740,Z1876,Z1876⟩,⟨(R u100 Z2704 100),Z6781,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4190,Z141,Z141⟩,⟨(R (R u84 Z1022 84) u92 92),Z5262,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2089 57),(R Z5859 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2925,Z7198,Z2925,Z2925⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5395 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2297 46),Z6228,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7616 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z560 28),Z4824,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1703 65),(R Z5500 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6596,Z2560,Z2560⟩,Z3531⟩,⟨⟨(R Z779 u32 32),(R Z4961 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1924,(R Z5765 u109 109),Z1924,Z1924⟩,⟨Z2752,Z6815,Z2752,Z2752⟩,Z3805⟩⟩,⟨⟨⟨Z268,Z4302,Z268,Z268⟩,⟨Z1076,(R Z5290 u109 109),Z1076,Z1076⟩,⟨(R Z2187 u110 110),Z5970,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2955 121),Z7257,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4722,Z456,Z456⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5414 u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2402,Z6300,Z2402,Z2402⟩,⟨Z3335,Z7683,Z3335,Z3335⟩⟩,⟨⟨(R Z596 u92 92),(R Z4868 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1753 100),(R Z5561 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2623,Z6676,Z2623,Z2623⟩,Z3594⟩,⟨⟨(R u65 Z840 65),(R Z5011 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,(R Z5785 u127 127),Z1969,Z1969⟩,⟨(R u126 Z2812 126),Z6888,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5017,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1976 u110 110),(R Z5790 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2821,(R Z6894 u99 99),Z2821,Z2821⟩⟩,⟨⟨Z288,(R Z4334 u91 91),Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5313 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨(R u121 Z2960 121),Z7262,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,Z4740,Z470,Z470⟩,⟨Z1358,(R (R Z5423 u91 91) u109 109),Z1358,Z1358⟩,⟨Z2423,Z6328,Z2423,Z2423⟩,⟨Z3355,Z7727,Z3355,Z3355⟩⟩,⟨⟨Z603,Z4873,Z603,Z603⟩,⟨Z1758,Z5577,Z1758,Z1758⟩,⟨Z2637,Z6700,Z2637,Z2637⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3982,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z5041 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2019 71),(R (R Z5822 u109 109) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u127 127),Z6987,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4558 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5363,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z6080,Z2248,Z2248⟩,⟨(R u57 Z3031 57),Z7387,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z489,Z4782,Z489,Z489⟩,⟨(R Z1496 u94 94),(R Z5468 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2465 46),Z6432,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3424,Z7837,Z3424,Z3424⟩⟩,⟨⟨Z654,Z4891,Z654,Z654⟩,⟨(R u100 Z1862 100),(R Z5728 u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6753,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R Z5212 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z2069 100),Z5843,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2907,Z7143,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z362 71),(R Z4618 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5380,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u100 Z2279 100),Z6172,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3123 u92 92),Z7561,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z546,(R (R Z4805 u91 91) u109 109),Z546,Z546⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5488 u91 91),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u57 Z2518 57),(R Z6508 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z4944 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1897,(R Z5753 u109 109),Z1897,Z1897⟩,⟨(R u100 Z2709 100),Z6790,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4246,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1044,(R Z5267 u127 127),Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z5866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2930,Z7215,Z2930,Z2930⟩⟩,⟨⟨(R u65 Z421 65),Z4682,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5400,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6248,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7630,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4856,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1734 u36 36),(R (R Z5505 u91 91) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6632 u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3548⟩,⟨⟨(R u96 Z798 96),(R Z4971 u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1931,Z5770,Z1931,Z1931⟩,⟨Z2764,(R Z6865 u99 99),Z2764,Z2764⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5029 u109 109),Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z5794 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z6898,Z2830,Z2830⟩⟩,⟨⟨(R Z294 u69 69),(R Z4350 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1103,(R Z5320 u91 91),Z1103,Z1103⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨(R u121 Z2964 121),(R Z7274 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z477,Z4745,Z477,Z477⟩,⟨(R u28 Z1410 28),(R Z5428 u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2432,Z6352,Z2432,Z2432⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z4877 u109 109),Z620,Z620⟩,⟨(R Z1787 u36 36),(R Z5583 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2660 u99 99),Z6713,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨Z2044,(R Z5829 u109 109),Z2044,Z2044⟩,⟨(R (R Z2876 u87 87) u127 127),Z7015,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z4571,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z1143 7),Z5367,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,Z6104,Z2255,Z2255⟩,⟨(R u121 Z3047 121),Z7396,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z499,(R Z4791 u109 109),Z499,Z499⟩,⟨Z1566,(R (R Z5472 u91 91) u127 127),Z1566,Z1566⟩,⟨Z2486,Z6448,Z2486,Z2486⟩,⟨Z3430,Z7849,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z667 46),Z4896,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u100 (R Z1866 u99 99) 100),Z5732,(R u100 (R Z1866 u99 99) 100),(R u100 (R Z1866 u99 99) 100)⟩,⟨Z2694,Z6759,Z2694,Z2694⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4090 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),(R Z5219 u91 91),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z2073 100),Z5847,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2911,(R Z7181 u99 99),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z366 71),(R Z4634 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1223 96),Z5388,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z2283 100),Z6188,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3197 126),Z7584,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z551,(R Z4809 u91 91),Z551,Z551⟩,⟨Z1659,(R Z5492 u91 91),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6532,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),Z4950,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1909,Z5758,Z1909,Z1909⟩,⟨Z2719,Z6798,Z2719,Z2719⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,Z5274,Z1058,Z1058⟩,⟨(R u46 Z2141 46),(R Z5871 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7223,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4695,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5405,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6268 u99 99),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3318,Z7662,Z3318,Z3318⟩⟩,⟨⟨Z579,Z4861,Z579,Z579⟩,⟨(R u100 Z1741 100),(R Z5543 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2608,(R Z6648 u99 99),Z2608,Z2608⟩,Z3564⟩,⟨⟨(R u96 Z803 96),Z5002,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1951,Z5774,Z1951,Z1951⟩,⟨Z2770,Z6878,Z2770,Z2770⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R Z5033 u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5810 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6904,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4366 u91 91) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5324 u91 91),Z1118,Z1118⟩,⟨(R Z2237 u99 99),Z6040,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7287,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z481,(R Z4750 u127 127),Z481,Z481⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5458 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6384,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3384,Z7815,Z3384,Z3384⟩⟩,⟨⟨Z631,(R (R Z4882 u109 109) u127 127),Z631,Z631⟩,⟨Z1791,Z5711,Z1791,Z1791⟩,⟨(R Z2664 u99 99),Z6733,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4022,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z5054,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2055 u36 36),(R Z5833 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2885,Z7040,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z338 7),(R Z4590 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5372 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2270 100),Z6124,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u28 Z3081 28),Z7466,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z515,Z4795,Z515,Z515⟩,⟨(R Z1577 u32 32),(R (R Z5480 u91 91) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2501 u110 110),(R Z6468 u99 99),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3445⟩,⟨⟨Z689,(R Z4903 u127 127),Z689,Z689⟩,⟨(R u100 Z1870 100),Z5736,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u84 Z2699 84),Z6763,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5259,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2080,(R Z5851 u127 127),Z2080,Z2080⟩,⟨Z2920,Z7194,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z370 71),Z4650,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),(R Z5392 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2288 100),Z6212,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7603,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4816,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1692 65),(R Z5496 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6584,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3517⟩,⟨⟨Z758,(R (R Z4958 u91 91) u109 109),Z758,Z758⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5762 u109 109),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6810,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3800⟩⟩,⟨⟨⟨Z247,Z4294,Z247,Z247⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5284 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2183 u110 110),Z5962,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2952 121),Z7230,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4703,Z440,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z5410,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6284,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3326,Z7680,Z3326,Z3326⟩⟩,⟨⟨Z590,Z4865,Z590,Z590⟩,⟨(R u100 Z1750 100),(R Z5558 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,Z3581⟩,⟨⟨(R u1 Z814 1),Z5008,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1962,(R Z5782 u127 127),Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z6885,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z5037,Z899,Z899⟩,⟨(R u71 Z2007 71),(R Z5818 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z6955,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z312 7),Z4530,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1126 u94 94),(R Z5332 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨(R u57 Z3021 57),Z7291,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,Z4775,Z485,Z485⟩,⟨Z1484,(R Z5464 u91 91),Z1484,Z1484⟩,⟨(R u46 Z2456 46),Z6408,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3390,(R Z7827 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4886,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1858 100),Z5718,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2668,Z6744,Z2668,Z2668⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5198,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u100 Z2061 100),(R (R Z5837 u109 109) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7049,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4602,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z5376,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2274,Z6148,Z2274,Z2274⟩,⟨Z3118,Z7508,Z3118,Z3118⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4799 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1641 96),(R (R Z5484 u91 91) u109 109),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2506 u110 110),Z6484,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3469⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4934,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u84 Z2705 84),Z6785,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4194 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z5862 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2926,Z7199,Z2926,Z2926⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5396 u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2299 46),Z6232,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7623,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z562 28),Z4850,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1704 65),(R Z5501 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6600,Z2576,Z2576⟩,Z3534⟩,⟨⟨Z780,(R Z4962 u91 91),Z780,Z780⟩,⟨Z1925,(R Z5766 u109 109),Z1925,Z1925⟩,⟨Z2755,Z6817,Z2755,Z2755⟩,Z3806⟩⟩,⟨⟨⟨Z269,Z4306,Z269,Z269⟩,⟨Z1077,(R (R Z5291 u109 109) u127 127),Z1077,Z1077⟩,⟨(R Z2188 u110 110),Z5972,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2956 121),(R Z7258 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4726 u127 127),Z459,Z459⟩,⟨(R u28 Z1343 28),Z5415,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2404,Z6304,Z2404,Z2404⟩,⟨Z3337,Z7684,Z3337,Z3337⟩⟩,⟨⟨(R Z597 u92 92),Z4869,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1754 100),(R Z5562 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2629,Z6680,Z2629,Z2629⟩,Z3596⟩,⟨⟨(R u65 Z843 65),(R Z5013 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u110 110),Z5786,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2813 126),Z6889,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33504 ok33504)
