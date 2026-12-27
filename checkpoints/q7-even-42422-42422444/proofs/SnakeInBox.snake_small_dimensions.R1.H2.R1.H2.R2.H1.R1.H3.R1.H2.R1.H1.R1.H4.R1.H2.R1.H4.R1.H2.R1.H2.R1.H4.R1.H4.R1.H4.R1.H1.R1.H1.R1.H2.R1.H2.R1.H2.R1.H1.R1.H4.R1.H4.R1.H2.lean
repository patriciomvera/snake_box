import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s36069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 900814488306286616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 8486511185782886891584) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 7231871355800711905300) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1053936877918584872) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 7674737332057157451802) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422724115) (lf 136348502523928) (lf 3422724115) (lf 3422724115)) (node (lf 12349489300) (lf 8265006130714777223212) (lf 12349489300) (lf 12349489300)) (node (lf 52232641470535) (lf 6493920521460625080328) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 1071965575314260038) (lf 8121147447) (lf 8121147447))) (node (node (lf 253979) (lf 900825487650652224) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8855446061760190873654) (lf 4362575917) (lf 4362575917)) (node (lf 12913148743045081579550) (lf 5534689831825006821388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162391))) (node (node (node (lf 1204359) (lf 3375437) (lf 1204359) (lf 1204359)) (node (lf 1333091880732491784) (lf 963872580610506776) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8486466157489772093574) (lf 8634040106774604464200) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175112393) (lf 8781587009179482718228) (lf 16175112393) (lf 16175112393))) (node (node (lf 368653) (lf 3408249) (lf 368653) (lf 368653)) (node (lf 16040583343) (lf 1116994970222805032) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 16175194287) (lf 7674737337554715590692) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 128652189450280) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8486511174787770613804) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 6051225685288554807304) (lf 16577650839) (lf 16577650839)) (lf 206716307161204)) (node (node (lf 794655) (lf 1035937872303685643) (lf 794655) (lf 794655)) (node (lf 105015911309471) (lf 9150449853951027707962) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321437) (lf 828744804203675660) (lf 15101321437) (lf 15101321437)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1008916274136809496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 8634112164368642523208) (lf 14027399367) (lf 14027399367)) (node (lf 109412288167125515646877738) (lf 7674593214670058078230) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302673) (lf 9059893259) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 1117010363385823272) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353681) (lf 936831194120192022) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194289) (lf 7231979452087373643814) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985488019) (lf 837769595577647158) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 8412553067204515938358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950537) (lf 8191102041038283653128) (lf 16711950537) (lf 16711950537)) (lf 16040845503)) (node (node (lf 3422871587) (lf 1035947767908483083) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 8634058113476532584506) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (lf 3244331))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1053965465221333016) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 9150611998930776129622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 893035) (lf 7674728322658879438870) (lf 893035) (lf 893035))) (node (node (lf 3288473613) (lf 109960491499544) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 7084369473998944649260) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 999906877670932548) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 855785096081817648) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 900822184887795719) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 8486403093894271664182) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 1071957875511640072) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 55528357404677) (lf 1117018061242564708) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 8043681241621995257920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365639) (lf 5682272796012252938260) (lf 61029808365639) (lf 61029808365639)) (lf 3522871)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1053936877918584856) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 8486529200181396406336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 7305703368091958116372) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 109960357789828) (lf 3457393) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 864791188308672552) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 7305658340891777351716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570224147) (lf 100064886702120) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 7305577260705321746440) (lf 65426780905495) (lf 65426780905495)) (node (lf 2040055) (lf 8191237178713918963774) (lf 2040055) (lf 2040055))) (node (node (lf 2080595991) (lf 1008911878976176192) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 9150611981338590085174) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 6272559594774731063308) (lf 15101321423) (lf 15101321423)) (lf 3293463))) (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1035930175722176536) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 8412697192288196706376) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855972) (lf 7010456384819777716246) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 94567463469188) (lf 3506553) (lf 94567463469188) (lf 94567463469188)) (node (lf 62126769446959) (lf 1008911876090232872) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 891787500862357512) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7674611237864660615206) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 819749699509993516) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8855464070661142249516) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 7010456377123196321800) (lf 122609976533143) (lf 122609976533143)) (lf 1007723)) (node (node (lf 532505) (lf 1117002667811340360) (lf 532505) (lf 532505)) (node (lf 12819292335) (lf 8412616119798322495546) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 7674521151578461880332) (lf 123709958095056) (lf 123709958095056)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1080973869248479256) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9150639012831959007304) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962059) (lf 7674611229068567592982) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433739) (lf 117656804573195) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 1080983764853276712) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 792724801734443046) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 8781532975879558823974) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 981884783653765174) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 9150422830154240180278) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 7674611221371986198536) (lf 50033349713947) (lf 50033349713947)) (lf 15973728446)) (node (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8486511182484352008250) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7453250294686092181516) (lf 1876069) (lf 1876069)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 1080989262411497496) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053955576127045770) (lf 9150639020528540401750) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194605) (lf 6272631660065350516762) (lf 7584194605) (lf 7584194605))) (node (node (lf 401425) (lf 119856096296984) (lf 401425) (lf 401425)) (node (lf 1466531) (lf 9150404810258172526636) (lf 1466531) (lf 1466531)) (node (lf 1810643) (lf 5534653800828964536328) (lf 1810643) (lf 1810643)) (node (lf 2023651) (lf 7305793455477668479024) (lf 2023651) (lf 2023651))) (node (node (lf 837756402512576650) (lf 981886982677020730) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 8265105215404137693238) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 7305793433487435923464) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211529)) (node (node (lf 15369281699) (lf 1080992562758418538) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 8633977051981774651456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427854647335) (lf 7305586274501646270484) (lf 65427854647335) (lf 65427854647335)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 900819985864507416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 9150620994035402981440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 7305793440084505690132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1116992771199516712) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 8855491120846208843872) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143398363182) (lf 855785095276511268) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 109960491499560) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8633977040986658373676) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038163) (lf 8781316786604770230280) (lf 14967038163) (lf 14967038163)) (node (lf 2023639) (lf 8191291225207982391364) (lf 2023639) (lf 2023639))) (node (node (lf 6375596055) (lf 1116998270033264704) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 9150666024534118629430) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 7231790286609372577804) (lf 14967070927) (lf 14967070927)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 900825483422728216) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477220814650114056) (lf 9150566955237920948296) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136355549839560) (lf 7231862349700968775702) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 253963) (lf 3375485) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 981894675969933352) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223433) (lf 1071931486360158216) (lf 6510223433) (lf 6510223433)) (node (lf 1657386792662171728) (lf 8781442903887011250214) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47832447000599) (lf 981879286095626284) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 8855491092258906521644) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843415) (lf 7231862342004387381256) (lf 1843415) (lf 1843415)) (lf 1007677)) (node (node (lf 6509764625) (lf 1026938371845161046) (lf 6509764625) (lf 6509764625)) (node (lf 4362592305) (lf 9150485882748046737466) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 6493947545257412608012) (lf 6778806339) (lf 6778806339)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 1080981565829988376) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712329) (lf 9150566962934502342742) (lf 1712329) (lf 1712329)) (node (lf 1071986469458690250) (lf 882806692101259286) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 9328459800) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1053965465221333032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 101166479269930) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 7305703380186586021930) (lf 958547) (lf 958547))) (node (node (lf 13745439023113) (lf 1035927978913873974) (lf 13745439023113) (lf 13745439023113)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388194831515674) (lf 7674638242969750470664) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195139)) (node (node (lf 15235080355) (lf 1053965467167572064) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8634103149472806371386) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 7674638245168773726220) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 3441003) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062946280693907620) (lf 1080992560946429976) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436432453) (lf 8855446081551400173658) (lf 5436432453) (lf 5436432453)) (node (lf 16175177963) (lf 828753601236353050) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456909) (lf 123154631229464) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8264979109117012951084) (lf 12282388627) (lf 12282388627)) (node (lf 14832787605) (lf 7231754255613330292744) (lf 14832787605) (lf 14832787605)) (node (lf 1859763) (lf 8781541988576371720240) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 1035930175722176523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 9150548930943806783542) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810651) (lf 8781532959386884407304) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 1026915284114751620) (lf 105557411561496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 8412679173491640680512) (lf 15369576645) (lf 15369576645)) (node (lf 16040911075) (lf 6272586620770541846548) (lf 16040911075) (lf 16040911075)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1080963973643681816) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044291) (lf 8043744296414825070664) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081639) (lf 7674737328758622568468) (lf 16712081639) (lf 16712081639))) (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1008908577555300392) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 8855491123045232099428) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 936849888569327652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 123154631229480) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 8855401020266358947884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716439) (lf 7231799291609604079624) (lf 16577716439) (lf 16577716439)) (lf 16577650871)) (node (node (lf 14966579355) (lf 981894679258415176) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 8265006138411358617658) (lf 12953575607) (lf 12953575607)) (node (lf 8265145767599913156766) (lf 8191020978444014092300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326235))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 1080969471201902616) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 8855446071655795523656) (lf 13490512069) (lf 13490512069)) (node (lf 58830516477995) (lf 6494001593950499291158) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 62125695639569) (lf 1117002666804314152) (lf 62125695639569) (lf 62125695639569)) (node (lf 101553901350691461298454544) (lf 936830094205911060) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792527724592) (lf 909828290939273254) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 84022336846697872777953286) (lf 1035922479140667403) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 7379535399074901999670) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711868617) (lf 828753600028393480) (lf 16711868617) (lf 16711868617)) (lf 1933532)) (node (node (lf 1335331) (lf 1117010364392734806) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 8855401027962940342330) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635)) (lf 3424553))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1080983764853276696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 999900282413105174) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 102263641554968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 1117019159478976552) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1794259) (lf 114361558327376) (lf 1794259) (lf 1794259)) (node (lf 974899) (lf 1071957877793341482) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 1080963975187660854) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 7896107283534492270646) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610379350171) (lf 891813890416492552) (lf 122610379350171) (lf 122610379350171)) (lf 3318163)) (node (node (lf 1351717) (lf 1035953265466703883) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8855491099955487916090) (lf 14161600707) (lf 14161600707)) (node (lf 15906676901) (lf 936849886958714892) (lf 15906676901) (lf 15906676901)) (lf 3309873))) (node (node (node (lf 40134926016521) (lf 3162479) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 7315529797) (lf 8855464095949909688410) (lf 7315529797) (lf 7315529797)) (node (lf 16175177901) (lf 7453250302382673575962) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 128651921014808) (lf 14027202705) (lf 14027202705)) (node (lf 12416606357) (lf 8855274919476792344620) (lf 12416606357) (lf 12416606357)) (node (lf 1613973) (lf 5534689829625983565832) (lf 1613973) (lf 1613973)) (node (lf 958565) (lf 936856486981271620) (lf 958565) (lf 958565))) (node (node (lf 172045) (lf 1080966174479351866) (lf 172045) (lf 172045)) (node (lf 855786745484361882) (lf 9150566945342316298294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001951) (lf 8781541966586139164680) (lf 53332690001951) (lf 53332690001951)) (lf 3260687)) (node (node (lf 30239724216359) (lf 131948911853592) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 8265123235300205346880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 7305604288900155785236) (lf 16040911047) (lf 16040911047)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 963864884028997656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 8634085138372831739968) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 7305658332095684329492) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 79791760605869320014209030) (lf 3342703) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 1080958476085461032) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 6272640672762163413028) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5570207763) (lf 136348770959384) (lf 5570207763) (lf 5570207763)) (node (lf 101167016476820) (lf 8412580083304722071596) (lf 101167016476820) (lf 101167016476820)) (node (lf 47834326425623) (lf 828743704423596040) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 936859785516154954) (lf 7986798679) (lf 7986798679))) (node (node (lf 253975) (lf 900825483422728203) (lf 253975) (lf 253975)) (node (lf 532541) (lf 9150593966940080570422) (lf 532541) (lf 532541)) (node (lf 123710025195735) (lf 5682263784414951669772) (lf 123710025195735) (lf 123710025195735)) (lf 3211543))) (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 981886979388424216) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8855401035659521736776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711983305) (lf 6051225692985136201750) (lf 16711983305) (lf 16711983305))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 900825483422728232) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 9150666053121420951658) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 6494019617145101828134) (lf 16040943847) (lf 16040943847))) (node (node (lf 1243006692703223812) (lf 131950724382760) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107957911) (lf 8855446056262632734764) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 6125012661583527231496) (lf 122609976631495) (lf 122609976631495)) (lf 25233924212)) (node (node (lf 6509813785) (lf 1053952273028038728) (lf 6509813785) (lf 6509813785)) (node (lf 12819325111) (lf 7896107285733515526202) (lf 12819325111) (lf 12819325111)) (node (lf 123710025212113) (lf 7231799293808627335180) (lf 123710025212113) (lf 123710025212113)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810634) (lf 1026930672914726936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614601) (lf 8855473093253559795784) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407546245323) (lf 8191102048734865047574) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433745) (lf 9060024331) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 1008926169741606952) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670280) (lf 101165405528090) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 7305793449980110340134) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782145171) (lf 900819990092513334) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 8486340043499488362550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475983048) (lf 6494019600652427411464) (lf 136354475983048) (lf 136354475983048)) (lf 16510730462)) (node (node (lf 6644097059) (lf 1053962168901124186) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 8855419042361449857082) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7305658327697637818380) (lf 15772442819) (lf 15772442819)) (lf 3260715))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1080987063388209176) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439491) (lf 8855473100950141190230) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742765) (lf 8191237156723686408214) (lf 7315742765) (lf 7315742765))) (node (node (lf 139273) (lf 117656804573208) (lf 139273) (lf 139273)) (node (lf 3691405331) (lf 7379517379178834346028) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 936857582399258694) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 882806693846089776) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 900822184887795723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 8633977046484216512566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 7231979435594699227144) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 1053968763756265483) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 6493929535256949604372) (lf 61029808365607) (lf 61029808365607)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 1080958476085461016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 8634103152771341254720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 891813891221798932) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960827576454) (lf 3482023) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 900819985864507432) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 8634112177562782056544) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143666995246) (lf 7010528450110397169700) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5570256915) (lf 102263909990440) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680295) (lf 7896107278036934131756) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104422856248672326) (lf 7453151213295266594824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 7674737351848366751806) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 1035933474257109003) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 8855473083357955145782) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 6493920523659648335884) (lf 15101321375) (lf 15101321375)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1053944574500093976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 8486484168583169130568) (lf 44535120453641) (lf 44535120453641)) (node (lf 131956832239816) (lf 6125057705276382412822) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 1053947873035026472) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 891787501265010696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 828759099599880230) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238247673875) (lf 837764098019508268) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 7305604282303086018568) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 794649) (lf 1117002668079775816) (lf 794649) (lf 794649)) (node (lf 12819292319) (lf 8486403096093294919738) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 6051225687487578062860) (lf 1859683) (lf 1859683)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1117002666804314136) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 9150666034429723279432) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962027) (lf 828759098526138390) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 123154362793995) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 1117012562409111592) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 792724802137096230) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16174948529) (lf 7453376409769309945894) (lf 16174948529) (lf 16174948529))) (node (node (lf 963870386419851398) (lf 1008906381149601846) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622839) (lf 7379562420672666271798) (lf 16711622839) (lf 16711622839)) (node (lf 12765696389844703002698) (lf 828759097586614280) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 135255903944894)) (node (node (lf 15235063971) (lf 1026943869403299936) (lf 15235063971) (lf 15235063971)) (node (lf 5570617411) (lf 8634085135074296856634) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426180) (lf 828759097855049740) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391789))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1117018059967332376) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398212746) (lf 9150666042126304673878) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 893029) (lf 6493992588950267789338) (lf 893029) (lf 893029))) (node (node (lf 663569) (lf 123151744958471) (lf 663569) (lf 663569)) (node (lf 1466515) (lf 7084387488397454164012) (lf 1466515) (lf 1466515)) (node (lf 1728709) (lf 5682227753418909384712) (lf 1728709) (lf 1728709)) (node (lf 2023635) (lf 7674728336952530599984) (lf 2023635) (lf 2023635))) (node (node (lf 981871590588432522) (lf 1008908580172857402) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911276699) (lf 8412679167994082541622) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 7453367386077380771848) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227913)) (node (node (lf 11611185285) (lf 1117021359777448042) (lf 11611185285) (lf 11611185285)) (node (lf 13490495683) (lf 8855337980866691924032) (lf 13490495683) (lf 13490495683)) (node (lf 13208400242012121219142) (lf 7674521155976508391444) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 963870381587218456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 8855491103254022799424) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175128805) (lf 7453367392674450538516) (lf 16175128805) (lf 16175128805))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 864793387331960872) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 9150639026026098540640) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 882806693040783396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 117656804573224) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 8855337969871575646252) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134471) (lf 5682272789415183171592) (lf 14430134471) (lf 14430134471)) (node (lf 2023607) (lf 8781587035567761784900) (lf 2023607) (lf 2023607))) (node (node (lf 6375858207) (lf 963880277192015879) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 7379562422871689527354) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070879) (lf 7305577262904345001996) (lf 14967070879) (lf 14967070879)) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1008911876090232856) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477224663142154248) (lf 8412724213885960978504) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1925227) (lf 7453223278585886048278) (lf 1925227) (lf 1925227))) (node (node (lf 647179) (lf 3391869) (lf 647179) (lf 647179)) (node (lf 62125695672337) (lf 1008916274136809512) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583965257) (lf 666609718516678668) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662171696) (lf 855785095410728998) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 47830836371475) (lf 1008900883591462956) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 9150638997438796218412) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761481) (lf 7305649318299359805448) (lf 1761481) (lf 1761481)) (lf 892989)) (node (node (lf 6510092313) (lf 1035945571099918422) (lf 6510092313) (lf 6510092313)) (node (lf 1441187619047702576) (lf 8265105217603160948794) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181492323) (lf 828747003226963980) (lf 7181492323) (lf 7181492323)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1117010363385823256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 8412724221582542372950) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469458690218) (lf 891813891356016662) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433759) (lf 94567060045848) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 1080987063388209192) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839151171) (lf 101166881873968) (lf 5839151171) (lf 5839151171)) (node (lf 1007735) (lf 882806693443436586) (lf 1007735) (lf 1007735))) (node (node (lf 1677910025) (lf 1035927976698888203) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 8412580088802280210486) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 8781442887394336833544) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227907)) (node (node (lf 12013887651) (lf 1053965467436007520) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 9150611983537613340730) (lf 14161584323) (lf 14161584323)) (node (lf 15906676963) (lf 882806691430170636) (lf 15906676963) (lf 15906676963)) (lf 3211569))) (node (node (node (lf 40134925950981) (lf 3457387) (lf 40134925950981) (lf 40134925950981)) (node (lf 1062946280693907596) (lf 1117021358502264856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7315529803) (lf 9150593986731289870426) (lf 7315529803) (lf 7315529803)) (node (lf 15906726117) (lf 7231871359099246788634) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940557) (lf 125353386082328) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 8412553061706957799468) (lf 12550824099) (lf 12550824099)) (node (lf 14161584277) (lf 7305541231908302716936) (lf 14161584277) (lf 14161584277)) (node (lf 1728691) (lf 7674755358550294872112) (lf 1728691) (lf 1728691))) (node (node (lf 221205) (lf 1035930178205564986) (lf 221205) (lf 221205)) (node (lf 104466155454618) (lf 8265123229802647207990) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843421) (lf 7453376393276635529224) (lf 1843421) (lf 1843421)) (lf 3162383)) (node (node (lf 1368103) (lf 109955994943512) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 8634040102376557953088) (lf 13490495621) (lf 13490495621)) (node (lf 15504007367) (lf 828747003763834900) (lf 15504007367) (lf 15504007367)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1116992771199516696) (lf 26940786647049) (lf 26940786647049)) (node (lf 7896134315035445444742) (lf 8265105225299742343240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128777) (lf 8191246162823429537812) (lf 16175128777) (lf 16175128777))) (node (node (lf 1400971) (lf 3539315) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1026922976333217832) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 9150639028225121796196) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 999900283352629284) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 125353654517800) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 9150548925446248644652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967038103) (lf 7305586267904576503816) (lf 14967038103) (lf 14967038103)) (lf 2039929)) (node (node (lf 12819095703) (lf 1008916276754251848) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 8412580091001303466042) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (lf 3391773))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 1116998268757737496) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512069) (lf 9150593976835685220424) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609034) (lf 828753600967917590) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1008923970718318632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178595529) (lf 936830094608564244) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194349) (lf 936849888703545382) (lf 16175194349) (lf 16175194349))) (node (node (lf 84023517438318590189256710) (lf 1053936880133685292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 7896044233139708969014) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843401) (lf 7231871349203642138632) (lf 1843401) (lf 1843401)) (lf 16577847519)) (node (node (lf 2617548835) (lf 1008926172358901850) (lf 2617548835) (lf 2617548835)) (node (lf 12953567416) (lf 9150548933142830039098) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 6272631652368769122316) (lf 15369789603) (lf 15369789603)) (lf 3457321))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1117012562409111576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7181295691) (lf 9150593984532266614870) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 1071957876451164182) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 102263909990424) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 1117021358502264872) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728707) (lf 130854232694894) (lf 1728707) (lf 1728707)) (node (lf 1007715) (lf 7453340383171314171946) (lf 1007715) (lf 1007715))) (node (node (lf 3959644179) (lf 1080963975456096310) (lf 3959644179) (lf 3959644179)) (node (lf 34638576115739) (lf 8043681236124437119030) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 909828288926007304) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 55528088969251) (lf 1053967666459263076) (lf 55528088969251) (lf 55528088969251)) (node (lf 15235342531) (lf 9150639005135377612858) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 7305793435686459179020) (lf 15369543845) (lf 15369543845)) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 5436383245) (lf 9150612001129799385178) (lf 5436383245) (lf 5436383245)) (node (lf 15906676909) (lf 7674611231267590848538) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248239752) (lf 128652189450264) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12013838485) (lf 9150422824656682041388) (lf 12013838485) (lf 12013838485)) (node (lf 14832672917) (lf 5682263782215928414216) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 999906881764573252) (lf 2023543) (lf 2023543))) (node (node (lf 499733) (lf 1116994970222804999) (lf 499733) (lf 499733)) (node (lf 4362575931) (lf 8412724203990356328502) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 7674755336560062316552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293455)) (node (node (lf 56628003282983) (lf 136347495235608) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 8412697187890150195264) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7305649324896429572116) (lf 16040911015) (lf 16040911015)) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 981879282806915096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 8855446067257749012544) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 7674593213570546450452) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174032212100) (lf 3408241) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 1116987273641295912) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 8634103170363527299168) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929839) (lf 6494001601647080685604) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 100064618266664) (lf 1812127763) (lf 1812127763)) (node (lf 11946721428) (lf 8633941012189639344172) (lf 11946721428) (lf 11946721428)) (node (lf 65427317907527) (lf 7010429355525432049672) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 999913478834339920) (lf 7986798647) (lf 7986798647))) (node (node (lf 516127) (lf 900825487919087680) (lf 516127) (lf 516127)) (node (lf 499757) (lf 8634103147273783115830) (lf 499757) (lf 499757)) (node (lf 15101321435) (lf 6051198665889813790732) (lf 15101321435) (lf 15101321435)) (lf 3227927))) (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 1008908577555300376) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646665) (lf 9150548940839411433544) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 6125012669280108625942) (lf 16712081609) (lf 16712081609))) (node (node (lf 79174300680324) (lf 3449251) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622121) (lf 963875879145439272) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 666607519493423112) (lf 14966972615) (lf 14966972615)) (node (lf 16040943823) (lf 828755801064947750) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220755) (lf 136348502523944) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 9150593961442522431532) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 6272586614173472079880) (lf 118211661586583) (lf 118211661586583)) (lf 2040055)) (node (node (lf 6510092319) (lf 1053952273296474184) (lf 6510092319) (lf 6510092319)) (node (lf 12819325103) (lf 8043681238323460374586) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 7305586270103599759372) (lf 15101321425) (lf 15101321425)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 1035937872303685656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646791) (lf 9150620998433449492552) (lf 1646791) (lf 1646791)) (node (lf 131407546245291) (lf 828755799991205910) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695889) (lf 102263909990407) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 1026940568519524392) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008921229322158224) (lf 999883787524096026) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175177937) (lf 7674728331454972461094) (lf 16175177937) (lf 16175177937))) (node (node (lf 819742003734659206) (lf 963870384875814966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 8633913996089433210934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 7231889363602151653384) (lf 1794139) (lf 1794139)) (lf 16510730430)) (node (node (lf 11208532131) (lf 1080983766665396314) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 9150566947541339553850) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7453232280287582666764) (lf 15772442787) (lf 15772442787)) (lf 3309867))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 1117015860944044056) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314768067) (lf 9150621006130030886998) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194661) (lf 7674737329858134196246) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473609) (lf 117657073008664) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 8264961094718503436332) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 999913474740699216) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 936849889374634032) (lf 679987) (lf 679987))) (node (node (lf 120409073901723) (lf 900822189384204346) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178115550791936065562) (lf 8855337975369133785142) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999920078253867210) (lf 7305766411889671651336) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 1080990361923141643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6778560579) (lf 8412616123096857378880) (lf 6778560579) (lf 6778560579)) (node (lf 56631493189671) (lf 828744804740546580) (lf 56631493189671) (lf 56631493189671)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 1116987273641295896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9150611986836148224064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1008906378532012072) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 828759099465662500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 109960223064104) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 8043681230626878980140) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672278) (lf 7674512142180183867400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 7674737355146901635140) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 1053947875249963072) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 9150620988537844842550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099727) (lf 828743704692031500) (lf 122610245099727) (lf 122610245099727)) (lf 3408153))) (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1080966172666970136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8634058121173113978952) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750920) (lf 6272631657866327261206) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 26941055115281) (lf 1116998268757737512) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712209) (lf 936823497136144392) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7305703377987562766374) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 900814492534374444) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8855473077860397006892) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 7674539163777948139528) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 794641) (lf 1008923973335646294) (lf 794641) (lf 794641)) (node (lf 7084410014100092207262) (lf 8633977048683239768122) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350187) (lf 1008923970718318616) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646789) (lf 8265123247394833252438) (lf 1646789) (lf 1646789)) (node (lf 131407411765419) (lf 7305703369191469744150) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 126452897726475) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1026943867054456872) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898621072) (lf 101166210785318) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919390896) (lf 7674737338654227218470) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 1008906381418037302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002650) (lf 7231916385199915925512) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162371)) (node (node (lf 11476983971) (lf 1035951068658057312) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 8855446063959214129210) (lf 6644359235) (lf 6644359235)) (node (lf 13134604257418382426148) (lf 7231916387398939181068) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1080990361923141656) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053962173196812426) (lf 8412724223781565628506) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315693613) (lf 828752501724708890) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 123154362794008) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 7379535393577343860780) (lf 12550856883) (lf 12550856883)) (node (lf 1728661) (lf 6051162634893771505672) (lf 1728661) (lf 1728661)) (node (lf 2023603) (lf 8191237171017337569328) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952621706) (lf 1008908580441292858) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911211163) (lf 8486466144289054965814) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 7674728314962298044424) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260681)) (node (node (lf 15369347237) (lf 100059182333976) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 9150485886046581620800) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219110) (lf 8191029990041315360788) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1008906378532012056) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 9150639008433912496192) (lf 127007486189767) (lf 127007486189767)) (node (lf 16711999717) (lf 7674728321559367811092) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 900822184887795752) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 891813892295540772) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 119856096297000) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 9150485875051465343020) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 6493929528659879837704) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 7674755370644922777670) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 963880280480464968) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 7896071256936496496698) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967038159) (lf 7453151215494289850380) (lf 14967038159) (lf 14967038159)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1026926274868150296) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477224663142137864) (lf 8486511190180933402696) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 59930564976683) (lf 7674584207470803320854) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 35737416572945) (lf 1053952271081603112) (lf 35737416572945) (lf 35737416572945)) (node (lf 7584096337) (lf 666609718919331852) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 882806693175001126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47832446984211) (lf 1008900883859898412) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 9150666019036560490540) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040023) (lf 7674584199774221926408) (lf 2040023) (lf 2040023)) (lf 1711434936395595836)) (node (node (lf 6510092305) (lf 1035945568885194763) (lf 6510092305) (lf 6510092305)) (node (lf 106115691389105) (lf 8412679170193105797178) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7010456379322219577356) (lf 15504023779) (lf 15504023779)) (lf 3375401))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 1008926169741606936) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027399305) (lf 8486511197877514797142) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469458493610) (lf 909828289865531414) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695903) (lf 94567328481304) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 1117015860944044072) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151123) (lf 936845487368699952) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 891813892698193962) (lf 974947) (lf 974947))) (node (node (lf 1677893641) (lf 1035927979182309430) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399003) (lf 8633941017687197483062) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350227) (lf 855785093397463048) (lf 122610379350227) (lf 122610379350227)) (lf 3252619)) (node (node (lf 15235113123) (lf 1080987064931844192) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 8855473085556978401338) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 891813890684928012) (lf 15369789605) (lf 15369789605)) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 3506539) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 1117024657037197336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432397) (lf 8486529214475047567450) (lf 5436432397) (lf 5436432397)) (node (lf 15906726061) (lf 7453232287984164061210) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 126452897726488) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 8486340038001930223660) (lf 12550824083) (lf 12550824083)) (node (lf 1810629) (lf 7453115184498247565320) (lf 1810629) (lf 1810629)) (node (lf 135255098540210) (lf 891820490707484740) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 221197) (lf 1053944576446644282) (lf 221197) (lf 221197)) (node (lf 104466155389082) (lf 8412697182392592056374) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 30239321546787) (lf 123151745089560) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907571875973) (lf 8855401031261475225664) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007335) (lf 7010456383720266088468) (lf 15504007335) (lf 15504007335)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 864793387331960856) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8486430125394151096454) (lf 8412679177889687191624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 7674755343157132083220) (lf 16711999689) (lf 16711999689))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1035930175722176552) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 9150666049822886068324) (lf 16040730831) (lf 16040730831)) (node (lf 16175194343) (lf 1071957877390688292) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 126450682626059) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 8855419034664868462636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577650887) (lf 7674521149379438624776) (lf 16577650887) (lf 16577650887)) (lf 206716307161204)) (node (node (lf 14966579351) (lf 1026930675263766600) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 8633941019886220738618) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 5682272791614206427148) (lf 6510338129) (lf 6510338129)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022243) (lf 963880277192015896) (lf 129205167022243) (lf 129205167022243)) (node (lf 110514274869385) (lf 8855464086054305038408) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609002) (lf 7231871356900223533078) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187979) (lf 3539325) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 1026938369496236072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353743) (lf 101165137043478) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 999900283486847014) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279848181766) (lf 1080958477897957420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 8043618185729653817398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 7305658325498614562824) (lf 2040033) (lf 2040033)) (lf 16577847487)) (node (node (lf 2885984291) (lf 1008926172627337306) (lf 2885984291) (lf 2885984291)) (node (lf 12953567408) (lf 8265123232001670463546) (lf 12953567408) (lf 12953567408)) (node (lf 15772475619) (lf 828752500785184780) (lf 15772475619) (lf 15772475619)) (lf 3162411))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651596) (lf 1026943867054456856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7181262915) (lf 8634103164865969160278) (lf 7181262915) (lf 7181262915)) (node (lf 7584194667) (lf 7305793441184017317910) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957193) (lf 105562176487448) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1117024657037197352) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 936856482887630916) (lf 1728659) (lf 1728659)) (node (lf 1007699) (lf 7674728333653995716650) (lf 1007699) (lf 1007699))) (node (node (lf 6107127827) (lf 1116992772206690358) (lf 6107127827) (lf 6107127827)) (node (lf 34638576050203) (lf 8265042165009354391606) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 936849886690279432) (lf 122610245066955) (lf 122610245066955)) (lf 3449251)) (node (node (lf 55528357437477) (lf 1080989264223535204) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 9150666026733141884986) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 7674728317161321299980) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408183))) (node (node (node (lf 79790579942186610048679940) (lf 3260783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 900814488306286632) (lf 3288719399) (lf 3288719399)) (node (lf 1495254455284219916) (lf 9150621008329054142554) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1080994218402152620) (lf 936849887898239002) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1204243) (lf 131950455947288) (lf 1204243) (lf 1204243)) (node (lf 12416491669) (lf 7379562415175108132908) (lf 12416491669) (lf 12416491669)) (node (lf 120960373522580) (lf 6051198663690790535176) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147495) (lf 1071964475802632260) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279055281267048460) (lf 1116994971498381370) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 4094124077) (lf 8486511180285328752694) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393756454942) (lf 8191291192222633558024) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326223)) (node (node (lf 56628540153895) (lf 837764092583575576) (lf 56628540153895) (lf 56628540153895)) (node (lf 47833655337027) (lf 9150566950839874437184) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577781959) (lf 7674584206371291693076) (lf 16577781959) (lf 16577781959)) (lf 3408193))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 1008900880973791256) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687883331) (lf 9150593972437638709312) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 7231916391796985692180) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900799099506311300) (lf 3441009) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 837769590141796392) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 8855464099248444571744) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 828753601907441700) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422740499) (lf 100059182333963) (lf 3422740499) (lf 3422740499)) (node (lf 12349374612) (lf 8855301941074556616748) (lf 12349374612) (lf 12349374612)) (node (lf 52232641372183) (lf 7231790284410349322248) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 1071971072872398928) (lf 7986667575) (lf 7986667575))) (node (node (lf 778271) (lf 1008911878707740736) (lf 778271) (lf 778271)) (node (lf 1564735) (lf 8855464076158700388406) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 6124985642184786214924) (lf 15101321431) (lf 15101321431)) (lf 3277079))) (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 58826892337187) (lf 1026922976333217816) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453701) (lf 8265123239698251857992) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664420122824) (lf 828747003898052630) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 94567664820362) (lf 3473785) (lf 94567664820362) (lf 94567664820362)) (node (lf 62125695688745) (lf 981890277923356712) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 666607519896076296) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 7453250308979743342630) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220741) (lf 136348770959400) (lf 1220741) (lf 1220741)) (node (lf 105015777091735) (lf 8634103141776224976940) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 828747002958528520) (lf 135804653068487) (lf 135804653068487)) (lf 2039993)) (node (node (lf 204817) (lf 1080973870792310856) (lf 204817) (lf 204817)) (node (lf 12819325087) (lf 8265042167208377647162) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 7453160222693544607756) (lf 15101305041) (lf 15101305041)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1053952271081603096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 8855491107652069310536) (lf 13490512009) (lf 13490512009)) (node (lf 130307900137643) (lf 7453250300183650320406) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302667) (lf 109960223064075) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 1053962166686400552) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360086160) (lf 101166076616740) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175177905) (lf 8191237165519779430438) (lf 16175177905) (lf 16175177905))) (node (node (lf 963857191810515078) (lf 963870385144250422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 7305676339897124077576) (lf 52232909840411) (lf 52232909840411)) (lf 16510599358)) (node (node (lf 11476967587) (lf 1117012563415990362) (lf 11476967587) (lf 11476967587)) (node (lf 5570601027) (lf 8412724206189379584058) (lf 5570601027) (lf 5570601027)) (node (lf 8634112179769926238370) (lf 828755799320117260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326251))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1053967664244621336) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 8855491115348650704982) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925805) (lf 7674755344256643710998) (lf 925805) (lf 925805))) (node (node (lf 5435957257) (lf 119855827861528) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 8855256905078282829868) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 7305766433879904206896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868947) (lf 963872583899070522) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 9150485880549023481910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999920078253867162) (lf 7674701293364533772296) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178761)) (node (node (lf 11611185315) (lf 1117019159478976523) (lf 11611185315) (lf 11611185315)) (node (lf 6778593349) (lf 8486403099391829803072) (lf 6778593349) (lf 6778593349)) (node (lf 61029808136231) (lf 7231799298206673846292) (lf 61029808136231) (lf 61029808136231)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 837769590141796376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 8634112159970596012096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 7674701299961603538964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 3539313) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1080963973643681832) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666798638) (lf 7674638258362913259556) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403094675) (lf 109955994943499) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8486403088396713525292) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 8191020976244990836744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023655) (lf 8191246189211708604484) (lf 2023655) (lf 2023655))) (node (node (lf 4228112407) (lf 1116998269764829248) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 9150639002936354357302) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070935) (lf 7010429357724455305228) (lf 14967070935) (lf 14967070935)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1116994970222805016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477224663142154308) (lf 8855419050058031251528) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136355549855944) (lf 828752501456273430) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 963880277192015912) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 936823497538797576) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 7453277330577507614758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 963864887586111532) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 9150620983040286703660) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 828752500516749320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007725)) (node (node (lf 794689) (lf 1008923973604081750) (lf 794689) (lf 794689)) (node (lf 1581121) (lf 8855337977568157040698) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1035945568885194776) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 8855419057754612645974) (lf 13490495625) (lf 13490495625)) (node (lf 129207851638955) (lf 855785094336987158) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 9060024344) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 1035951066443415592) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 101166210834470) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 828759099868315690) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 1026920779927552054) (lf 1677910037) (lf 1677910037)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844702937114) (lf 7305703361494888349704) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3187075)) (node (node (lf 12013854883) (lf 1035951066443415563) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 9150593969139103825978) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 7305703363693911605260) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522861))) (node (node (node (lf 22541666164741) (lf 3391851) (lf 22541666164741) (lf 22541666164741)) (node (lf 792728653582860428) (lf 1117019159478976536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 8486511200076538052698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 892973) (lf 6272640667264605274138) (lf 892973) (lf 892973))) (node (node (lf 9731940489) (lf 123151744958475) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 7896044227642150830124) (lf 12282388643) (lf 12282388643)) (node (lf 14832787653) (lf 6272523563778688778248) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795))) (node (node (lf 981886983751221386) (lf 1026922978950807610) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 8855401025763917086774) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 8191237149027105013768) (lf 15101305051) (lf 15101305051)) (lf 3293449)) (node (node (lf 15369281669) (lf 102258474024984) (lf 15369281669) (lf 15369281669)) (node (lf 15369543875) (lf 8265105220901695832128) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238163494748198) (lf 6125012668180596998164) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1053942375476805656) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9150666030031676768320) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023753) (lf 8191237155624174780436) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155211) (lf 3473779) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 981886979388424232) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (node (lf 16175194347) (lf 909828290805055524) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 123154362794024) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 8265105209906579554348) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038151) (lf 828744803935240200) (lf 14967038151) (lf 14967038151)) (node (lf 16577781943) (lf 8191291226307494019142) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095707) (lf 981894678989979720) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 8043645209526441345082) (lf 12953575611) (lf 12953575611)) (node (lf 14967038111) (lf 7674512144379207122956) (lf 14967038111) (lf 14967038111)) (lf 3293467))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 1053947873035026456) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614661) (lf 8634085142770878251080) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 6272640665065582018582) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 1080973869248479272) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 747674512212148236) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 891813892429758502) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447049751) (lf 1026915282369413164) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 7084387493895012302902) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950551) (lf 6272640657369000624136) (lf 16711950551) (lf 16711950551)) (lf 1941725)) (node (node (lf 10625756967207314849808) (lf 1080981567373705302) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 106115624272048) (lf 8634040099078023069754) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772459235) (lf 7231817308207136849932) (lf 15772459235) (lf 15772459235)) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 1053962166686400536) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646729) (lf 8634085150467459645526) (lf 1646729) (lf 1646729)) (node (lf 1062978719843958954) (lf 936849887629803542) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695919) (lf 100064618266648) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 1117018059967332392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761491) (lf 114361558278224) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 936849888971980842) (lf 974931) (lf 974931))) (node (node (lf 1261021641035644936) (lf 1053942377691824182) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064422427) (lf 9150449851752004452406) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350219) (lf 882806691161735176) (lf 122610379350219) (lf 122610379350219)) (lf 3293443)) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9150620990736868098106) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 909828289194442764) (lf 15906676933) (lf 15906676933)) (lf 3260721))) (node (node (node (lf 40133852274697) (lf 3539307) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 819749693805658152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5033730061) (lf 8634103167064992415834) (lf 5033730061) (lf 5033730061)) (node (lf 16175177957) (lf 6494019610548032061466) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 126450682494987) (lf 14026940553) (lf 14026940553)) (node (lf 12416606373) (lf 8633913990591875072044) (lf 12416606373) (lf 12416606373)) (node (lf 1810581) (lf 7674476113383164837896) (lf 1810581) (lf 1810581)) (node (lf 991349) (lf 909834889216999492) (lf 991349) (lf 991349))) (node (node (lf 499739) (lf 1053944576715079738) (lf 499739) (lf 499739)) (node (lf 102816283967642) (lf 8855419040162426601526) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 56627600613411) (lf 128649974317080) (lf 56627600613411) (lf 56627600613411)) (node (lf 15369543813) (lf 9150548936441364922432) (lf 15369543813) (lf 15369543813)) (node (lf 16577847527) (lf 7231817312605183361044) (lf 16577847527) (lf 16577847527)) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 900822184887795736) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8486466154191170060422) (lf 8486466154184659615816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081637) (lf 8191291198819703324692) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1053944574500093992) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 9150639029324633423974) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 7674728330355460833316) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 9150566939844758159404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430036119) (lf 8191029983444245594120) (lf 14430036119) (lf 14430036119)) (lf 206716307161204)) (node (node (lf 14966841503) (lf 1035937874518523976) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 8855301948771138011194) (lf 105015911309487) (lf 105015911309487)) (node (lf 193520556818512) (lf 6124994649384040972300) (lf 193520556818512) (lf 193520556818512)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 981894675969933336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 9150611991234194735176) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133265261412394) (lf 7453232285785140805654) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 1080981565829988392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178546321) (lf 101165137092630) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194321) (lf 1071957877524906022) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279781031942) (lf 1116987274916986924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8264979114614571089974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040009) (lf 7674593206973476683784) (lf 2040009) (lf 2040009)) (lf 16577716415)) (node (node (lf 2886000675) (lf 1026940571136852058) (lf 2886000675) (lf 2886000675)) (node (lf 12953518256) (lf 8412697184591615311930) (lf 12953518256) (lf 12953518256)) (node (lf 15504007363) (lf 6272640659568023879692) (lf 15504007363) (lf 15504007363)) (lf 3195179))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 1035951066443415576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7181393995) (lf 8855464093750886432854) (lf 7181393995) (lf 7181393995)) (node (lf 7315742821) (lf 7453367393773962166294) (lf 7315742821) (lf 7315742821))) (node (node (lf 139277) (lf 109960223064088) (lf 139277) (lf 139277)) (node (lf 3959873587) (lf 6863008545114027376684) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 999906877268279364) (lf 14698602707) (lf 14698602707)) (node (lf 1007667) (lf 7674737340853250474026) (lf 1007667) (lf 1007667))) (node (node (lf 6107389979) (lf 1116992772475125814) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 8412616117599299239990) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 55528088969221) (lf 1117018060974129252) (lf 55528088969221) (lf 55528088969221)) (node (lf 15235375299) (lf 7896107289032050409536) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 1008900880973791272) (lf 4228259887) (lf 4228259887)) (node (lf 1495254454881517580) (lf 9150639022727563657306) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1957999) (lf 999900282681540634) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 131950724382744) (lf 1543675923) (lf 1543675923)) (node (lf 12349489316) (lf 7896071249239915102252) (lf 12349489316) (lf 12349489316)) (node (lf 1761367) (lf 6124985639985762959368) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 936857586492899398) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 900825483422728199) (lf 1302559) (lf 1302559)) (node (lf 499771) (lf 8634085132875273601078) (lf 499771) (lf 499771)) (node (lf 12913153249393488019486) (lf 8781587002582412951560) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195157)) (node (node (lf 88858040197222780681601030) (lf 864785690750451736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56629748359235) (lf 8412724209487914467392) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781927) (lf 828753600833699860) (lf 16577781927) (lf 16577781927)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p36069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2443ca505987620e3a211c06b08451e560b18795045d3ffe34b87488f2b3ffc3ca505783520aea3fac8490fe9207e3fc881ea0ab012404250538132066480d5051838a07c23dfc7bf045d3cd604d8f34a09f019402480868a93152479b504d894a18423bcc61b010d02ee3bc80baa0971124043504981f2126406c501b81f21e1624d80d88eef017405d805d0eee22743c2901b0271411e0498feca08b14142808f36a087202c3b3504180ba02543ac9022a07f1e44406503d80d211043008420a0770f2480e47a98f5202ea7d2c2831f4940e607c9034a06f203440dc8af103540d604d828f01b111ae04e846a8ee7017405d8773115a1d9c0408005202d40ce16680d89fa302ec7e8813a901f02ec3b98777115a22743b3880f00fe001c204446f813a11ba818c06905220362816c18b012240b2817c3110f6140b6082902b86223fb2814c0c505b1409e3b587c0a047120c02e83c92045409602e90238856102a810c0bb0eee1dac040477d8efa02ea80fc05d02a604ea80ec63708c1406e184820a9e8b16747a2475580ba1d5280cc7730175405e7d48200912722d444986e6a02b1b2c16c501380ba085c01d807ca0231dac3ea500f82a6038c10c827d0f6140361d882c09f67167425c47b180ba3f6c42487b103fe003c0028fb29fb701743b787891fb51ea63d482028fe721fc3f9500b8d960b527dbc0bb1f6e06da804c24905a13ee600a80bb1f721d423e2c8490f89401e033819d0a36051a40ac7f9102940161da86c105b11dd63ba80ba9e8b02ec25c8f450ee53f160e28fc4a007041409c422b86ba08aa800c4d10aee15327cdc0691f353e46049822a8f733e443dc47e5916a1f927ffc87f0f853ff617e82749fbf025c078826b1fbd3fee148820a8e3f1c7c39a88a1116a22ca3ddc88b0f753e7e05d8f9f00fd3e6e1488f9a907722d441d4ff98882131a7b4c2b70765228e45288a28ef71dec05d47e386920eea3dec7bd1ed20aea3b2c3b30eca1f8a7fbc49d01b13fd6033819b064e05123dfc0bb1f721efa7f9c8ad0f793fc60248f6e9fdf06fc2f382048f5b22743d6476b913a1daa7f4c06104323fa27f6c05f01763f4409f4feb917e1f8a3e9c7bf0fa60af27f4c03900f93e867d082bc9e6f1b9c39a8f3711213eb62e686e71f5a215a7efc04f01453f3e0498061037e3f7c11687ab1f9722bc3df47a99f9e1eb23adc0611fbd1d6640a80bb0eb61df23a7c7a90f621d3c3ac876710263f2a7f3c77701751d5605d87730eee1d3c3aa8767101e3f2e7e580809fcb0f0c05d840b0eee3f8e44e880e9fc31ec442488129fbf06fc1004bd584522f527eec3c90a0e10427edc07d000604e27ecc0491e990afe15f80ba8fa722bc3e94fd7813a125c06c4fd59fa202ea7e6cfcd01753f4e44e87849fa31e147e7c89d0eed3f363bc8f6302710afe3bd82bf0fb31d643ec4fcb800e102a3c0c8ad0f013f2602f803b01c6054c7e3c07d01763e7e7cf87669f8b0a74034832504153f0e43f87949f830c9417f4faf9f5e1ea27dfc18902713ef645687a88f2322bc3c8480b915a202a7ddc0bb0f223ee645787749f6f3e7c3cf416d813205b27dac10d02891e1e3c3887f0f5d3ece09c807d1f631e047d7c8ad0ecd1dfe457877e9f5b22fc4484fa781363e9a7a9c09d1ea53eae3ac87b090df22d44374fa98f6202ec3ac877a9f4f0a641214fa5837e07fa7d1c2bb1f4302ec3e88f9f915a1dca7cec069053a3e6e0e2820a81130194044488980d20a740e2820c8ebf1d7c4444171813205c23f0c69d0e891d8e3b187e09f33073c0e886f49f2f1bf438e4f8b9f161f8a3aec8a30eba1ffc1d94f9585ca0c023fdc1c900651d963b287fa9f271fec3edc8bf0fb53e463ae87fe9f1f04c418d4895912a1b9a7c6c7090e891e3e08d86f48ec31d843c747eb908221543f54839917e20e27c5c8bf113d3e262a68f878dce20f44528894906322fc4184f839f061bd27c2c2cf058e03627c1c02d005e171a7c0c1d5053609027bfc707026214327bec299047d3dee14b82409ef31c74266c59f1146229442844c3898603142664f7786e60ddc7bac09b038e0a641204f73872e0dca7b8c5290a46047a042c06501ea02127b7c06508ae02227a1c3d71e853db604e849f07ae11ba7b5c7a91ed322b43e847ef915a1fba7b3c06b083a1c5420d4f6590223d8e43f87869ec310747afc5f30bfa1bd27aec2e705fd3d6e06580d100653d6637c85d11eaf1cd442d88a5116d07260e481cb0de93d56035849f08353d4e250846e9ea312a406c4f4f80ca0212421c8ad10853d360328455010d3d2e24d84ca9e93019407a80869e8f019422780869e8b22b44144f43813a127c2334f418b461ce279fc09d07a23cfa21bc49900d610dc1e7841c9e7f125c2334f3d89c2138c3798f3b05fd1ff639a83b3116622d43fe4f3b83de07a40194f398e56117c330854b0e6a20e479bc8bf11613cd614d82429e67073411f4f318e56198422f863e9e5f1bdc38f85cd1e5b228442cc8b510b13cae39a87cd111622e2794c72b08be1542390c6f70dfe1c82793c11d02d51c8e37b87229e4b1bdc3808720973f0e0c1bf8b9e960f0e0c1c28b069e47136c26e80329e431cb416f838906f60d8278fc1cd052e084a78ec72b0aee13442a54f1b856219a412d4f1983fa087238ec6f70e39) (ReplayFast.packedGroup 6 0x44b62d78640a2571c443a5512980c2204c7f18fab224f3f9c0058200a24b02542478854a11f0f3c84748918bda21a4448512380a20292890c35d0725447e20590430101447602f8507115e3d9409f438d84fe0ec41c6511b8b7a194288cc27f07621dec3fa838ca22f00f4214840b222b410c03f5113852a1b0c24e86aaa22302642c4858501b200840b5458d8b1a137c2b2510f832a04540b4510d8abe3c9a885c5590b461664884c7110e89441e08d82e702d1441607a8f4780963d1a881c19502891dfe0c783110271048e01c8fe901fe1da43bf8122a203176c22683f8a1ff07c41748300a13319cc84c50fd82d205b408e8564a1f711447f750f981f2402a87bc5c520c9182630186090de943d633386b2a1e7171c37a50f18e261d0a877c3db07b21bd2876c81508111efe049828506ba1efa875cfaf040143a6423857ea1cf0a4c1da9014a1cb126420e50e388aa022a870c87f107a152a86fc69f0e8543760dd90131f5e07fa86dc2e505fd436607a90d788ae022a80ac0f9202943562528422a1a710ec20e50d1890e2152867c06703360362866c19d02893e4e7c983b2a1971a943a150c981ea4062863c4890ee94316356868ca187005c05250c19fea006c7a750bf80323d3a85ec19b05260ed419383aca17719c485cc6970ca942de14a86c105a942d636584c6a1671b2439c50b184da1ce2857c2871fcd42b62a28162a157067c1d650a985a20b6433c8274a14f0a4c0cf901a9ea3067c7a850a58b7a195a851c3c30811428633a8274a13f1fe43d950678336019c833509d828e00bc20d509b86720cc437a4f5185423d4284cc5b70cad425e252841aa12b175437a4f4d81ee3d32426c839109a167a849c44f0111424624c841aa11f10ec20d508d809e0292845c499098942263628738a10f03cc0525085884a131a841cfeb1161420602680a8a0ff00c41fc507990aa1df43b3881520f141f602780a8a0f707240f850798102001c20450778a0e04fa83ac7ed0dcd412682483aca0e7146c0a55071879e108a837c2e706ed41b61a983aca0d713fc2ef8422a09701247a7504985421d0a820c3c3081540ee3888742912f066c7da47d384f61f4c1164837906e225a816c353075e0eb23dec0f301450f56049824b037a1ef21e9c3d507a61bd2812c18d10a93efe03e8fb11f7d407e3938350a03b1c442c38742a033011c7a75017916e214c2cf4fdd9fba051a807c51f088a1082806c1531f7d3fbe393862e9fbb1c6419f43458a3e106a19ec33d0dda0d127e7cfe108151dde03487768f7b09ec3de4fc980c2405a3d4c0610f513d860358f609f67122c820474f80c61d3a78dc1831f9108ae049822a917f121c7d948bd84fe403245dc095203922e604a903a916b0a2481648b380c63fba457c48d1fb91de60328778915b01ac82548a580d6412244ec183203d22560c1900e91171214812488385063f3a040c05d010101f602e807c80ff017403f408380ba020a31fc7290c7d190639486408c7b1ca431e463b8e5218ea2a9c72b0aa5153e395854e8a971cac2a545cf8df2173a0ffc06103fd08b6049822c82c702440b1440d80c61032205c0630815102603184088823018c208440f80c6103a102c06104090806030820084070184101413f80be04fa09dc05f027504f602f813c8273017c09c422f812608ba230c09508c10d8639683608aa31cac2a8454d8e5615321b3c72d06cd0d96396836486c71cb41b1488187023c6a2e8c6f90ba1172e37c85ca8b9b1be42e6487f914a2252433c8a510cd20d645288348fbf22943ef485b914a216a43cc8b51165208e45a88228f9722d43e5479b916a1e6a3a9c89d0ea5215645690188e9b22b43a64805915a21e2401c80510051fb640287ec8f9f20143e7479d900a1e72429c85510a5210642a8840906f215441b482790aa209a40cc855103121ce445887290d3222c43448259116209240bc88b102d2176445885c8eaf22fc3ab486d917e21b2431c8bf10c51fe63fc888290971fe4425482f8ff220ba404c7f91011212642488808f4f21243d3484790fe211a3d1c87f0f451d4645787508f4b22bc3d24735917a1cd245bc8bb0e6922ce4598734916322c439a489b91721cd244cc8b70e691b9e44d86e6912f22643734891912e1b9a3abc8910dcd00563ab80148ea71d4c00a47518ea200523a6c74d002941a61ae818b050a0e327d2c0611f493efe082805f1f7d40f624c903c9ff701a47fd50018e5640027c0c09b1f013dee04d8f7a9efb026c7be4467813a119a054c0970151082e034820a88d30274234446d813a11b2109c0690425083e034820e841b01a4106421180d20842123c09b048d08fe04d823e8483026c12042438136090a799c09b1e65091604d8244883b01ac20e414580ce05120a5c06702950536033814c8117019404540a3812e028a053c097014d05260338148828f019c0a3408780ca021a793c0991e4d05ae04c816a82d302640b4416f813205ba20fc06b083d10860358420883701ac20d4f5587ae3d527a4c0491e913f6607b8fd89e3f01a478f506785423fda3dec7bd04593ed60338fb4a0cb170c01947cd91161f32831c04d01493fa60728fe8814b025c052506182ea05cc6ca505f84fe03a41d882baa007062c03083112005417602280ef1e9d416e2ed83f88f2b)) (q (ReplayFast.packedGroup 6 0x3a0c1da82d50cee19c44df8e2313b53a0e04e8097013602641de83871d064264338891b137e2774050815f055e36c2741c09701323a0c1148921138602846908e8b9b5a085c6754e8385be1c041be8e6ba2620d82716ce8b1c5a0c447414e4788be152a4f0c09d013215c44f04e2982be25226f0cde102ea3602712c7071f1d249e8e3897d124e057c4e4857112fa471c493815f1392027404c89e09c4708a422f8edb1c8e0c447534d238b5e08a422f86409a43025c04d80991b5639a41278e6a93c313642b54927813a006404d80291a46092449382fd03e242644f582291be1249e69180c90052082c49380bd003202644818f4f13c2388c0a98d2093c3027404d809903ba278484c89eb0452349410b8e6e9a470dfc4af82df127e38a44af80c9017a006401480991206478c7a7820b124e344c69181531c49344e1888d13042e388a8f1c0c90052082c4af809701320bf48efd1df062237840bc8d9c9c5302f404b8019013602641b187e710b6240c694827304de196c33d867503b227848e889ea9a530ed47148f4f02a634a28f0c5f10de9477e04b80991bde05e46d651dd91361d7c35851db8cea1ce28ecc67904e5475e331822906ca18f48eac8730fd137c604b809b013236bc0bc8df0a3a707b413a51b18e5a0df48d849c382be270a8ddc09d013246ea85cc09d013642e249ec93d13d219a449d493d8cba198c49e51d18b5e17328ded1bd0cca197c4f451bd93b619744ee4df5812e02648de8df4a39b1c048e651cf8fca1f728e6c31b0e3a472e3b188aaa393027404d86630cda255c84c894ea38f009c0638144a38b032405e82d4a3871d7c44d51c18dee1c7445091bf90b221e436d85cc9beb37d40bc8db4a37b05cc0ba8d8ea377137c2c7856c8eb31d6420451b9852e073410651b79f6204e28dac291235546ce36a86e10a1546c6331822911623fac1b051af83a6075437a51ad812609ec3bd51ab838a083281bc48b0792104481b8460a35303e426450d3879e434a8d3c48f0792179c20851a58bce103a8d1c1051fa139d604a848d10a939ce73a84771ce5468614481931fcd078e10b81bb03c5467e0788263014546760cb836d02d1466e3198240a333129c21051978d9612642635195851e09848c9c1c7047d46467919162a31f19948a5518d8b5e3cba8c5c5d123133cb438e5187a2e2036404c8376a30b11d42388d90a3070e0415887fca3031acc8bfc75f114d2e162d685b31709445688a8408a2fb119c32c431f894e1d0a18bc3170db20c7a301c51707b61d0c301841ca2f710ac20751798ff21f1a8bbc60d042545d614983aca2e718dc347517181360a6406c516f853a082a8b6c0ff020a360a8b5c11b02e145a63a887689fa3017c7e85027a04e3e428b3c1bf1f21459602b8032a2c716fc8b0c7170de9457e2ee867b0151457613d81bd049608b28adc0d7018a083400e8086a2b31abc1605157832a04540a651558a2e454e252842093c7127c4f14fd583063f5409e5151832e0db414c83ac85b70db47be42d385b6030c169514d872a0bb41b8514b8b5a17327d6c5ad1f5944ee2b98738a273137c2b3512f821e05a2819c34b0681279e1a783be93cb19c439c49e387ae10724ecc85b10e1273e44d875f0d71270637885dc936b197c89c49a189b213f24c5c1ed060925c6173830492a7226c439864092730b94181491d84720dda47bc5b70ca11f36450871c8c7f16ec2dc80328aa713642b2436791ee273c1b389c10ade154c41f88730c7e26d44d0463f91ee273c1b389c10b4715bc39c436792a61ce42d187330aa620fc439883d11460d9c4ec913913c6453489d43678b461ccc31f8553107e21cc41e88a311ee273c04a80930ce619ec4f189390c820e0436a898b22960d9a2d1c9530b4627942a9883f10e624744f1865d2272276439c867b0f9a24e24a9c8f70ae6273a31fc8f7139e15cc2a9883f10e6168c4f2867f0c7e278c48e87392276191433a86ed0e7a0dc449c837d12e124762d189e50cce1ce43e6867512711f362a9883f0f9a023c049825d055e247231fc0950126197431f45a38aa620fc43991510b45233616290328b47254c89788f7139e16242c58553107e21cc4da87cd107a228c466808d011e024c2d186cd05463e144c58383229a1d1414980d9059a24e4337825c92a7154c41f8873107a45443a186fb0e12254c4f35151812619fc34b8f3113c544be2a9912f107d451e35080d88aa7451c47b89cf0aa615cc39c8095011e196c4da8875104e11f425685a8a25f21cc39c89b58cb644ba2a9c091012a15d42c28587138226d42688552a28f23dc4e78573228e26844e0514f8ce61ce28a6c6fb22971c2438e89e6a293196c39c49a191ee273c4f291490df61c244f3871d1142208c3338095011e11f4259853b1341452647b89cf0b0a13642b287470e860a8425186ab0c861ce28a3c8f7139e024404a855109a214c44da514585960ef247bc1ab11ed450e11c8652a2830b9c1b8513f85961b3289ec1c7048144ee33a893906fa0e044b8898b05ce0e5c3a2864506e144e604a8093225944de38e88a310e144d68008953107944ce2b88738a2631f9c4a9c8a30e390d9e048809501261d0c3a285750b0a161c1c38399072e27044da895312e2134416f83670fd6154a897c095012619dc33889d913c6) (q (ReplayFast.packedGroup 6 0x25e449580c9017a0064014890b05aa07c415781dd03fa3a124aac61f12de07c448581dd03fa3a1a46ac96d1256032c06480bd003200a430e86190c2a242c4b2897905aa132c4b781f1055e077425b8e8e9083210429e884111aa234449f8097013202844aa8d231391210646a884111a227844e489db127d348e0af8db28fc31c3c3f04cef99ae21e2472c1dd0ba121064208535135e06ac4724cc58cc2348a4f4c4b30d6126f64de8da908e2368a4dec47508ee3982474d0b7077d210627f80cb018e27842cc884111a2471c04c89e911d204c4713815f035626f2474c8e90aee23c24f4c0991cfe27a40af88e893d304c472c49dd8d7e132a4a4c0c9128f00a41054931896a405a494c2d5077d210646a895f126221046a148b78de60c02420c15f0a6a25342a2892923920df439680cb018e02642cc8947200215dc4208cc5116d24c6468894902be24c4494494992aa25224edc15f1263025c04c893093a719c485c49c38cee1ce24abc8a11e4924c60508db291ab23541be86f70e5a24c44ab87010e3a228443c865b0cd2198c33689dd2172276a4abc6f72392253e43c893b91421c8a49ac5bd0d461962498c09d013642641be86f70e5a24c48e48957116221e4114886d11421c7436a86fb0db218f48d8867f070e1d12498c09d013642641be86f70e5a3c9445088790cc6270a497cdf302ea3632493c37f1389235649488d1238e2784498809911aa057c7138131125e14c446a81ab126923468e3834f124e2344677894f127624a24e2c701226124ee1bf87010e5a1bdc38f8937813a026c3358661126e426449d494f812e026c69b82a3076a27144e989e90e5a253c332837f1a51350e4f089489a531bdc7c788790df62214359867f0e89274e69b80c90052082c1da87010e5a1bdc4e9865b06fe1c7a4e9c097013609d417e89d29a27025c04d89e98cf6474a4e2c0c90052082c1da8d9d012e026c4ad89d3138a19ec7fe49c59b3a0ed44e980970136277417e89c504e9274e6f88df506ba274a4e2cd9d12460ed439680bd013a025c00c80990cb619d413689e90b5e0dfc7a788ff1b5621742e583e313c227140af8d431ce6344c6944dab8dee226a69bc097013609cc137865b0cf6076439686f71a4a1b54380894f0b9a0dfc7ab4d258e5a0dfc7c74cef869e249c4a087010f9a23444958cef238e0d3c49389410e02032404b809b0052026442c820b12161c7445387bb0ebe34940ec8d3704e60a8c1da821d1bea274c18881731bc1367604b809b0596476269bc65b0cea19ec4bb91d112dd349604e8097013609bc13a82a3076a0b2c32d86751be2274c4bc897720c218dc3594cefa38e0d3c493894111a224ac38080c9012e026c014809913c225a4395820b19de25b42b987390cb619d433d867912ee25bc17e89790b5e09bc38e8f8f05460ed445088a710b21d7c2e586b908f605dc6a14cef8356236a468c34f124e23444a089bf12161c0437b809d01360e1479288a110f21ca44bb909912de07748e049bf813a026c331866d12ee42644b749558ade3a2a48dc45f1b29245624789098d2223ee424877a91a3025c04d809912aa234447d89e1122a057c0508dae91f73b6c48d80c90052082c12480bd013a025c04d88fb121226fc69b8ea71b7e086c75182d50d9611d475449bf812e026c10b817519dd242605e90be91f7092406480bd012e006404d80991b5e39bc12c82171cee349416a8621010d23464aa88fb238e0d3c49388d1137e0924014801903e20df404d80991b3a07744844d9d929e1c0416f8e6a937f0924014801903e2032410580bd0136026448d81dd129e3d3c2b889bf02be344c737491b81360264484cdbb1cd123461248029003207c4064820b06fa1cb404d890912360b7c3368d9d06c20d941c3815f1c5a24542b788d09b3b1bdc8414d439b3a36b41888db49a431cd43ce817c93a7025c04c91df1be9255647d834f124e08a439b809d0136270c32a86a31a421c0437e895493870df439686f712ae1c04337871e927b085c10a8d4292331ce432d8f8e91f7471c1a789271b5623ec4e18edb11f60df4396824913a6246449e815f13c2479c4a4491991f6270c39c86771b6236ec468c1dd123206ac4684db1819200a4105894f1c4637c24e9c249019202f44e949c38492032405e89c313a7279416a89d2938708a44e149d393a634843808e289a4319bc8f149d3813a026c04c856b0ad21bbc32c87410779270e4f089c291f7092404e8019013600a473c82291cf636c469081f1213223ec0d589d29cf7092406480bd012e0064014809905aa1ce43388677124207c474189da9cf3032412480bd013a025c04d80991b5e39e476d8e6904b239dc16a90b308ea39ea76dc2fd1be136c604b809904a6092c6d84dab869e249c1be872d0e72196c6d591e51be208a476d895723cf1c047c74edb8492032405e809d0032026c01490990ce207c416a8edaa3cb0d3c49387390cb63a2c8f289489d17027404c85850ad137c66f881751be2025c04d81731b1136ee04b809b02ea36ea6d5c9e1017a406401482fd0192082c04b809923ce24244a4815f01423a2c6d551e78cb6479638091e386fa44c63968f8f8dee1c7a76dc097013602640af80a11a4236c41258dae9d0702840ee8daa9c47092417e80bd20322784064809d0136) (ReplayFast.packedGroup 6 0x1b9436c850aa3931e0409c51b184d6150a8d1c5d70e7145a610b88cea26301a403580651a7a0a2c1448d790e82359288bc0d1004a42ca875c189234542fe8998598a17333ac673817519f533ae0bc817319d542ce3388468a14b13d439c5093884e420e27c8d56a0c341646ac4edba2d201fa767c13103fa38ea4acc013000a447a135c95904d614fc47684b111bd239633688e49c170b2c1df49599e622562683c06b1a0e10ac2168e109a0f01ac0328d09084e341a4dbc06700ca3b3a4acc72704d625644db842b085a01ac0338e531dea054427c8e0a936f14fc0d5899a92b31c9c03480651a7214fc29a895912863b6c4ca49598a6a1c9c135806b00ca418425b89b71db6256430c8951080a356276dc131210526de4db86191db5420e393806700ca345a830c94b135a019c032812d8262345a095c12d02563ee282cc42b085a3bd27fec47b1b813e2633d87389e631c341a58e829e0b0f0c88b4e8980d601a40328d3d1d12086c7564ee1929627340fe891691eb233c47a88d69db726cc4a281fd12253b3e6f28d0300ce0194754c14f1a2d37960a981551bc93a9e1028787027d3a8e27b87389a3f019c0328d1f029e343a74bc15302aa37aa135c72704d523d60fe88f49d1702fc06884c49cff0984168490580d2019c1d182ed068d09ae06880cf019a02fc034806700ca39fc3128539089a11447458ef91e0a395c75d8d5d1cf216644828219042e3b9474c82d504d609b46ec87390aae11dc7814e7f8a6a034405f8e970c3213140358eff1cfe3a7647a88df080a238a74bc0d1019e033405f806900ce01942658f051cae3aec6ae8e8b0b3239e42b889050432085c7728e9921620b52482c8cf122604c44824e9580d2019469c8eab04363a1a747c219042e3a32745c0651aba01a475d80cf017e0b6473f8ee50432233a742c67b03da270417f4e8380d2019c17283429cff019c0328e5702a6357273dc06b00ca356410b8e9493bb034405f89dc9cf301a40338399067939ce3b6881108561024003807e871b06141c64e6f84fa3f22736c74f040139ae37786f303ad39a612382ed06e538b60ca851f028d38a60dd82b385160802022c0450565388e02590929beb3d6c20e4df3894e10726f8c5bd0cb1378630091aa9b7f0a5c0e682651ef619c416a4dbd87a2119a6ddc7130e8900fe01f8287037a094c3a987c1045936d614080e11fcd36c62af81709b573e641054da98a8e058a6b3c189020a04fa6adc05f03221dea69bc4e11a530f7c37a4c678ac23d0a631c28304092fd608c8525029923ee3a090591acd1f1e0c7813e856703bc04342ad80c6179c04a8637037e0ab47e4820111061ecc15987f90d190ab6156822d0f8e3f2c3fc877505721a32156c2af055a23ec34646d78a621b5a5dcc4a30c920f7c23446d78dfa1bfc38086fb16de318c36b8c4f0b0a1d1c3a18955070e0e8c33f86a317ea2ee4633837b0ade1bdc33086d90da61b5439a88b10fda21b41b1863b02b211642b446d78dfa1bfc631870116de1b6436b86d30dee34a45fa8d37070e0e8c5dc837b1b5215d43a08d5b0b7a36ac32d873511621fb441c83610a96088c22c86589b5716f436c86d72236194c22c82230a961fac1b04da98df61d0c33f86a318ce1b4c36a845f0cc2368e44d88730c75356e79c8c669a6f1bfc36b86fb0e021bf46948bf518c62dbc37b87470e8a15d433f86a31a6e2ee41768c6706e20dcc11181591e523cc46a1c873107d34de633837b1e7134a65b787e387321f8a691c069041a00a406c4cd1914221642e54cc38e560b7c0af8f8893b71a744dfc70f0e8525e626b89738e321bd2495c66b1255011e023808892df16bc2e549558e260e643a3494189be15944f1852e92570f9c2e548db85d6049418248d58d0216cc31d43ed87da0fd401948c5813a026c85248419dfa35842148f008ef314e4315445d9a723ad42148eb684ab093c12a8d9d1a26116e29f862a84ab093c6ce8d130c510236485808d03b2093c6ce89791282027404d8d1312de199412a89770cea195432b867f0b5616f42e6897310ae1c140fe88630bd9095604e91c711a2236c05e80191e9e095422f877884ab39540a98d5a811b236c4628941049e23448e380c9017a027404b808d0032026c014809904ea1cdc33a820b12163d3c4bb825505fe1bcc2b5896908be3ae410b8d5a84ab3a5c7438dbd1c5e34bc22e845b03f207d4096812b01ba00dc7dc424f908223544be824f11a2250438091c712aa0e1c38e87010dee24ac4df809b0132228444f87db04aa21e439586df0e52334465f8cc306320a0c0df8189020a1e5212ac9791256032405e80970136242c16a82af1b96095476749559082093c4bc88d1128224ac8e380c9017a00a44aa890a92db43ac0404955855e082c16a89159c963aac1888ee08ef327844b4424f91a221044958941238e032405e8097003200a4105890b049e07e40fe89730ef2184c4b781f103ba34bc6de80dd1c5e0264736809d1d2e25cc35688c5011a062434e89151d39093e495809d012e006404d80291d4a370475c824f04a63aac74386cb03e2176c75d894988e23ad246ac8411256250446880190052252429e88d512e6255446a89731256032c06480bd013a026c4bc890b05aa25b415781fd1d5e426475189770d5618dc758496d92de)))) (q (q (ReplayFast.packedGroup 6 0x1ce448086f70dfe2304071806b00d2019c02d865b11f63c347308ec519ba101420085030e3a229c44f875f0382277c145827d1e261ad435d88fc91f7196c37f842b0e3a228444f8859106246cc2e588f30bb2033c05f8017004619dc33d867311fa028c46982410966377476e82531d3d10d6035843509f23c3a21ac0e307fe01a4033805b085610d4298853d09f2238c46089011cc6337c6708efb1d8e101420086ff0a061c7444f81c113be0a2413e86b79e12439c776443589f23c421ffc4f900d6019c1ff842b02a639721ffc3ff02a639821ffc5a502a6398a0e1cef90b4a3bea059c4cd194a133413589d70d6e273437e871d11521d840e186f71196041c21280d1017e01a40328cb909f223b427b8157086a109c05991eb1a7d02ce213840307fe09ac21280650bce47ec02188fb13ba02cc6be48fb8376060c06880bf00ca35fc65884cb0d96354c074821511f502ce212806513ba34140598d50886b060c13589d7139a1bf438e88a7102e100c465842500ca016c69d8d6f086a179c0758d711a0a353413e80bb0fe609f40c187411ac60c4465dc3b1072132e626686b7139a070c083842500d2019469c85e71ac227748498d5c8d6f041c27c84cd020e070c652842501a202fc03286b71aae109c8f946b7899a041c652842500ca13dc35b91f51ada32e425989d49973019430989cb122e0bf469881dd1266329e33c87388d6f09ac21281070a8601ac38a84cd038632944eb80d1017e01a40328427194e132c4ea8d3f0e46229c3af8cbb0b6a245c308867f23f6085435b4ca78c2633e20e1c1c3020e329c266806b00ca35a465c8cf987ce272a65dc4250c6132e60358065084a034405f8cb9099627542598d74997313dc4e14ca789f2041a0e1c4cd1949041e083806b00ca34240e18e1900ce37a40a9806b00ca342468380691c061094012801707f2176c8b48dfa838701ac0838e1b0b4a070a28cd089098d070e266810700ca01ac68480691c06109406880bf09961b2c6538e08820f041c266842503863a2c28c4ca78432245a28cc425085210ac28c8e14994b23b403d89168a33009400b851920b637f228cc0691c0a085c48b41c3884a041c214842b099a019c29881c30b4a383439380e31d2e32e465d80691c0a38340338deb00b6238c4608901080a140c28484010e3a227c0e089df05160a2471087411c1d070e29880671c3e37b470b815301a202fc0128017098e0fe43098e9c820f041c0e1853704d5070e26680651a1e041c27f85110a3214c40328ca700d233fc0338cf9194a109402d88cb13ae47e46868d07090a33ec07592031a22070c2ef8d051a0201940348cff122e18b410a85db19f93416360862e8387232c0e189cc99f7019c032818319f1070e0328d031a0a329c0348cff00ce33e4652805b2406481468882dd23c1041e0328d0f099a10948d8806500d233fc0338cf91a06034402d81830b4a34346838485084e03ac3938107080a140c28481c31a0a277c04a80911a1633ec802c5611b793416032806919fe033c05f828b051209f46888d05200a34024efc18301761dec3d18fab23bd070e0328d030e4e329c0348cff194a06ec0e181c119fa215c44f85db0b9e1c744ef51df83060814184813106a20ebc0db41c1838607043ab410780ca329c0348cff00ce33e4652805b119226e490191df05120c447f38fed1fc600440838109082217a42f29200a3bf01948ef8d10a40b3f9c7f1841100220f341e58fed062a4802901c5e705163f9c7f1841100220f341e58fed062a0c3c900c71d23ff1d5c44f51df8e823412266c0650b3612c426691df23f234328fec8111fc63d8c7f38009027547e62128e8aa3bf166c26684b123be01940358d7509ee03442cd80bf084a47aa8efd1df099a12c48fc91fb884a034405f806523fa019427b908923f547f626591fb85fa34d28fcc4b1099a109406880bf00ca47ce6ae91f3099547de4248690a3e316bc32f85cca3bf13348ef4d3b80d2019427c8d3aa3bf10947458065096235f4212826b09f235b41e1804309ee477c0598d5123df32b439c4caf8c6218bc2da85dc995b033c05f86c70c6219ec16a40b380ce019468e818300d234fc0dd8cad195e085407480b311f5477e0d588c091f709f402d87750ef639bc3a88fab0bd21794083810903fe1d5c095889f0e3a2402059c06900ca34fc13e80671a3a060c066805b004202cc2498403091635fc1008d7b0f561ebc3a887f3020a34b42b0817106a623ea266c4b1084a01a403384cd09f213dc8ef91f1085247d476291ef1cc147d606880bf23d547c627b91f0a3e713dc84451f1a3e64224035806900ce47c28f9c0d1017e01ac0348067099647c67668e6523df085c8f6c153119d477e266842523be12c48f6842905fa13dc06880bf00d647ac75051ed899a109427b84f9096247b426682fd23bd47b606880bf1d3e47ae84484caa3d3206c3d551e58b5a172a492c289205d1336258842504d6034405f806b124a3864265806900d6380c70c86cb1c120864266492589621094012801708523a2c70a83f900d2381413585db1bfa085c266c925099a1c8a8f1c1831b01477e258842501a202fc8ef84c51c19477e258842500d613e474591d99dfe474e2148ef89d2b3a3c74a4db982f205cc6dc4cd18e4616bc32f8cd08db3) (ReplayFast.packedGroup 6 0x32c67c887c5235932ae18491508d6f060c07f86b71fa61e840db8179075e40546e646b7886a1dfc35b4ca9811e02546e244018306038c07f8fe9043209f43b3876b0f023ef444e84050802449a4efc4f5024610a42158015017e005c05281791bb9070e00a8121136e070a4eec53d0c61257600b91a307f1070e03281c3084a27746ae8123084e25746ab49dd884a034405f84c50a62019403381c31a2e048c47185070b4a357a420c6c70e71070e0e18079119d070e091842b002a01ac03480170046070c42091d91d76404c7f48e991dca176c27a90b103e1210600a81c3024610a421280d1019e02fc03488411d6a404c7f48e931dc6402c365826d1193169c2654841802a00e40e1807d084a009400b884120b63a52420c0d1017e42d20e1c98f03851d6e28388e2886b0644283813a83871d9c3c08123085610a400a80671ca203fc21a81c30a0e227221ac123085201a475a842b1df21dbc3ec8767100a3ef421280d1019e02fc03580650046132c4ee86ad0d96210477184930bce0a0410c82bd0eb61a34124919b1da5098e39c86c705a9048e21a88c9002a055407180cd017e01ac03480670042005c0bc817302463b347328ddf1d02060c051816904920d4c4ef8fdf04c63a8476f901303760a0c81349df804203340b4835300ce01ac73280691d9a3bbc4ef8fe9043240bc3b38f0b1fe646748b38ede824700540bc806b017e019c00b8123014a3692091c01502f201ac05f8069002e048c0528dc282470054464842d02f205540358425137237546ed872709ea47bc0918dce93bf01ac010827d05120a0c773919d1da110d621280d1017e1314066802100d600544dc8db902d615bc21287390b4a10d24dcc0bf2185232600a806500d602fc00b8179014a33ca266c093037e1d421ffc8a70e3900564dc91f907fe263c0358065002a35646ab84271ab900564c783ff099a26e400a8575084a01ac0338727119126e600a85750ae61ce421284348d6b019c0328d19084e3472266c0651a0e343221ac737099a16a21ffc42500d601a41ff89b9085a10d47018ecd09ee1ad221ac43513be32a42d3c5a70e7132a606889df017e109426249df937210b41ff806b1dfe386417e8ea1042e277a652c3111129277e033806b23da399221ac9b9085a0ffc212843513be01ac2668e18886b26e4216898f084a034405f806b086a47624efc015084a1c9c26687370aea01ac03385a9119323242a149b987fe263c00a89b913be01ac708857509ee16a24efc06b1e1a019c72e859d02a623b24dcc98f07fe01ac0338e5d02a612b477a842f0e4e205c48087bd914e1c8a28cc53111c50ffe2158429131e005421280d1017e019c4dc83ff09ee1ef447185070a311ef62128015131e10a421583ff09ee034405f80670f7a146628c8e608f7b01ec4dc87bd00290ffe0338de70a0e0ffa4dcc42b0852263c00a842509fe26e41ffc49101a202fc034806700b638546f38e011d16131c0c885a70d960ffc7038d9102a6023c45a49b9802a15d40358067119313b4464498f884a257600b8025120b0fe42eb90a491f743a440848c98e2214ba45ac0e5043209f442a8fd10ece000c03e47bd8a0e244a323c1bf1f91161e141875a8863085c86e43ff802e329c3de41078f5a0802059c2151cdd00560598425002a00fe2d386b4802b0ffc0838065002a00fc6be842709f235ba156c0cf017e0b6201fc10701660ffc00a84250b4200fc21380651a76420c03380650e7213e468c81830e4e121403284311a8a0a0c2c386470c621aec88b86c71ae235ac1568d4c8c8f034405f8065004a005c33d80a308d233c42f1c4751ad510c60678023086209042c3c6710ce618c2218c67b0cf218c201fc0b30b421ce400a83ff00ca041c6ae84f91ada0f0c0338d1d01a202fc02d8025002e10c417e80a51a6a33dc04784771af615842348d2d0c66190c32381051afe00fc6a4430f861e35ea218c3ff00ca041c27c8d6d01a200942338d7b017e019400b80a5061f11dc67b401587fe01ac0328d75061e23ec1ff806500d6356439380b3020e13e400a8d68862b1c4c482401580ca01ac6bb80cd226203ac0338d1b030601a469e8d59019e02fc02d82fd222234cc69580430376024408283150dfe1c74453889f10d220c428584d309a21d4c00a88e71fce3eac0988489040a46cc2f54315920204c40d4895d0692263a187c3ff00ca01ac6ac872701660c3c29889b8861f23ec1ff806500d635640598d7701d6041c0348d3d1956019c68d8ca900b622d418a830f06221c746b288a1114e205c21885871192238c89887410e7e35e424485e311260f1c17e8d33008606ec09545e380d601a42d585e30c2226ca45ac06500d603ac0338d1b030622d46b2806500d6019c68d80cd0042161c89887410e7e23244a28d79120a12240b88fed020a34aa45ac06500d603ac0348d3d00ce346c06780cd0042008c1c38587128a36ec389890512ce05c469588b506ba120c6a38d730c9a091a47dc3ff00ca01ac05985851aed0ffe059842500d6019c1ff842d085214c429e85730d6a3c5c73281531202238c37f871d113e20c428584d10b0a239a35ac739099b034405f84358d8a131a1ffc0b3099a041c21a85a500d60ffc27c90591df10ffe08380b3099a10d42d285a107fe14c429e84f911c6)) (q (ReplayFast.packedGroup 6 0x3baa912c6f7129d488e3af8800a26b1bfc89a522181aa131290fc5751f0148262599208a43b138479d521b81ae0a6c90b5219856e34ca90bd1090b321d2290ac70f0e89484e2708edea4231284235520f855e1aca906c4e10de9482e25a9209855e34ca903c34b1f29481641c854ca407214c4464f7f89a215dc7bf52018aea18ec8fdc67f1f0147e615882af155147d62508468a3e719fc3a151ef9f0e3ca23a9c1bd0ea61f047c85167838e459a8f6c5750e8547ae388913ea34b152c8d28550a2c316d48b051dfa3fe3e5a8ecc2af139d475e15583b291bf005446f484da00215dc42651b38942128c7c051a582b246928d8c5b30d0218f28d2c5751e15468604c809b06e9466e26b8edea32f03142cc518985e60bd4019517781ae031416a4f0b9e1644fa8b4c3970775459e147824096d31bfc3808b68a2b30dc46be86f4a27f0e5c3a35137916220e4794513187a211a2896c577109a3c72598c6611661449e25a84b1185d443688686630cba2cd2890c4a70835447617683a306e5445e17683a306e1444633f86b2a21b328c3348b32a2171c3c4ef4b318cce19bc5985027907a20d641a8f7e9c1f20d441e4c999c1e409a593cc990cd219945934c99993219b459851018e2e21de2e086f490eb0ddc1b982990481209e43b88750f3a209c1c29100a2071c5437a505b8cbe416a880c0a108fe05f41f1812109f943c6176839f06e143a62b884d900ae014c27e50dd85561ff2861c679227d1d763ae871ca1830bb41bc50b58cbe46244b7509382d60dda841c20b0c213c5e78b846aa0bf0774797505b8cc62c0a817cd930a0e3662813c3971ac9402e2838d809fd302cc6c34fd58e1a0d3419f4fb390c6227a7d8c71706853e0638487429a530f746944f1781ae031478b4f7b85da0e541b94f338cd619bc5934f1785a23c42789c67f070e1d22788c49709461b32787c4e702ce159a785c6ed1ee53c2624b84689df70e8c77ac7130e8d35966b287469ddb00544cd4eeb8e5216bc32f8ee79eae17326d1c7290b5e197c6d14edf8e221bd276ec70b0c213a5e06180c51d2d3b4e0d781a914b93b4638a8610935300544d44981802a26024d1c01513451fae3f583648e3f1bfc38f4ecd81ee021a763c665129d3a8627080329d3f197c8964d7787461c4c3a549538e1e16d430846d192a61b3c36886411a8615424a9c8b112a620e46bb4e9d8e1e184274bc247006211ba46ac6fd226e235274ac195022a05aa749c1d90bb9383e1cb8e0e9d0303e416c4e7380660bd4736c4e30de9399638490de9cc7197c5ff4e61979a463c5e44e5d8046033c12345eb880a17aa716c6110c3a106a710c05f1fa9387e3328f8e9c371fb41b249538e52254a70cc9d90b99327632e8c9c9c2f06ac51a4e11839a0a5c1234e0f8e921d1c3878d0e9c131c243a34e079946199464d46038a3a180a702c05722011efe0c587be920b128c4824e0381ce39ca6dac08f1b6938061be91d69bfb03b48ac4dfb80c246826f5c199221537a60c8911c9bcf0a148904ddb81ce3eca28cc6750a31133603084cc9b5306346d441e38076078a6eac4932349373e07c919684570a1411548bf81d622fa45ec0e9117922ee24788ba9173122c45c48b3850e22ca457c063115d35160e78d4499f3015c67c475b85221d6a66ec19919b9373608a8e2c91ab197446a4dc3853e45da6d8c1152205369607a90c091ef19cc47b4cff833233fa200c5f5080124de33789369aff06648864d7d8c963e026bdc2971e6535e62f38d0c9aef1b842a84d7181860314120803108d135be2528517211d35ae25a859e9acb1bb41b84d6385460ef26a9c1c5041535461cb87449a9b0e646dd4d4983ba19b48a54d4785220842407c80f0002003488a4d458642083a69ec1c5041d34ee42a800d081134ce35c917f0e4534b67d8807e9a570b9c1b94d1981e6029a688c24b20bd343e251829b0c9a1aaa686c9591cd9318e0df8c629a17163c89c4d098cce19843358c989a0f03d416c4d0586ee09847bb4cff823a36c267ec453008933ee0dd828903fd33e61308cf78bb633ae0e381f0995b15bc4f4c4d90acd277e37a83d313731704019498f879e42424aec5f91be52416326846891fb07347bd475b8bf6084235bd0f107591ad608a8ff48b430b4433c82d88a3308e413844018dd21bbc7cc82b3852208320e1c08b0112031400f841a824719ac2e5403f8bce0aca00ac015024600fc21280d1017e009400b84c5120a070a01fc425007e10940918015038615cc4ae41c380ce1ad4214842b1cc100563ad81c3024623f4214842b131e1adc393842500d23b1400a815100b6100428c8eeb1e2232b42d087388eb7048c47e898f0d6e00540a88121084a1d6c26b89df09f91ade21280d1017e131400a88fd02a2048c214898f0386033c034805b0b36169407185191d8e10044dc86b68a33005447e81510246141c28c48fd802a053c4c78123002a109447e875b0242033405f80650042005c26b84fd0ae205ac0528cea8eb71d6c2a148fd838623f4393890091fb263c09180150242109403580690a62238c74e85090ae613f438e86eb0dde229c308875f0cfe1a7435188fd11f219744f4475b8eb609aa059c1bb016533ce3d5820099c31c9c318495d804a257266fc5a50a8a166266ec56102d532e60c180e91fa1) (q (ReplayFast.packedGroup 6 0x7ec4eb89d5021203440678f3112961c14770826b0aea38241c386ab0cfe02fc2d685ed10ca21ac42c8763231e352418c81d912660b7416f82ff12d60d3c16c851883f727544e681090cfe1bf438e88a70ebe07ec4c382b721e907ee08489cd0dfa275438e88a710d219fc4508e791dc217b444f87db12961b8c18c831d0dc21b6c41d88a30dee23b41c3894b026226b438887470aea163c4dd854d02b234ac4b583550cce2262084ce4d03f6275406880cd0dee1c6c08489cd0dfa1c7445088a7113e21a43ed8d4d12963b846a7868113a20c3418c82dd05be25ac1cb8f73242e1d242b088f70c510c364ea868113a207ec6a6894b01a203341c387452212485c3a486e9135a0c3433a87390aae1942186c9d5019e02fc035806900ce0b5449982af1d5a38e466585e10a060c344494d4f9a9a3b844a589cd01a203342f686290dc616cc18c89d1070e23dc33992170e9224f62ab87388d0f19d48a1410993aa00544cd806900d6185c4e586650dee07ec465806500b63a743878d4d0b561bc42de894b0e8a27443808387072e1ca438e8f2f216a25ac72e88a1114e227c0ec81df05be1d7c3ed82ff0632224c8e683b5042a07e449e83c7021234cc35984cd030603ac86341fb80d201ac0fd89531396275400a899b0c3a275c97592e5129507ee4ea8987017e033c16c88cb139a1a1c6a789d70c5e1bf438e88a70ebe07ea343c6871c9b275c6a7d21f04d51a1e4e689d5017e033c16c8069130e0adc758868113a227544c389cd0dfa1c74453875f0f7600544cd80bf019e0b6415b88cb25da272c2db867303f608742268e9283f7005415b806b00ce019402d81fb25de353c7268ef108a211343438eef1dd2039c0c18153007a3e7a977c5e721e94bb638d85c90c514bae4ea80bf019e0b642e4871b25d62744314806b00d216f474e52eb8e020c24332871b00d201948c692e983b20d4469752e580d601a4033871725ca18443788347070e1c8c45583151a9a200c4b58987056e4b9e1bd83b2a5cb19fc97189871cf30d2473c52e38cca1c8c15b9180a5c3183493e4dfd850237f26f5c49b1bd5379e0c58de6a53f053c94f52b58ce24ad2933c65f24cd48e632f923892df197c4b74dcf8882373a8c8c031232104ae02f812a8a931cac2a452df85e60dc27e6c05f1f9944660c29118a3fb017c8fe4fe18bce469c7f082029f9f179c7e7803ea53f060c94f52dd885a00f403f51158f5e1db403e80050401380e0a98e0308563d8c44e801100064452875c09121d546fe37c91bea5b70b2416180d8a59315bc96452d98e121d0c1508e08a5af0adc3fe52d581f20efa969c2eb06014b4639692cf86fe21e28a3c69f228d4b362b98918a5970e741cd80d8a59316142d452c78cc2199c65152c584ee09d41618246a587012c04452c18ca635ec30852bf813202742b552bd85de39b295dc389076534560aa814f1a294ae63c887688c17182c37a52ad9d66085c6aa520d8e324832754c27504ee0b141234de585ca458a34dc69b255a1b3212dc22904b5340e6f28ea91a05277e26b89dea56f0fbc26d84fca56b1a5432952a1813a4a82959c19f06e54ac605e80c905a14abe1478242a54f035c95352ad851e0a5432952ab851e08fa910c0c124414aa60ca8146a54f031416852a585ce0c02951c19702e14a861e880328fef0e3c34787f90fed4a7e07f813aa53b0b2c13b529b8532091a94cc63704594a5e1ee8466a52b0d0c19f819b028d48764b98e6d2439475e1c091d6a52734bc55c5291853a0832947c4a508393f7628390ea92e70b944b9433d9fba0cf2946cf1108d54a2e38b82ef0de949d6436863c9d1f0f3c9404d2fa4ea34bc7478e86a5130d0c943c1190de939b638c8e6ca50b195c34d823ea5030ba4175803285df0bbc940528386461bd293bc5150de949d693b9274a5030bc4019527f89361312486c015121949f614f820c916b018445a527b860e0c141728350a4f3236c18282e9006549de10d82151a7149d67558e8f1a95203e031880e8223044408986f4a4e71c9c77c5271837e1efa66accd5139d49be3338f8ea4db0a5416c526b8e7a1bd2934cbdf169604c45184bf396aa28dc0988bf2925b00544965187879e107a25ec4bd0982461a933c5af0c7549961cb8370a4c71be476345eb8d0217aa902d205116148de91b825ea4c30d3c1dd525f874a1a843a2525d8b121d2292dcd431e511c7e37b871ea4b33e141df51378e5244da92bc7150dea26e62df89b8a4ab1c04927525383b24932928c05707f200c40f849df8e2a277a927c5af0cbe417a926c7bd0b9947ce2ba91f2a497015c27e52498cbe4632923c05720f5138627085bf22054746158875c8f7b21743de42518cda1be4128887911623bac442886d0d66092c91c4257896a1ae2128c257110a216443791d104a248e2796cf2d0e4532c613d8cb0a48b03b435782811f41490e33f863c9e5b3cb48e8524186a23d7291fc4591d3d48f603d8220a47702ec423857a9c33014c82842578b5e1acc12682571c3248e2593cb270cba198c32f8b28a47316bc31e4f578e523d5c4b752378f9e2182911d223076548d62d987050d0248ce0fe85ec9c1f383c286523189421662917c4a31a5211ba916cd430c7548ae1e983f89e671984799502789a215dc8139000a45343bc21152278df2) (ReplayFast.packedGroup 6 0x499c33f87450c220cbe14e832f0415271639b84fd14ba19f42de86f5140e298c0508385138a299429f8a4109860f9c25990811bb9271617282e7142a27145124f59824e00ca4e8c9d10866297430d83e7148127464e885bd14c210cc52e896f10ba229c30c872314c933460ee89f493a3274430c8a6493a310cc52e89d10ce2298430d8cd093a310cc52e869d1eb2281c30d89f5260a298434a86e313b61c3c4e88eef0c224c1e28b8f5493a31f8437182990d2a186c7ac869d13b61c3c1d192c1047e27447aa530583ba4aee3de91f09eb3276c2198a5d0cf2186430d8a651eb24bf46688a609eb3042447886790c3629042198a5d07ce18643f089db033e1a7490c88cd0d9a49fc06180f32576298434a86e3047208dc512872d260a28cc1bd827703b23d62982c6790c361a744ed870f1a9a382c94e908303d60bf463383d71eaa0bdc7b88032a5772994668ca4107ce334290cc4330cd62972904cffb1f36155617482fe8867184c531870f0c2e185452089f514ca482439188a1114e20ec3af8433099e1ce433384b30d6219fc3a185750aaa29542a5845908be446c530481785ca0b9c50a8a2506f64aea219c5b50e1e1bd416e861514ca27d43098a630c2e1c8c44f87db114e1d7c40b8a410cce12cc69992190d6228cc33f8d4d0e8a28541c3839b0e0236ac18c895304320fec21952099482196c33d9209140d4af695e8032a6070e641dd53018d463e0297fc7110b2e1d1a97ec4a90942446a959c1992565087e0fe821ea5f714ec1fc4d1b80ba017c0318d1aa5f30174072827b01754046863821b202123961f388e4a5ef3e048538f8ca5eb1bfc2bb8f789c8f134472343758cea08e41ba83710de2046c66e8656a56b16f495a52f38d82343a34ac695223536ce0bc8db29b5b05e40b98dac9af3124c6bc52f1830a03ac3be52ef8d5612a43a352ed8536091a975c70503fa23b2974c49908411d9679083890ec94b9e96587469b6f05cc0bc8db69bf337e46c94def9bde361a6fcc1751bf137be0ba8dee9b6705cc6d94fcf89263f3a4d2c6371349251e4a380d8a18f00ec86352e5807601fa971c7a30fad4aa610c9114a4730844106832b1f3148a6082813aa43f46bc11f5005894240128e6c5450af947062508dbca31707348a1c5fb041944c68d78f7ca023404415d50f58e3618c27dbc27f1f6d438e2fa86f499c3176c6704dbf9b7e1ce2863c21b00f941de01b807ea0bf1c0437f8b58a0a3030406a84c6a043125c8984f1980363c6268ac2df06c534060ce814a922f245c68a8d009f3f0a0c26643d59b1636141ea8d889e3300bc1fc414f829e3632788c09304f6092c7d14ef181ee438a777c1cd052e082a776c11525513ba624f83d708453b868288edb85ca0d2402983009d6300340098fc89d5b1254244859e919719cc4654cf3892a1a4a266c4cd19e53a4e33c82709d1315bc2c285669d0704340a44e4d853e084271cc19b0295342e2b88d0a9bdb19946f5c6f923821b543698ee69bc71c443a1858f1a9f128423346999e221a643284d1f8d32194a4f4c3491f29275e1a490da8b6316bc42e88730b6217324a7c6f70706253a4eac66b193527462938523235d273602e90209397180486949bba54a3df24d6cd45084648a4018832b041d1e1607b8065033e1e124cdc09b052e03624c3c48b07921022121c243047e07543284975822a33724b5c19120ed252e2d2927e926703cc24b80a5003e119a48bc15502a6378a465c5b70ca51b8e34b86528bdf15c44f445ed81ca02022e5c5bd0d0d15360338d1f02aa054c6f6435581fe135428643158e5a1ca44ba42b982be400210fc2df0631042648b8109043e275c00a86251335087e15c89cd0dfa1c6c08485cb130e1c74453889f0f761f6c10f82a30d820c544a58ee11e3223b40ec924112d50c5637e871d1156200c1aa421f843e0c542e5898712d61cb41bd854c8b9f141c701454d802a266c084862113960ae44e686fd056b1c7445186f70cd6226210fc6e30212153415c89cd0dfa172c38e889f0fb6261c33c894b1dc223b44b5821f070e1d143a486cd0dda42246f58372843f0ae44e686fd0b96261c38d871d113e1f6c4a58ee1114e21a400a899b021218844e585ad0bde17b424988a10f762164465806900ca016c18c831705c60b8497485cf043e08741e1803d054a0ad40958eda91db0b7c1c483188dc700544cd81090c42272c2a682b9139a1bf438e88a10cfe19e4370869713a11b8632f885910de452c2d8c5b12471172e00a899b021218844e5866b0a9a19e415c89cd0b5a1bf405f80171e5e0764052929c8b63076411182708a9b0ae44e680151336042431089cb0b5a1bf4499866d20bd0d5618a8dbb12d60e1c973430d8dea13b418242b98212005430d899a83f71c5c7414109861a272c0fd81090cfe27542fb8015133618744eb82b912963a0c1a492e3130d0ae64ea81fb002a266c30e89d7061a272c33281090cfe1c0438e88a1114e21643af86b311da0ae41aa82a303b2085474442b993aa042433f86650e021c74453875f0d621acc450886f03f6232c24282b90d462744238926685730a9c15c87010e3a227c3ed88a110b219948c585cb03b6077c10a86e30b6204ac18e4355a3e21a8c4e8430d83f6185c77641fb83f6275c00a899b061a188c4e5430d939a))))) (q (q (q (ReplayFast.packedGroup 6 0x385270ed1371c3a11dc6cb513788f611c46ca510382a604f2880c4a725c218340188422a17f18443164da38126368a83fc58921bd41be24a8854a09b0c244595043a37246d413a503f850e45ca81dc1651a553e2e7e891fd1eb300442044f579d763af471d8eb71a72121c2e749f586ee065c1b84559833215640b649f193e206ac0d48aa893e327d40d789f09e73046c0b44f2d8096021a790c0f50115155e2ab91c09dd7198489b4e6b89ae440a727c72d0e5225da3b2c37d04520ac43b24df99e4a3e2c7904daf845236ba6e4c677227536be04e8097013602640508dc91b5e117c0af8976918b196c46291bc92d31cac39689689be30d241cc83409b73117c330922d0a95368e1428fcc9b3b19d44624cd18df2368a52ec09d013637c23e4c25b045249d43e44a558cd2460a526c1531c9d274606580c713c214f429a8598939f36e46fc49578192031c12783ac927b2054978493b81360264837492b915e40fc6d448f18e52198443c48778e1e21da477c09b013a4262475c2390a32239613a80f101492206394865d1f1d21ae2c7903a90bb0e1443c4833896a29923decd9d049d1ede07f819102751d8e3b1886a8f3b410c4c346d5802608022e8c76700f9143e07392dc8a17197c7ab44d58b2a437a269ced1082e18c2219c239047a07c2217c70524650dd61a79168826f0dbc6bf9158813f16f4351865280e71b5450a89f5013e10bc4e88a63243210cc52e86f90e1e177c03984d70f3a29941a887011e4a17444508a07226621bc52a872b259e28941738397228208e437a8745044629842d5924280e71b5450a89d114c610cc52e89f524321c3c2ef88eb11de29343838375140e077415785d114ca14fc52087bd0f6e20cc4428221043a01cc0fc81f50e0e1acc35c80e7085619fc24487430aea142c28784d509a604dc7dc47bd8bbe10cc52e921913a2298c4fa86d5142a1c1c1ba8a070ba2299429f8a4110b223922e8c2af03ba3c9492788a110b217421bac6d5142a027c21792190866297437c870f0f3a29941a88f25114244cc41d8a550e5613449678a25072e44fc8d2837508be29823cec9d114c610cc52e89f5085e486437c853f14821e7451982b7070644cc52a872b0966273a3cec34f013d1b562198a5d13ea027c90c86f911e2042436a81d903ba281c1a5834905ca49ec532879d149a1bfc38e88a111b6049c8c880332202082426c8e6b14aa08d439592cf14491e7604f86d506920d2c0ec927b11e20424172897911b6049c4dc46d5886629744fa809f24320d2c1a48a6514663cb44e88a63056e10cc52e92190bbe1ef42e8c5d10b9a1b5438e88a70f761d7c110821d0d661ae407392dd051612243b388050d25027e217809f0d461e7453087390ae2117c52a409f885e027c3788739099b13dc180409f813e29947c68f81033e10bc2668edd0a2e129485f44cd885e133488d8a61013e29947c68f810aea1c3c2198a5d0df2216c172930307461bd45198a25099e0dec26c8f3914a9216e14e8f9d0416073c17f44cd813e299430e870f085e1164266879d1f024c1c42d85bd0ca63bbc308485b813e2994387861d08b21e747c093071f1a13348d983ff102e3b742df8468902f0a746d5479d813e299430e8a410866297433f86a314c216bc933887110b624aa266c70f05ca133435185fb0be248bc19f928906861bd426f83ab028d133604f8a65236610bc7c084cd07fe379449e846e87ff0f742ae846e813f10bc38788f10212027c53085bd0d46194c88d83ff142a0b9437a83dd21b63e5402981c7022200ca266c5bd0e1e0b9437a842f0d46446c3a192fd0aba4a5a1ffc42f013e2984351911b0b7a194c2198a5d13a2298c90c86f90e1e0ffc51987430e721d142ab839714aa28944ab872b259d0ffe38082230e3a22843e587e51e42289411c8f5d140e0764440409f9276027a085c33f0686066c9448979028d027e2198a5d013e285486d81d92575027e6688a07144a3bac2198a5d0b5e1ca431989d114c610bc90c86f90bbe0ffc42e896f0b9a076402182ff060e0ba4090810b14661ce4962809f0e6a1e740be815f0ae22952085c2df0e020e2438e88a1113e22ac3f288930fb6200c7908d15078e23b440b827b037e042c15b84cc87ff1c041ff4eeb92760dfc512493b886629742d79219127621644e285cc99a30e142198a5d0df2334477549c583b23d7212dc37d04b5217e8d78240865f1bd43088f99065d10be21789d1086623c408484dd09b6136426b86f30dde1c3c276830d0602217c351867d03ce07ac019485f8e1e1d143a1819f1f8a41342cc442fa43210cc52e870f11e204244e2842f14ca217c1f583f325021bd488585ab24a6236a42fc9d1086618c4217c9c5085e015402b8818885f10cc4e2853f1bba2744261870f07f200bc1e989d114c614fc52084b307c613e429a8a4d05ca052421781d910331c9c183442f85ce289439682e5142a1c1c16e843314ba486437c85d110ae217c40c842f0e4e0c1c0f8867514c216bc3ab85031cad377600e907e938b1c3c4e285c105d21bd24e2c73709fa27442198a5d1bba04944e24ddd94c614fc52084c307ce12cc93949c58e6e13f447881091eb210cc4e88a650e1e48644e2867514c216fc37a86310b7e10cc52e870f082614cc1f08a4d08b21bfc38e88a110de) (ReplayFast.packedGroup 6 0x9ec6c585fb26954d9e0cd814c9e5b3cb46c4536584fe0a346c58d9b01f21274818535f9dde362296fc4a11b31039e20084850522039c21592df26ca00ec9af52df80c61d9c3b5880b0816177c8dc820d0422362401681cf066a0cec37a8d8f266a05fc0c9818b1b32360c2af92df02e14d9621580e7090a018c148930f1dda360c04893610bbe17ec2058d9b1fc64d8c19a8d8f051a062c7f35363841600b40a45361852246d4108932f1b094d7e6c28d8d06523e6a9aec01d0419421600481389213177c4848d97052e36241488d8b053e366c02f827901ae030c8d6933510923f8c34886ad0c02364c842840e92130a5c6c480930522362c14f8d9b00be09e407684890d5e242220bc35d02c50d166cd86af091203b42ef827901ae13fc20b83451b02017c0c7935b1b0e0a5c6c491f723594d6e0c7805f06223a9c7f38fed0f5a003c1024ea78012002c7534f6b8d5e03b413c829d0532361c6c492bb25c236142c38f6b10410d1620c8344a6b3024c0df80b31cde361410c904f19cd4d5e13c82910526361c6c781bf0622359e10287871acd160e6cd80d7018612242498495091e365c6c98d991b2a106420b93570b7a4ad48be858309954d5e2c78f6ca6ab09bc125821b14f94d4e1d8877b0fea0c24194838d20d236041a98d8302a63f3407e8168a6a3060c0c2934f9b024d3619a8d8ea50f141c890c7411b313ebe08b9286904b03d4673803b01f2365c06d80c10172120c2428487091236546c98d991b360f5c29491211dd21094412860d06124cbc6c381ff1f5e02029a5c0f519ce03e46cb80db01864d2c6c3934f269a08329a7c0db01ea339c07c8d972696361c06193511b264d3c106535181ea339c0a981830126017407c8d9701b610ac701850725ca36643b3876b10aa4cd41438f211b1d4d3e06d80f519ce03e46cb934b1b0e073c0e88031018a46f4211534d890612142438d951b2636648d28ee8a697024c0a981830506085c78d8925090e12246c78f211b314d260a99347828a3602816c27b049640448168f909e8b13fc28393169d2f14a46cc4cff890e3d123c7c4411b2d149e035836d19fe12940cf9171268e36547aa85611d2e149c0b8864f0f1d4d1e6b79184a68b18cc1235343801e08029a0c4490c02456c20e44558032027405e8d95010e115498e8d96a67f019407a80d8a67b1ab4169533b885616946cb5339830a09fc42a53379b060d4c0b4533581260a147f3503984fa0a0c6c590391b114cce24284830912364c6ca8d9b0bf23ba2998c44121214cbe10b932d9b1a0ca46c3516587a64592995c069218e01f46c28035038a00f401983d31b214ca60c793279b1a4c961948d80a64705fc0c181811b02360c28d8115028d4c8608a9006a63f06740a34fe9a2aa177c3008fe8a63b388c8c2518b84f209ec13e82811b12361c8c58d9aa637109c6c8804b084a0222784c0c5094636547a391848f83362c10d80ed05021abc8dc82bd0eb7092c6c4424d849a12e22c6c1cd038a09d433a8737039e0ddc1378d89040e08242ef8031005a00a4034816b0a8a1d6c6cb80f920363c244a38d991b2a163424e814d1b36360431b8507206d1d6e0e6802d038a09d433d82491b1208242ef835303721214075875b1b360a1c3e08425084e37746c8475b839a071413782090eb54c661da8d8c8f83018c0498f910f823f2c7f18775081e060c27f9317829a360298ac1c5039e0c123c2c4910f0a3662989c065206240d46c3893d1b114c461e18d90a61f039c040487b8536128c3268d0f08d211ac018855b194e0902410c24b042a0af2402d2bb1b0e07140768805105221ec7f188490926018c21584b9049a177c8dc91ab1b120a748d68d8f031e3604107857986523632126c42b0926222c811840f049a36542bc88211b3145e66a98d84845b0a1c11691790d194c3614782d10de64c2e13083049e5b3bbc345c3251b1910f61e483c51b26364421e8f2c85af0da4062829904c2341416b86330d4a1ab43458d9a8c8f024c323530986124c166c49303a2a2360a6d2c05702fe061c0c28183030236646c78d811b06126c2d2851b00ce026408a859922ae1cfc2af833103923692970c2150432361467392cfa5763f646cb52bba4e649d67f88ce6a4e703b4145821924a710ac6bc4785891612146ca8d97013a1e12921c5611ed9427e13e80611f921dec7d081b9037e21241248d890d1a0b6c7be863306d221d25fac68d0c6611a24b6c193031636642b08d8291370004005896c904b05345fa81170c112086242882510f63f8c20583c100260f0c4108d90904b0a0435784850d21208614086af090a47048fa85610c66360c702818b031236146c78d811042361c2f382150d1a427c1004821866a48b2126c00d05021abc076848500c61df43fc824d0d1d11fe8dc8d88857f086c6c2424d87920f0c1e68013001a03b42428063196632d4330847f10422094436889b0c82093415f837b196148ce0cd9072a45f146c6cc522d830236c46c14f218e82366a6d2c3d3006524f679084491b2644146c880f501260a2c03085e709260f0c6c68da51b1e022c2128455081624f46cb52198bce0f0c2498410a3c317dc8f05173887625726d9c72922e524be6d9892ea37b147428986f4a34b148c2938f98a30714b437a51738e561cb45e04e15a30a)) (q (ReplayFast.packedGroup 6 0x43e60728d97135a339c21580791b0e01848018d8101d612140ca8d83012205fc0cd8d8f05123f9c3b58fe30daa179c03f80070815338603c8d87200636040cd8d8f051205fc0ca8d83012203946cb80eb033a366403089ad19ce10ac67f86ad090a3f9c7f190f91a1a102c10b83c31b0a36346708d90a1f303946cb90031b0203ac0ca8d83012205fc03c8d8700c2066c6c78289033a36644d68ce7085633fc35685df1c1218ba856c03d1b2115fe2ce857ea0df109c851500381ca365c24280791b0e05fc07590030a0e36640cf81991b1e360c8b68289062202447e681531e59400e0728d97090a03ac7018f2d935a339a464c49120de364a072c0e51de2339a072c0791b0e01840bf80e51b1e066c0cb819f215a36046c1916d1b32038c04888c91e5a364c83790031ec622746c684ff21ce263c6c58d9104fa086401e8fc6a00703946c7819f1b3242b40cd8d81032e45b407188c91e5a364c8378d83012201e46c3806102fe1db48098d85200602ea837c495091a366c87c8d94a00701e46c380d3050609f49b14f2d81ca363c0cb8d830122038c0cf8d99033636048b690ad00f2361c0bf80d30922141c21a88b51fba3d8c6c582830eda362480993151b092326212844b088236446c9803d1a5a10d2072c0791b0e05fc06a80c101a60a240728d81032a06746c18d990122038c4648f2d1b161b2c80193810f3e06dc2cd906ea70301e46c3806102fe39d442a8d95092a12446cd8d9326ef110487cc3d712b9400e1d790149e5b23240728d8101c606546c18091033a366403c8d8702fe0354060821907623cb40db859b200641be22884caa00701e46c3828900c205fc35686bf117a366c83787d09e5b23240728d8101c606546c18091033a366403c8d87051201840bf879f0f46215488a84910bbe3cb46c948c98daa366c35f845120a103960a980791b0e0c44144817f01aa030406980e5200604f46c1819901c632946cc84311b16141c6c290f90d96364c136843f1191039603c8d8706220a240bf80d30f121fd47d580e50432362c80a936d875e0e42072c0791b0e0c440bf80d3124a33ec7d280e51b0a4d8e6c48d8b262b098487c50ad833642a60a98d80a14346bc123500f848e11bc1a990ac9e5b12346ca8f1b887e278a656c0e5218d01e603c8579262901e64d6807886671a2c6c7407980f23602082cd891b0a362c137824b14f101e6673807901c6054c0828d9b214207140e68d851b1200ec03e87670ede1e043ec8333195a363a199c17f032e4db48b6813a820b339c0a980e302fe4df49bb83330002000c01d8fcd1b0a0a0414381051b163c6c6c4433382a601e49bb80e302fe0ccc03e8009236d0cce36a805d00f205fc07193771f7e3f1c6c1828d032e363a03cc0c101a6403c03c8f2d0666082a796cf2d264d403e7968d810182034c8078ce71e9e00742bc820aa01f3cb46c080d30daa366c6c6900f0652354a796c9ad19ce054c03c49ad8182435a199c01d1e9d05062498d9a80f3034c6738079235608446c2932f1b02363419289ac80f3339c02e817f0182034c2ef85fb0c0217fc6cd8d93092601e46c0819b032a363c6c1828d0122038c78287750ef636447e588490d221ab40a0820b1dde06e46c4822b04920abc16a8d8a828303340638209265e0ccc0a091651b0901e62fd8d9b0c02364c2498ce71e5a01e46cc819f13593cb667380c101a6082c77781c51b0a086c6c590a919ce363410d8d8b076a26b203ccd930a0e366c2ef817f061204f43c5881526f6104403c800d00223f3414682871e5a363a850c0d3228532b66888caca01f361410d8cada142362a36ac0d302a636046c686d51b0e0ca41089363041617fc28a8f988dab03549be81531b02363439393811b26038c0bf805d0336363c14681951b06024405d88470ef621247f387ad1fc606746cc900f19e618cc36a84ff195a1094988c44d2622102a36acdd5082201ec36a4cad9b32360c0bf80d50a86166c656857d0a8e11ac6ca5381888a147c847841b0a860f649bfc57309f9403e2ef85e7201e364a9bec493092a12242478d931b32365c6ca843f260d4dee283840ea6f3379c6c4537786124c560699315041526b667380e301a626b4184820b042207440e785df0c0217fc2fd86f51b26366c2498f05234b13ac6c849ad99ce038c6c780d501a604146c2821b1b1636348508d9b051a4ddc6c98601041a46e44d68d8909fe46940498d99092a3882850c0d50182034c36085fb216e1aac8dc90a0a6ef05fc146849326ee141c6cc81991b0645b40488fcca6ef47f4710809326eb00346c484110bbe46e2082cce701c6363c06981c51aa637848d58d930e2e17ec6cd828d092604146c181990e954dce8638d84a6e33bbc0498d888eef098416a4105820a02440bf80d30eed4dae184820a9e373e6c1d09194826707346c48093038a36146c0936b053a141c6cc819f0372177c9b68d9b09264dc49b98d950266365c07c8d8b04363c6a9b9c0c5039a073c2e0803110ee15748be83fea6e336146c085071b3206e40148023003a036424d84a11b2e3654099936f9e9e339a099c3c900c600ec8118ddb101a04cc3a8536d8bf613fc0189369250e364a9b5c1cd1b1207146c284ff006200a401182871b364d2c7a88d990a0e364c3069369894e108a9a5c2871b36) (q (ReplayFast.packedGroup 6 0x1f0c7e58fc30eea058c249848f0a8a364c7b68d948c1f0dcc12345cf8af2173a303c6070c1e1bd29a2c46125730d4c9a24e6d805a08323ccc02f005a370c306864905e239b49b445cf805a082a199c5cf04f200b410585cf0f32366c1468332919b10ac98d8ce68f33173c13c802d2285182e302860a8b9f02b413c80fd005e006c0108027005a01e46c3828b051209f41418d9b1b1e362c6c49391267e339c2e7835323120db46c18799048234144668d850e821aac6cc91e10232139c6c0846f02a6365480992b91b511e666c382891b1e0a2c6cd91211b0e0a0c6c4828b1b3619346ca86330512363c2e7836d1b060d4c9c880212072365c05c80b501fa16742a38da90f32207c42584610af60f248c2939589fe4e4e8478d928b9f361c13e8d8b00f2009c13c9391267e339c1448d8f0042036481c8d97050636241458d9b017202b4017802d048e3df432582c9075a0bc47368741271e1a8c6cc811926d236042e78d92a723361c1458d9b094636542548d99004240e46cb82831b120a246c780b9016a09e407e802d0d4a091c1a9836d1b06151c6d48799109616742be50398516366c03c849d20714e3e39e864b0de94e163a186e90ca11ad6243857500f21ad41938ff51b06052c08b84e309fe147c2908d930dea10ac9c28d950a8e261c408938d908e16029c2cff5005e0c9c9c28d8b076a4e249c5cf8106a14e2625193878c9211a29c2c28104f6366c4828d88a707064c91683271b1d46f69c181cf03a246f29c1c0312703111420f5373830e33fa6b3c28b0a0e179c6b353618912124c2478d971b26365404e88a4a6bb0a548a380d905b212a44aa532f83060c2406d80bd1b160a7c03c806d02a603ec6c683251b1e4d941d883910fe217ec3b591ab26e54c8e07e816922d944060c7876b00be03ac99a8d890ece002442a828908ff361c2fd91b88023063c02f80eb02a64bc498a87670ed6202c3c09103027213fc0048011258a366c8808d93090a222c99a85df08fd4c5607592dd1b220f4c03f84250856364c2008601237a107a978c18f00be03ac0008007000600ec09c8d850f163f4c8da88150bbe222c6c9860d1b364b16244828d1fcd4a660308d8901261d9c42a9245830a363a8fec28f262917b610c85ec81cf0f0c242806301d63c142058153102a36346c0851b01ce34047768d87064e360c1458d8f01224bc2826c4ff0a8a15ea3bfc0eb00c2177c22b87271c4618bc6c886ad0efe109c6cc890f19fd1a7e150806500f203d41da845505b21a7c06c4ff7852a3fda7ecc2151fb236123aac187085603ac2498063050e024c05d88550efa3d8c3b3881523fa1d542f38d87236a351c6c28309007602049b08d810a0e3d644b5475581260a1c24991fd00c603ac3bd8fab0efa205421580790eaa4dec2078d8109fe4d846c3904d029547f603180eb0ef63eac3be8815085601e42ef888b26f6103c0098d8109fe052c184820526593f962138fe4a0070a4416a82d9090a12847888d952046204c42490031b120a1c842c6370d25400e148824909423654811880d1f96400c40a8771085603ac1308eef039a09946c292fd258a00ec1ca80811b1e4cbc1468d81031e376a801d1b9041a3fbe6c481b91fd30a1c94c4f118bbe3c446c382911a8e0b6416a90430cf618a41a68d8c9e233c4467385df090a03ac03180790bce366c25482950d561d043198d8f1e5a40d406c8d89013206fc3df8d829e5b0a240338d81031e0c4415683af02a60e443f887f31fa6421405d4f1180f2115498e8d95094240c499f8d87052a3c423bfd31d1b2a128404e80790efe362c07a90310d82361c788c5e71b351dfe2ef877f1fe2361410a8d8701160224061935c8eff4c8c3bf918b05461ab42ef931d1b2a1214075806300ca07647888f2d1b123fa46cd85e72372361a7f4c0c309421aec32683ff0e7646bc13b82409e23128404e848501d6018c03c80d91fd2361c2f38d9b1ea20a6c6c78d8907623c427f4c07913360a7c6c48d9b0126092c9224f2d8126092c7d04d2da3fa10224d6c0e926463fa43bfcff11b091b563008d8682ff1d046c740e59f56318a03ccf2d02fe10940728d9701d626b46c980791b0e03542168d9121a6423c6b785df0bf213fc28f8d991b36360446486d505164d6c8758d8f032e360a0bfc0e51b2e03ac4d68d9300f2361c0bf8489090e120c6cd8d991b2a06740cf819907ae36046c78d8306221dfc6738153201a3d8c3b6917325ba36423bfc0e51b2e05fc2418d95090e36644d68d93088e4c1a0bfcf2d01ca365c07580791b0e05fc04880010012360c0ca81971b02363c0a98d2d0efd05fe07289ad1b2601e46c380d52702366c2fc90d31b2205fc141827d1b12362c9798e1c82ff26b46c993811b3617e40728d9701d6400c03c8d8702fe1dcc10c8d8b1b1a1b042228feea70303946cb80eb135a364c03c8d8700c205fc06a86d505163f9c3b592dd00fe364400183cf0876106c27f8fd126f3147c6c050038bbe26b46c980e51b2e0354801841d13c60f3c988d1851b2943e68698d90a00726b4670c4451b2526b60728d9700f2361c030817f090a400c6c0819b032a06746c78d831b320a2404880eb1fce02ec7f187f3135a339c2158cff0d5a338487c8d9b2622177c2268d91007a38744e68d0f03fa4de29b1c44d1b21) (ReplayFast.packedGroup 6 0x1df43e88fc3108e3eac40f8da90b020d4c27f8357048e36243238fa50bbe0c2435583ad0d5a0ebc7c282c11b150d5e31985bd08c24da41e48d9286270c2c08c8117005e0c4c6c984451ec10c4e013802100f20c2c06c80db0316363c2e78d8700c204546c18091066603f401783131b36179c97084931b164cfc07c8ce71b2e06046c680bb0ef6376c85e8fc3109236541a981630a8a1a4c319846e8627009c185802100f203640c58d8f0626362408b811923c200bc016873d271e1bd412086ab0b8e0b3433c85d504ed0c4e0178115022e04641858027004201e406c85cf1b0e47843ab80db0316363c0308d8301220ccc07e873d0dea1d046cc818d01761df47e18847103e0c4c9c38d94865b0c9c6c64313831a32cc65a83c90a8e36a4230835706be18e431a90450b010c2e0c58d8f0b9e361c03081151b06024408b833301fa006c0138cb3196a031424084170616362418984331b2610f46cd90670952128c6cb8d991b2a06342a388cd079202ec7f3877d1f863f8c40f8da9065a261c230835706be17942f4860e887b4b846c58d8d06ee42f2219c3130b9e361c20b830b1b1206fc24080c50316363c03081151b06024419980fd094a127c2538d991b2a366c0c685470c6e1df43ca881f06a622ec21e8ce70432363485e8d8a8627173c6c384170616362408a8d83023210cc6c984a5093e129c6cc856d1b2a366c0c685470c6e0c4c56344338866365c2e78d87082e0c2c6c481bf0902018408a8d8301220ccc07e8cb3196a15246cd84a9094636646ca818d0a8e23341e480bb1fce1df47e48fc31fc6207c2f285e91b52261c230835706be183e28086351e6d15260df8481022a360c199801b007e179c3d98647102a06341968d99079214b62508d948867105c1858d89090203140c58d8f0b9e361c08a8d830666009c24c90670936364c6cd8d990bce06343234417882e038c673441781d60f367788d96878b439c6c6430b8316363c1858d8d064e48b2185c481018a062c6c785cf1b0e018408a8d830122045c199801b01761dec7f3877d1f863eac4248fe3103e0c2c6cd83c5093e125c6c98d970bce0cb4009803f25c2362c1e686330d1a1ab498c82d8879b00b49858240865b1204062840b11160cb21e2c1151b06024419984810b9e361c03080bb1f861df440f830b1b363f9c7f180c501fa006c0168d950626091c1a98da91b32129424d8d931b2e179c1e4902308160cb66738425010d0c4e6ca8d9b0902024419980610efa207c7f38fe30ef6212431988f70626151c6cc84a50936364c6cb85e707921a34259840a86271204017801b08c20f241e28d931b2210ec1fc430b890203f401684a70952128c6c98d991b2a151c6d483c92689062e2e78d8700c204546c18091022e0ccc07e802d070e062c19683cb08663f0c1858481094e12a4251877d1b2636646ca881f0a8e36a41e4835d079a1182185c32d0232045c8f084331f860cb41e581151b06062c1c385cf1b0e046408b80fd005e00b43ab852d061636543eb860f1ea636242a28416861700bc196852d079604546c180910666062c2e78d8700c2045c08c87570ef61f1421987f31f860e1c07e802d19661f0c3078d890e7606fc1ae8de704561bd43df8163070a0c4c18585ab0cc615223e1c0610c661cec37a864b0f8514b619683cb022a360c04883330316173c6c38061005e045c08c87570efa207c2198fc3070e03f40168d99103a36542a38da906ba3624307864b0c661bd423083c91b2614b49b4481d9b0611a43ebc0610c6619343e1d2711b111d5e3ab8d99092212346c98d950f5f4da49c491828eaf18246c98757091636523abc7c30d2e47d2304c52926d110ce19683cb022a360c0c585cf1b0e01840488119022e0ccc01780bb0eae366421984850906364c6ca85290c123ba2219c02f022e046419681151b06062c04883330b9e361c03083cb0176009c0108079090203643ab8d990fae1ebc1c3802d1b2e406c07b8d8b19ce0ec410c82c10d5a10cc6c9848b1b2a1f0c2ef85871b12193430747c38d561e3e324873b0de91d5e24384911b2610ce304878f1be50f2e010802700f2036c07580d9093a365a196c1151b06062c1c385cf1b0e045c1998021004e00b403c8d9b065a036c07580d91b2e126424d84971b2636646ca85e70a8e0f2c43e881d19e622e41e6c6330c1e36221e5c0eb1b2e126c6cc84971b2a151c0578847035a15f2196cd9b022a360c0c585cf1b0e01840488333196632d43e18f6d0ef63f9c7d58fe3065a13fc28f8d930bce48646ea84111b22109400983cd07963f24102831306164b0c6c6875719ce227c03d871d0e4e29ba196c1151b060244199818b0b9e361c0308f6d0ef621247d5802f065a366421985e72702364a219c3870b9e361c08b8115066600b403c8cf30c66183c6c48c630612052a196cf6d005e43546c98d8d1a02173c6c385e700c204546c180910666062c3bd8fab070e046408b801b005a0c241968c63040a1ea437a8d8903764b847348d851b1616dc21991949edb045c08a84950926123c6cc8d931b2a3dc477447c38e1e366c08a8d8303160e1c2e78d8700c2024408c8117066603f4017802d0dea16f43078d89037e0d743e1822f0c6e36547b680bb1f86058c2a28f530e953db6017848108d11f0e048833301fa)))) (q (q (ReplayFast.packedGroup 6 0x361c6cd8311043212246c78d8b078a365a1bcc379015e02dc24084330bbe01846c0833301fa00bc0418425083613fc09d8f63222a1b521bcc481031601846c085831b2e120c24484871b2a366c6cc83791b0e171e188817e8b0700bc24080fd016e01846c087670f0204ec27f8441083515266c791711b1111860308d810042009c03c90a701f2363c81883111b0d10ce0178433088a1072219c0611b020ccc07e801b018a1204252849f093236646ca8d970322025407584611fa2111421944618932365c07580611b02017c24084a51b320644199849f1b2a025442a8767031600bc27f8131083e10e42238d9125ba339a0c5c0611b020ccc07e802f03161204252849f093236646ca8d97032202540758fed09fe4e040c584a51b3201846c08481032212646cb80eb01fa0ccc24f8d95012a3f34062801b082a10ce04383ff82a6339a0c5c01b088a0ffc6cb818b1d9a339a0c5c18b1b1600bc222841b09c613fc20e80611b0203f428b8d99032204fc7b1815301d2177c0308d8106664aa46c386070c1a046c6cd8d83092a43aa0c5c3ff1b2e00bc222841d083600840138079031603e44528ff7206a160a1ffc02f088a106c1ff84038a2e36621ffc0eb005e111420e85df0836138c27f80611b020ccc07e8191090e3fb40488ea71b06361c08d860686f301840168489090e366c6cc8dc30f320bc492183ff023d0c2e185808086af08642f6830b800a07fa0c5c0611b02017c19980fd005e0c2c1488293051e361c6c78d89031e024c0c58fe701d6365c220841b083a13fc2ef87c706271e1c631430b80c2360419980fd005e0084013807901b24cfc06d8ce702a6060c09c8fcd1ec60244000876d1b0601fc08d811d086508be148802d26d5062e7e987ad027e41ac63141199fda0416184820e80eb1e5c3fa87c50f261eb40df8311045607fc155906880c30ccc07e802f022a045c08c8d830122062c1ab80751b360a54150829b053e362c6c78d891b0e03a41ae8061061604146c986091b321ebc6ca8da9091a3eea082c18b00ea366c14f8d8706260a6c6c4801b01860a546c584231f4a0c2403c814b031601d46cd829f1b0e0a6c6c481bf0666006c06182951b16108c03081151b060a846c7835d01d2045c1bc83570122046407e802d020a08bc0b187971f861f1405d822b092209246cc81f10a564252117c01b0316030c03a8d9b053e361c14a8d8b08460a6c6c48313037e0ccc1008f4f19ce01840748357022a360c0488545045e1da43ba848b090a100c6ca8d970bda3cfc856422f8a8a062c03a8d9b0542045414d8d831b1e36241ae829f1b0e06fc19980d7005e3f2c117863308de246a211c21926dd0c4e0c580751b360a7c6c38061022a360c1508d8f053636241ae81bf052a362c074835701ae024419980fd005e1eac3d68fcb0f223f9c1178163091618cc189430b80ea366c08c811723c101d61ab818b022a360c0488119022e0ccc1858d8b051e0a446c48d8708c201d449e8ce708463d7c6c944239b0e018424980e30ee901d623087ab03160c2c6c582911b0e018408a8d830526363c1478d8906ba06fc08b837906ae02441998f6d0eea108c6c985e7007e24f467380751451108e0c5830b1b16045414981170cfe035c01784231ee244aa230c1151b06062c1858d8b0526363c1478d8906ba0a446c381bf06ae035c19980fd005e3f2c3c8822f02c618cc31b83138a8a11bc6ca430b8616361c016811702323634194820f0bfe438a185c18b0186006c185821925c2339c4568d92861703a41ab818b01ae04546c18091005e0c2c6cc84950626339c21e8d9308c2177c224841c88c310f46c980e9018602cc6c28449209d10f607485e701664b3c6c2431386ae018408a8d8301220ccc7f38fe30ef63eac03c83131b26179c01f87a900260c2420884ff02950c4e1ab81151b060244199818b01ae046408b802f062610ce2128f6086271dcc4e685df007a43e2185c02f062612242498d970616364a189c06101d20d5c0c581151b06024408c8117066600bc00d877b0fb23eac1898d8f0866339c45e86af1e9a365a219c357022a360c04883330316035c01780790866364c2f387a9061241ca219c5290846106c2ef84250ee50c4e06b82991b1206fc01f83131b250d5e08a81811b050c4e294843c831710cc6c983571b3600bc0c58495091236646cb830b8a524cc20c5c1151b060604230818b1b2a0d5c6cd8313004e008403c830b01b2036c2e78d8700c2024419980fd005e00b405d877b1f86212432386931b1218cc80744618866364c0c58d950bbe147c7744433831636541ab8d9b004e008403c830b01b2036c2e78d8700c204546c18091066600bc2f3849303021dec424846906bf18cc349418b86ae366c1898027004201e418580d901b6062c6c785cf1b0e018408a8d8301220ccc07e802d091e10cc6c985e7030202ec3bd835f0c8e3f0c4248d991b1236a495c869288670c2c08c8117005e10cc21ecf5f084510ce1ab8d9b091e009c01080790616036406d85cf1b0e018408a8d830122045c19984ff1ee236640c68547271a02ea1afc0910f520c2491943578626009c01080790616036406d818b1b1e173c6c38061022a360c0488119022e0ccc07e802f005a1cf43a086f51b3206349c38d95091a39d42a380bb0ef6) (ReplayFast.packedGroup 6 0x3a46c582910317062c2ef820c8627363c18981071b2603f40308d81045e25ac3c588151fa6058c6c381910a0e01d46c1811b00be0ccc0168fed266a00346c48411052e177c109871306810c4e0838d9301fa01846c0822f12d61e2c40a8fd302c6361c0c8850700be0ccc1898fed266a4dd2189c0751b0604740748d8b052248e42ef818a845f058c6c3822f1b1603a418480611b0206440838d930a0e00b410789090415058e0308d8102c60c4420b8d8e82c7058c6c581071b260f2c6cd85e7062601846c081910a0e0ccc07e818b1d4e3fb220bc1631b160f2c2ba83091b1a0ed49c54313820e364c0308d8101fa0a3c1498d891b1e0c44189896a8797058c6c582950796070603a8d83005e00b404980951b1207046ca43cb82c6362c14a83cb00c236040c881071b26141c19980fd1fa23fb40a9814f0622339c34f8d8e82c7006c0b182d79ede339a159c5e725c204120b1c0e900c236040c881071b26141c03a8d83066600bc0168219020a179c6cd8163012602546c48d9505360706251864d048e059c237416380c236041998191020e364c28380fd02a63f42082d1291d62104203ac0750382366c0828d8700c236040c48091020e364c19980fd0042009c03c82950796058c06c933f01f2339c6cb8153090a3f747e685c71b31058e0e08d9b00c236040c48091020e364c02f83330902128c254849d0efa36546cc8d97102a0aca03ac1c11b3601846c081890122041c6c9805f0666362c07481630efa205403a84a3095212746ca8d991b2e0ace1e48507119a102203acd8b01d201846c081890666024402f81630efa212c0828d8700ea0c446c781c11b361d046cc81071b2601846c08507031200bc2c085450a8e119c6ca416380c236040828d8700ea0c446c781c11b36041c6c98491224101d66c58075020a361c0838d9300c236040b18d8f05661e1444a8ce68567362c0b18d8f01d207046cd80611b02062404881071b260ccc07e92871fd9058e03a80e9020a361c0308d810312024402f833302c61dec3fa8cba82c7041c6c980611b02008401380790902121406c8d9701ee3294673407581d207046cd81051b0e01846c08189020e364c19980fd005e035c150829b1b1e3624188835d00ea0b5c0b1848b0a8a3654353846e838304146c380611b02062404881071b260ccc2f384930382105c6c580e9087a0acc67383110b9e363a20bc1c101ae041c6c981051b0e179c0308d81031203f403c828f052636246c781bf26ae0d741888d6709fe22cc1598d990f5603ac3c88d9719be058a0e0c1071b2604146c385e700c2360407e8021004e01e40e0841701b603ac074818b01b2365c6c583110936125c6c78d8d1b3236541da906d1255105e0838d93092604146c385e700c236040c4809100be0ccc3bd877d1f56205415984171b164b8421e803f19ce004c002841102623f1a20bc0611b0204146c382b31b1a0c446c781071b26124c0c483330122017c3be88150ef621243ba87910382179c07e802f00f20ed41d683530d221a4c0b186ad0c6615146838ce705b23a040628d9708de0de68118d948567041c6c9849300c236040c483330122017c3be88150ef63eac0828d870bce03f47e687a9040a4b8400981bb1b16102c6c2842500f63d2467341c1820e364c24981051b0e179c03081591b020624048805f066603f46598cb506120bc408f84cf03161dec3be8fcd1fda1ea47d588150a124b8410280130376070420587b52479062e0838d9300c2360407e8021004e01e406d80eb01b2365c24d84971b3237a46ca4105805a062c08280e90566362a082c18b06f200b420b8297053a0a446c48d8f1b16041416b4417831639b21e2c49b0b4a16621bcc1071b2601846c08021004e00b403c8481092612442428d9b1b32365c14f901b0426036407b932f19cd062e016818b053a0d7e345820a8317105c2fa802f00360084013802d0316362c7fd8f232515062e0308d810bbe363c2fd8d9b0bea062c02f81071b26124c0c4833301221dec42482d71b120de41a9835f1c210de60308d810122017c88c42d780c23604048805f06ba44620c5c1071b26366c24980611b020624048805f066603f4017802d061208bc6c580e904163bbc3ba877b01ae36243c8884906ba058c2a2917d08de42146ca410780c236040c180611b02062c2c18d871b1a0c446c783c519ce0de421985df0612017c199802f0036008401380790b9e041c6c588a5076a365c1d680eb0e1e462416b82171b0a17cc2fc86f51b3604746c180910ef6212434986331a090b5e01780270042006c0308d8103160c446c783330866177c1bc83c519ce173c18480791b1a041c6c583b5075a46244528d9701d6017c3238d8922a2360c08f809109c63f243b9877b037610944248d8505ae106a083c0611b020f1467383790866177c19980fd005e03a410c8107094e054c88a8f63027613fc20d842511361dca083c33301d20de421985df078a339c10c86471b1201846c0818b0622363c1848d9b0bca427c0838091075e4c0a2f2cd9b005e1ab43578d9708824cc480e84c2820f03a484f82c10016041c3ea45cf85260a646c58d8901d2086432345838c0210ca1e2c449003602221bcc01b06f2339c223808886f301846c083c502a60de21e2c433031601846c086010bf2)) (q (ReplayFast.packedGroup 6 0x18403c868b1b1e0cec19b8d8d06520cac1908d8126564c8c8db433b9b1e362404c8d8321820d74485433786664d4418480e900c20d4c176838d0fe21fd43b58fdb26560cec6c0433382a64c9a16bc2d71a8d0c4e8668d9885af03e46cb822f9b1a00461848329064a0cac1908d810022363a109c21904fa03a402e85df1136215424485f91b3507d62db85dc838300ec14080e91af202046c3876700d23fcc03c828122ba35e46c4899b1b0d058e0a381450a2a14849414085838203dc67381631b161afc6c681f51b0e086413e80e900c201e410985df0bf217c42fb8d9308a21c9c31880851a1a10a46c885db1b0a06ec1008fbd0ece431c0a993491b020c8c93b8146810b01840428d9900ea401c6c042138d7e43ec6c641f5818617ec1088329265e36020e0c49d00f207040b18d8b04fa07d46c680e90d7e1274030807908a21c9c265862f0b4a177c2fc8d991b2602140c3810509fe141c0fbc1471b0107d624e80790316361c10c8fd919cd07066c3818b853e17ec691417f879e45ca0b1c6bf093a03e409fc451098d047618486cb066a3a049b68d8e823313fc0a3410785220d7a072c601015f46f410640858922364c22088c880eb339c0a9808500ea362c361817f015e02e40348d87019e02fc24083110862361416a826d1e821322042c0b300f2021414a901a816701840148019005602746ca848b1b2617e42208df480eb01a403a8d86810b339c6c5806f090201e406c80751b0e1d04997808481570c846c640859b1e0ec4673806f02a602bc05c8d531b0a17ec8088f1f0eb501d6652817e80df0a7c1508d87194a363a030c02f020e364c03a8d83023604740308481092612442458d9b1b3236542b0878f08dd018603a8d8300c2360419980fd0042009c03c81631b3201bc05580851b36070425480d90166365c82980f71b16339c0a98cb8816702ac0b18d99031601bc0838d9300c2360400d8e0305ad02160b18d990156062c03780751b06041c6c980611b02006c01080b31b16414c6cb8e03010a339a059c1071b2604646c385e702c63664055818b00de01846c0833325c2060c08240ab80de04646c381071b2601846c08333016602ac0fa8d9b0bce4d6c6c782930532362c6c492e11ed6161c6cb87b3102a469c90c8d951e7e3642055c0d700de04646c381631b32041c6c980611b0203f405580eb01d2365c6c58461052a0a3c09f8d9b1b121e242f380e483eb01bc08c8d8700c2360419980fd05420a6c6c78d89031e0c4482340b380de04646c381631b3201d46c180611b020ccc07e85611b2a025405981f51b360a846c7818f205507d605980751b06058c6cc85611b2a151403781191b0e041c6c980611b020ccc2f3935b206e363c31b82991b1102ce06b806f02c636640308d8101fa02ac07580e91b2e362c2308295051e04fc6cd8d890f06206c117406f8232361c0b18d99020e364c03c84ff00de03ac074818b1b2e362c06b85a508c20a5414785991b3636242f38c6323d208ba037c0611b02060c08c8d87020e364c0378d8f01660a4c14c82a11b1636246cd8093037e179c9708e6e816702cc0e083131b3502ce0308d810232361c1098d8d061201bc6c781071b26058c6cc80751b06017c19980790efa1dd43fc8fcb066e0e440fa80b31b161d041da8d9b22a20eb46c483531f221a44124933c816702cc10c81f6872304646c380751b0601846c0805f066600b43238fc91b1206ec1b682db22a236148ca8249075e3e8c6c543378bce3c82109c06f1b1e058c6cc83371e4101be0838d9300c2360408c8d8700be0ccc07e831104260cdc6cd81c11fce1dd47e6876b0f5a0e44202840700de33ec18581f7a4ea3612037c1191b0e01846c0805f01fa006c0fb875100de0b5a1c8c0611b020ccc07e8fcd00be3f9c3d68fe30232361c0838d930f52081400981bb0816361403d9274866f084c08c8d8702c6366403a8d83020e364c0308d8100be0ccc01085e706263f9c3d48fe30f5a4b841028d8b002606ec829840b1b0a365c215905519cd0c4e0838d930232361c2f3867f02c6366403a8d83005e024c04a83671b123654250856108de193c74e42138232361c0b18d9900ea360c0838d93005e035c1098093012a36246ca829b0ac211bc6cd864f0bce3a741b342138426362c06181191b0e01846c0805f0666006c7f387ad0626366c14d8d8908463e92189c1071b260ccc2f392e10405084e08c8d87020e364c0308d8100be0ccc14a828f1b3636242f380931f52318a08cc2130232058c6cc82971b120a7c6cd809306660a446c580e900c2360402f829d1b1e063c3be881f045e21543cf877b0fea035c03c83b10626242208cc1631b32084c14b8d89053e366c04983330522362c07480611b02017c14e8d8f031e1df440f822f10aa1e7c3bd87f501ae03f4016807907620464189c18f09fe16642cd81b702620e42117c0751b06041c6c985450ac222e46ca421380ea360c08e802f00360084013802d041608342fa928a83170084013807901b603ac06c849b1b2d058e01681631b0e08bc14e936b02c6361c117829d00c236040c881071b26141c03a8d83023a046c19980fd005a25ac3c5881503163fb40498095001a36246ca841106da177c70882130c9e0cdc37a418b805a062a117c1631b0e00b46c7822f0626) (q (ReplayFast.packedGroup 6 0x1d3c4ac8d9b007e361c1638d95094236643aa8dbf1b110b1e2408d93015e053c673811d1b2e10ac07589590e9e366c01f8d8708b212ac4209002823b02bc24080d701a2032c03c80850d96406c24b8d9b05aa366408e8d94858700ec8588d84823b092408e8d87058636148fe8d890c6e220a08ec3c9029e339c1638411101a20447e58f630fe60cd4184835f023a440c6c043359ff63bbc7f7411d86be047419a828d1b1d0b1e0308079080d0b0e1248e2903761eac7e58fe90e7209946c4419388564c3a057c0af1b0e064c0f28d9b0bce364c1618dcf1b2d0b0e0c981e51b3602bc6c385e71b26177c22289e31b2a123c04a806b0516053c673805d00c201e407582c3051e40d416884a504c236646c28217037600ec0c38fe71f8e1eb40ff830926910b0e075819303ca366c0578d870bce364c2ef844513c636542478095051636240df91371b220f3c869841f251e4a9c6cc82491fd21f146ad937883cb1b049364193815e361c2ef81e50d5a1b0436582c70596366c6cb828b0bce364c22280eb00f24d841d7814f19ce017420b89e3094a36546cc80952632363c0c980bb0efa1fcc3fc838f0d1e40fc1a98633255e36220f2c0af1b0e177c0f290b705aa366c14985e71b2611147c6862e83cb10f4670843d015e361c16184231b2e177c7888d9903ca112431441e59b2e121421280eb0492053c673806100f217240f28d850bb609842ea8d911b120f0c04993191b1e37ec7f18d8d0812058c805443d815e361c16184231b2e177c317843d1b263c44224d3191c11079610b81bb00764c3c0f287a70edd10f62ef862f00f2105c25291fb094e366a20bc06b082e0362211c5df00f202146cd85e71b2612644528441082f00ac20e40af8bbe0a448da91b9015e365c36582d504ea19ec228862a815f177c8dc8d8900f2105c6cd82911a4602bc6c9814f19ce1d546cc8f110d8e108c82192a6884746d44eb8d46882f0a4469180cb1a8e01a49ae44079b1a141c9928f44815f0a4405743cd9f3208321e5d3271e890e4612582bc871b0a047f341c3a5be36520a7c38d1b36053c6c9844912ba007c044414f871a366c86c8d8b23163bc46cb80eb038636040c1805f090a115c1c8814f25863fc46c88d85084e0f347f38fe30796105c6c382150efd0f36049890f1b12085423f43919de2365c98e8d950386360403083910a0e36641e6809119ba360a1e6c1c31b023bc46cb80eb21b2362c8c58457090a060c02f8fe71fc60f344f983cb1fe2361c10a8d84879b3bc498d8d968723070c6c08ef11b2e03ac86c8d8b2316115c2428183079a0e447c543cda1b2362c8c581c31b023bc46cb8485030603ac22b800d1a5a0e4621392c31b210e3686c8d8b071a364c7788d97080e361c9708390871b3bc46cb84890cfe43646c5918b01d6070c6c084491b1a0e346c383cd012602540488d891b2a360c7aa89e309fe177c9ad8d8f0a4e26fa1e6c4491de2365c24490d91b160f344d68d98879b3bc46cb80eb0912070c6c0805f21b2362c8c581830efa212c224859d079a36547aa904d1e850f367788d97258646121c6c4490c024d048ad8d45237a0f6c210920d041d070e1e6832300c201e40e18187030a06046cc8d8f1b0614ac98e8d9509421584233817106d634da0e1c0790386362c07a8455087a0e342118d9b1b321284989443da63a3652219c51f1b25108e191851f090e070c6c591051b22108c19184ff1b26109c1e188fb08110e362518295267d0c8e0308079028d070e0308079071a364c6c684490116070c0a28089018a1494191801f1ec10e361c68e231b21108e030859d200e36621c6c485231603ac21383c31b1a018c0308079028e05147fa84ff0612363c20488111fc61fcc7f3838d01224cda20bc485084e4102203c457263a365424290d9011602241e58d8b0186031400e801f10260a04357820d1092177c5fa43919b261abc140848501d60e446c392bb0bce361471487b30f5a1fe43ea868d057a22f441086330492363c6c48fa706d20c121c8c45707221f547f183cb890a022c71180890186364400e8427078608342ef840a87231abc6fe88bd075e363c6c68325203d0c2e6c980c51b0e0c2c6c283911b3649cc86b8ce6861709f403180eb0902031403080792576366c25184a91b2a366404a83c9119a061c3bd88551fce3eac3b38fe308123d14184830b2096339a1c8c27d094636542548d99119a025407584811e12339c01d818713990d666cd84a31b2a12a46cc88cd079202540dc806301d612040308079196632d40f981c5039a36146c4827b0496061c3bd8fe719621f147f1915d0812102c31c8f450a0a140428388911b020d649a6435f8322064c9a7435d81d60a7414b829f1b1e36246cd818f01264b1219bc44522a902ce6c683371b160a44142809306664d44071830900d201e419480111b02365c0598e211b4645b404c9053114a40ba059c0f9052201e42409361206202cc6cd4337850a088c049833326a2038c184806900ba018403c82a3066e086c6c68d8526a60714240835d079601fc1af8d9100ae0e421e5c48100d2018401a803d1b220e4695089cb1b2a122c6c9435d87621d9c1ae87ef06a60e321afc425085223246c98d990c0245521aec06100f21d9c3f79069067705a46c1433786664d441848d8b01d2) (ReplayFast.packedGroup 6 0x36148d58a5d1241058624d814f19ce132c99d8910827f02143628655124103960558d970022018403c80851b36039414083c909160254074814f19ce017403080791fce3f8c09f88af0796104209fc28101d2053c673805d224a1d9c03080790bbe46ac6c290c706664d22072c35f03224d1a055c011029e339c0728d93090a02ac2ef85fb1b360a0435780af006a086c6c288050d2100d6074814f19ce064c01a8007007a00ec4458d911b0a204c2ed81c50fb207c412482bc815f1abc242814f19ce10ac07487670ee2202c417824c815703946c980110546053c67380792356361401d821b03261dbc3ec87c1041a0d64691403f84f60e42008cd8b002200fc6c3829101c900fe0558d971b1600440358079027e00fc24484831b36365414a809d01b100fe0b0813f007e36241418093029e339c6c680ab1b2e03ac6c5801100d602bc02e80791fce1eb463183090386366c14a81e501b223441da91a08387362c057803f1b120a0c0558d9701d6053c673805d02c2024c7f387ad18c60c2409f801100d6018403c81c31b2a027406c8293045b363c115c311268d070e6c580af007e362414180ab1b2e03ac0a78ce700ba0584049877d0ff242120b0c13f007e36240df8d8d1b16004403580af00f202dc9228293076a03640f282d905a202746cd86ad0492365431b822c827f00fc6c481bf0506053c6738d8d0156365c0758d8b002202bc02e80d70902129424f84a71b3236546cd813f270606446c0413f8c6e024c3be877b0ff21f143468fe90d5a092416a403f829e339c09f8d8d042e36140558d9701d6362c008806b00ba01e481a80e7007e33e4252849f094e1ab41da8d911b3236546cd8d8f085a0254145818519fd04fe0558d9701d6362c008806b015e01e46c68161206a04fc24084a5093e129c6c28d991b2a366c0dd80951c520a2c7d5822b1f9105866c680ab1b2e03ac6c5801100d602bc0a78ce700ba01e46c480930506161c3d68fab0386058406c8481094a1dec6cc822ba706356c6c041619b12027448f81611b29070e6c4809301d6053c673805d052a0a4c6cd8d8f248a4b120b0c5f30bf219646cd8637124104fe0558d971b1600440358079206a33e424f93108157362c6e78011802202ac365813e823b112c26340ab8022364c057814f19ce01e46cb80ab1b2a04746c4809b206a40c46c3816104561b046cd918505160a1467c82171b0905860338d81029e339c0c18ddb05120b1a08ecd93015e053c6738d970156365481188131f5604740b08d870506318c0e18ddb03170c249168d8082c304741118d93015e053c6738d9701563654811880d1036004403c806908020a444a3818b206219648a68d9b01320a1c31b88b91b06376c0b08976823b088c0558d951b26053c6738d970856004403c811d1b0e10041488d23031640c432c82d90c3626946cd411d815e053c6739023101a3f2c0df82831bb607946cd92451fd20a4c80440ab9b26365c242814f19ce10ac0758011015e01740308079013a40c46c380ab023a08ac6c482d903ca0a4c6cd8d8f248a4cd47f187ad081e22cc27f826386120c4498b422b80f20ab481a411d802201e404e90311b0e364c24280eb015e053c673805d023a366c14a80d90046019c6c081c31b12193412383971e5a363a0e1c485029e339c075805d1b1a0ed46c7924506224cd43d68c62823b12140a78ce7085603ac057805d00c201e41458285042e36146c683b51b1e06140738d8925324cd47f187ad081622cc0038309269201fa073c28f0eed02ae0088079013a40c46c38d971b2602bc0a78ce70d82366c1458285042e36146c680ab05963e141da8023002e019c6c781f11b020c44309834912a102ae3608d9b1b2e1b1c39c814f19ce0a2c14282171b0a00fc6c487551b3210ac057855701ce364201fc28f1cfd00466c980af029e339c06b803f0e6e00440e181e5202a0b646cd8d970d5a04746c38401208609942ff822b1b2a12846cc87551b124c3405586f4845711c427a8d90823b0924240814f19ce0a2c14282171b0a09846c48755037e04720e1c011090202bc0a78ce70456361c07182c31b2e070c6cd84a90946098c6cc8d951fc602546fd82c7a632363a0e1c14f19ce0a2c14282171b0a363413083b51b1249143aa8ddb03850b0e0a78ce701c6120406b80d1019601740308079010a406c24b90391b3636646ca8187012a3f9c7f191a7115e13fc0fb4285829e339c075925284c7053c673808509460de46cb422b80220b2c39b80af0902410c2fd8d9b0456365c13182659dde3e6c13a4263829e339c07183331e0a36442258573098508ae0a78ce7200636643aa8d89045e3bba008c0af01ae42dc16a8d9b029e339c3658d97085603ac35692a709020174030807904c6361c1158d851b1a0ed46c78011030a3bbc9a48d8925ca1dac99a4263829e339c2158481051636341da8d8f030a376c6ca84a11b3222fc8fb882c845746d47cd86131dc100fe6c980d7007e098c24080d7029e339c02e806100f2092439c85a104ca09b46c48d85012606f410b8d871b1a0ed46c780e3030a02cc142877b1a8e3fec3e2858d04560cea08ec22d1b3218dc296403f815e364c0a78ce7023a365c01f90b70946365481188150ee20b0c0c9403f8902364c0a78ce7015e04746cb80eb0856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a059c14f19ce004401a8d87043202146cb876b0156364401f84391b2502ae01e842d261d021604280b3007e364c05585df25d204bc09f81871b3104fe29491e2815702ac6ca8d9b007e364c24c807900d602cc097924522e2362431b80351b0e01bc008827d029e339c10c85870f661fe434686ad098d04be0558d95012a00fc6c9849900de01ac00880351b0e09f40a78ce7043203a403c812f0c8e04742a4412f802200d46c3827d01d202ac6ca8095029e339c02e806f007e364c10c80b30bbe10dc9748d91007a147c8548fc6823b01bc00880351b0e09f40a78ce7043203a403080790f520c2411540b3807e04fa055c03f1b263c6c2ef8451006a00fc6c980110156363c1eb849900de361c13e80e91eaa3d9c27f935b1b0214a43a540ab807e364c1eb849900de01ac00880351b0e03a403c91711b12110499889e30bbe4d6428f93071b0206446cc406f8156360401f8d9300d600440a78ce700f24df46cd80b31b32121c2468d971b2a01bc7eb40b3a6fa366c01f8d931ade145c6c880b31b2e10fc08cc5f9233102ce0a78ce7007a02dc01f8d93002200d46c38219090610b49878d950ece084c77440ab807e364c0308079028e14a46cc8487092a02bc6cb403f80c201e401f80b7015500fe0308079007e0c249a38183016500fe059803f1b2e053c673801101d200d46c3827d043205840428d9b1a1a10a46c882030f661fe408c812f1fc2365424b9021023a18cc862412f80c201e427f812f03ed046601a8d87007e365c0b0814f19ce004410c827d016603a468684291b2210c46d28d848167018403c80ab8156046405941618bce02ba059c161092202cc6cc4161807e365c00880351b0e09f407482b3015d02ce01f8d970936053c67380b3084a4cec26240b3807e365c00880351b0e09f40a78ce7043203a46bc80ae815700fc6cb80ab015f02146cd40ab8156177c0a78ce7002200d46c38d81007e365c13e821901d201e46bc84930566109400a86470a0e36246cc85a509363d2c8b887e08157360400880351b0e09f40a78ce7043203a402e80ab1b36179c24982b306ce3f243d48855000a04c42e840ab807e02146cb403f87f6004401a8d8704fa053c673821901d201e4939830b085612146cd803f1b12026c14d80d900ce360405588c300ba21547f389cd20f21d9c3d68005010604c40ff40ab831e02bc6c7403f806a361c0a78ce7002208649398d9b07f60c2c01f8d8f054202ac0578d81219e02646c1818d224102be0c89120815700d46c381bf012612140a78ce70856004413e821901d20174030807910aa3f9c83c87670f5a13fc04181ff026207da01fc0351b0e06fc0498485029e339c215801104fa0864074805d00c201e401f8fe720f21eb427f826303fd00fe242814f19ce10ac00880351b0e09f410c806100f2063c6c0803f03fe1ecc7de87670bda001c0a384ff21d900fe0c7818a806b0044074814f19ce02ac13c829f052e0a746cd8d891b1e02cc6cb84890d5e02bc6c9842b007e361440280350bbe1a4201ac01101560a7c05982a3006a3634393862d0c5e19dc36640af806a02cc6cb80ab01ae272c3008d9113c644da01ac0ab053e366c00880b31b2e0a5c6c48093053a363c13c80e9029e339c212803f1b0a07046708425091203a40a78ce7006a177c69e8161029e339c01e9362806b1abc05780348383053c673801101d202ac13c829f1b360a5c6c4829d1b1e109401f8d85038a032403480611b1a11146c981c1038617fc07241c19b22053c67380111b1a03a40558279053e366c14b8d89053a363c212803f1b0a02cc6cb83c3038234f419587448383053c673805d00c201e42ef85f51116058c7f1835d1b0102ce22880b2827f11046c9403f8126017401d821b049606f404087670ede3fcc3ec915d1f2200fc15d838b0d062152059c0ab052e362414f8d9b002202cc6c98601207a43944f183db1b2a196431b813f1a7a48346a28d8c827f3624151814f19ce3614137821b038102ce05582971b12024c14e8d8f053e366c13c801101d2053c673805d092602cc09f8d9520420f4479f863311960fe44b680570ef636143e2915c827f02ac14b8d89053e366c31b80b3027e0a746c780c9002203a415181c303ca0ec41ea41e58bb634f4903862c838701a40a78ce700c2086c6c28d8d038a34f419580e48167053c6738d91085204fc05582971b12004415180b31a7a4d546c240b3829e339c05582971b120a740598d8e82c34ca44e6413f81560a7c6cd8493052e3624049829d1b1e09e406b80c900d20044074814f19ce177c2ff85f5040e05846ca81c31b2200f41e18429027e447a0e1c11d256a40820b0cd9b1b12024c151814f19ce116431b83c90cb204fc55a84291b2205846c2826f0383092c540416180c203946c6413f8bbe124c074814f19ce01740308079043636146c680e51b2210a42058fe302c63f9c0c78d8081cb0bdc8b240ab80d20044074814f19ce017403c80ab1b2e3f5c6ca8095027e364c072848b0792086c0428d851b1a366c8d58fc51aa60ca4190832b0502177c2fa8d8f1b021bd40c78fe71fc6102c21491a4827f02ac6cb806900f2126406c802b0c02110487240e58156365c0348011029e339c03c845901ca366424d899b01b236240428d9b0c6e04fc0b084250382) (ReplayFast.packedGroup 6 0x4c6c080350306001201fc01323c500160048d8b000e004c6c0801101b603140a78ce700ba21547f38fc7116a1d9c3d6800509fe020c1008425080a177c2108d92806b004c6c0801101b6053c6738093012202c46c48d8319561ec2004c0070016004c6c0801101b6053c67381830f62363418483b50012024c04893048013004c6c08011030603e46cb80db018a053c673805d10aa3f1c3b38003007a020c7e88d9108564e52003c00b0026360400880db018a053c673805d0432085c6c58d851b1a03e41da8d9702a6060c00488551fce1d9c7f192dd006a364400380031f9a3f440fe84ff11164e4a004c0131b02060c0a78ce702a6024c0489309001100d600880db018a02fc05e814f19ce018496e807f1b2210ac02b8d930e4e434c84783cf06a20bbc4ef400b8026360400880db018a053c673805d1b1e063c0058d8b01f2365c0a980351b0e0c44218803f1b0900d60058d8b006a363c007c14f19ce3e6c6c2803b00220b5c0098d8102a603e46cb818f01b601747fd8eef039e36242ff93350ed64c52005c035029e339c005821b043203946c281c51b0d002e00880db029e339c02e80131b02363c0c7800b1fce1eb47e988550ece00d4062806f1b2202cc6c38311124a1ea41ab81050156177c038800f03261f1c6c984ff20e102ce01a814f19ce02cc01d8d85023b071400880c3041502ce01a80131b02363c0c7814f19ce017400880db0016018403c93491f8d01be0a78ce7007a02ca005c0351b1e004c6c080110186024c000800b1b1201bc6c281c701ca02cc3b38fbd020a354c6c34105862207fa072c0110186053c67382190416361a059c01101b6053c673806100f24d2403e406f806a004c6c08d8f029e339c10d806f1b0e0c44483406fa6e200d66c780351b0e01bc0488d83012a36540498d89002203148dc8d8d0bea1c5c19086f50ac64a5a037c309002636040c7801101b6053c673805d1fce3f4c03780ab8026360400880db029e339c02e806100f2365c07c8d8b201a4cdc88c406f829e0044256806f01f502160e2916480df053c1178ce6806b0c240098d811b1e063c00880db018a053c673805d006a249421882191b0a362c07c8d97007f002442a8fe71f9a1d9c3d68003001e4b7403f82051b2210ac2ef90d31b25002600880f91b2e004c6c080db029e339c04980091b1204e467c8f631b221db496e4035802636040a783fe8027004406d814f19ce01740308079064613fc00980f91b2e00d440580ab007e4d241998d8d1b0e0c9c28f8d8f1b260614144842b1a7500fe0428d8700de02ac01a801101b6053c673805d1b1a0c9c6c7818505122154049803f1b1102ae008801301f2365c1918485090e3a5c6c9403f810a361c0a78ce70156363410b8d850022004c07c8d9701b633e46c892dd0ee220bc01f40ab810a361c0378309006a1fbc0558353065a363c0c28289072502ae0428d87006a3ef403783091f4a36244218011002603e46cb832309fe036c0a78ce7232a36140dd843119f6209405a828b1b1e366c3a0857f1b3102162bc806f80260c8c008814f19ce02146c382d70e2a01ba042c323086600d44058011002603e46cb832309fe036c0a78ce700c210ac2428dd5130e103c6cd8d950bbe4bcc6c48283101e061c189406f806a202c008801301f2365c19184ff0186053c67382d71f36177c6c28dab1ff614940dc8d93104a45ea01ac01100260c8c0a78ce7006a361c16b87150a2a3e647fd932d006b20a43b3814f19ce00d410b8d851b1a00fe008801301f2365c19180c5017e02f40a78ce700c201e428f85150a42146c39381631b2607246cc85d50856039445f8d910d5a44dc31483df0b7a11a201ac011002603e46cb832309fe053c673851f0a36364c6cc8485030e00fc1448d8d0d6a363a009c3230866362c0378d8704fa053c6738219064613fc042876710163ef401a80ab02c20804009840c8157053c07d8010806b02143b38d8b00de361c13e832309fe053c673842b1b2e058428d80351b3102166c5806f1b0e0c8c27f922f04fa053c67382190922061c01fc01101b6053c673805d020a05846cb842b007d01be03080790af2051201fd0790002064a01ac4911016004406d814f19ce0174208800d030e2152008c01123c60c8c008803f1b2600d46c08191080500d601f8432802302146cb806f007e364c0358011006a361c13e814f19ce0864074806100f204bc6c480b31b2200f421680ab139a1d9c04a800b1f7a36540ff849f061245c411640b3825e362404d80851b2e01bc01f8d9300d6004401a8d8704fa053c673821901d2017403c83cf01663f9c04a8d95093e45c406c8d8f053604742ef8345113610947aa411d807e364c04a8d95093e434a059c12f1b12026c0428d97007e364c035801100f202cc08e841d22e2036420d8d8f05360d1208ec0b3010a365c037803f1b26053c6738011006a361c10c80e9094e127c6cd8d950d5e025409f841f0bbe047484f8d8e827f004401a8d8704fa03a40a78ce700ba01bc01f8d93093e365404a877d0ff208640428d97094e366c3578fa10492035c0978d890d1e18cc289851d10bd04be0428d9700de00fc6c98011006a361c13e814f19ce0864074805d0126191c8d68fe70bbe21243b580ab1b220f3c05989e31be636546cd86370d5e)) (q (ReplayFast.packedGroup 6 0x21aa241c6ed0de6428218fc595063d11fe08b936688df081c2b54461896a44b2177c5bd05dd1156248937a88971c4c6f8425b8cc6096a224c09325f11106338869887ab034c1ea443d890a41ba06ec0dd20ed10e61658e92886f19c437144338cf24a72218c5710aa5108e38884d4883b19c434a441781e6448a208c02b232110363378826880f1bf493744038e561b42178c2f125111006338928487ff19e475442518e5209421fdc70b1c590f6e074911887ab0e6c90d43cd8cd2482a1e5c56f21250e4e338869a81671584059439180a61fea0c4c18924510e3e02883d107f10e368308efe87170a741084379835606bc51b43638dca0d8a1b3c879096e213c8ee91f30b3d0d7e37986eb227e157c7b9435d8e0a087a1acc59121bd0d5e0bb9000825f199c097435385be38921a2c15f24090cf68c0871c86770e143348898866f0e0c96b433587062262199c4d921d241ea196c5851f010cae5268d548653396c0a98d6086470cf40a243218cbe19b4582431d863a1cdc9c2431d8ad2159487e86eb0dde44fc6bb874b22a21962189c30b01b2164c973430b8b22432a12fc38501423cac12f42ef8d46446c32c86751af50b6e389929485af16f42e08246858f07b493d42c38cde217211ec1fd02620c720ebc23d03ad0b068038e08857f0d041a1829d07990af671d81531a710ace1a590da855b06fc7cf42a189e21ce20fac6730de6136c26e8f3b03ea13cc182429f88be496c31d429182be3452145c2e524390a2633981f4850b1cb416f88928507221c13ec867085d09d622884c284cb121470142638d7a1ce2126c51b1a01092e96592ff228d08be2fd8e4c845b1c3c2c486a90e8508ae1c2837f15f5084e0358e8e840f05a40b781990ac908162f18d6c840726f472f4201a1de106a0ffc29d215507de23d84771de5079634b8d4c83c71c3c3a341cfa0921d1a0e6c49708cd070e220908a838308a401f411382263a820dec21f0ec610ba0ddc63d23aa0d820c7c6792265062e31f816383da004a0b0c10f02d5053e0f680618e6e01844e0830482831a5c884413f9a963b942168ee2827b00b400d81f0809301240444139a46e1732099c675047209d2097c4b50d6104766a0859d1a7d041e34b8744820b1b6c79740e58b7a007c00e861104163bbc06b917c81733b6c4eb40b7a4461aca059c199246102c693e8652815f08a42028ed48157034c106408585960ee203cc70d1faa0d041dc840124ee3bb203ac069010901be141864680c30fbc1fb84fb24f100fe32e91b0806b1a0435840138cf61772008c12721d225c2007c1eb024e0c12005c6690d0216cc3e4400981d20e32003c0eb21a1001602892a08007001418480071b0e004c6c08003002200247cd8d8526964d7a004c14f000600240084005829e000c00880050013362c07d8281015d00160038d870006004c6c080110012363c0028d89269636140e28106800b00246c780071b0e00140098d81029e339c0a9801101b601840e6919d1b063efc01d8d851f8a09844dd4009802203e46cb80071b0e00140098d81029e339c0a98003017202d406d828d25e2366c03e876722024722003cd8d0012004c6c0814f19ce054c00880db000e361480987690f4a000c1448d8f04fa362c1da82d30492078a004c0030516366c13e86c11b15001e00182891b1e09f46c583b5050636241458d9b0022030c13081c705a61a5c12040058006053c67380051b0e09f414582890506085c6c58d9b1b1e36246c28d8d076a1b0413082d2800b000c05c8011017a053c6738079000a363c13f93651b16365c117800e800b000c05c80348007000c0558d8b029e339c10c80071b0d000e002814f0156004407d800b1b2a00fc6c980131b02339c0048d8700061d9c3c08fbd08823d544f184ff0bbe4d0c44e400b802636040a7848f091a002a001c0091b0e004c6c0814f19ce054c055801101f6362c03a8005007e364c06d807d00de11040018d91086e263c2ef84ff25523d8c44e400980ea00440619179002636040a78ce702a602ac6c580750022036c0618079218e1d9c3b78ff30fb202c46c48d110012363a058c075000a00fc6c986011e3d001e0558d8b000a053c6738007057d02ae002803f1b260044061807901f24d846cb8d9b090636541eb844512b901d6002830900ea361c05584871b3200fc6c98517266502ae0098d810022053c6738d9701f222546c54075861200fc6c980b70026360400880db029e339c0038d8500ea365c07c8d8b02a6431c3b38781027a13fc81e4075807e364c24384891b32366c3068336807f004c6c0814f090a124c2488d970017366c03a8d98800f071400880c3041a37842fd81411b25001600580051b0e001c01ac68b0026360400880db0186053c673820b04223e746c2821b1b1603e43008d971b2604cc7014007802636040a78ce702a6004c6c08183000d00260de902c800f002c0028d87000e004c6c0801101b6053c673805d1f8e000c01d8fcd1b0a0c2408e400780c201e40498095012236246ca8d83039a0db416d8e1102e219d42ad8738800b004c6c0814f19ce054c00380131b02004406d814f19ce01746598cb50012362c01a83af000a1d9c3b787d905760b040c1866910aa0e140488d20800b001c00880db029e339c03e803f0002001201ac0070016) (q (ReplayFast.packedGroup 6 0x33e3968baf0e522eb431e80cf01a22ec408e87490aea05da068ce091f1a15d433f80d11ad5033e39680cd17260e6459c81090aea1cac5d2858f17462ebc36e80cf1ad505de39686d31ef22ec2084c72d019a2e4c1ce863d0b36130c5d78729175a1cac5d28ce502122ec408e886b063a2e8c2f7910f19823d542838ce2823b19fc3518bab1f2e45fc09741098e5a03345c9839916722ebc3948bad0db63e04980867f175604bc443827d15290346901812e819f214441a8a1e819b1cb40d48a1e817f1ac45d7406b8d4626fa034c3832409019e2c28a4080cb16145f1405b821a051a010cfaf028d005e1028cf0802b0cac00b834f002a005c02d80210a6a265202dc0171e62008419580170a7218744d989450e0a1a4c2ba8e091f020e1c1cb867f0c46244c4b389b10b5a06f2010c32b22d2005c29e810904d615dc29f801704d615d4066802102d200542f78996804716cc2f54017804614ec00b877b119d008e4868017804626a400a80230ea2250c37b8f251142005c49680692266265c39582c2802f033c00a80230ea2250c0bb8109118e034405f81a1002e269c2658f251152214c453875f002a01ac033806500b635ac0978667096a15d424a8d3303460474004821903fa3f8c68e84551ae9005e19580bf002e02940f68432834305dc195802303423a2c316869d218505de01185730e7201a46538f890c6101a632d801500461d444a1870100d601a44968177134e3c9415788a7067a21a433f81a10ce6268c91a8953133d0686011863082ef005433b8671133a49544d140cf91be008e29d8109004606840d686ff0e42228441d80cf0ae2239c3958577226a3c747bc817708e61c7a0d6c1a109fe008c29d810901a203344808571138e16642bb84f70a990686067853311c504d62568f78819f14ec3bd40259ad647cc0974023819e008c29d810900d601a4033806503f611342998451004a240447988d7034206b409a8e3b1a2e394c72b8e5103fa1214782413580d601a409a8eb70eaa39ea09ac8d711c604d43b488a10d1a1bdc460810900d2141c2818f7903f242d475a88f90d2223d20fcc48500d2019402d83151a7207f40fc8fe4862b0f0c242806900b600f42878f050ece07f42d6874d199e0b8444940258a76008c067853308a226dc276832b02120344066806b004a00843aa86951eba0bfc37686f1062a16642379133077611a436386430ead0c5603287630eb507ee19589d703f61ddc31440cf9386008c1f88e85019e02fc16a86e30d29008e35a832b062a0fc431d82f90a760a2408480cf00461ce47c4865b0ba60904186874f0df606ac4808d2511b118ee3628304862b0c5429986b50a76113431d477f8262080a31dc62906561ce4348870f01a2033405f8025002e19f4234863b0b3244fc3a38e5d076a0294137463b8e1e0cac01084d909fa0be423791e11aa10c5629d80d1004a1ce465389e50cb61aec8598533019e008c120832b02121d3c3bf83150df606ac480863b11a51dfe19580d1019a00843a1874f0b32136423746b58d6a1dde31087768d6b14cc29d86e306560d240ec86290ef62404479868d24921ad23bdc1ab02111dde00b80230ee7329c0f847698d1a1c723aac32b019e02fc00b80230eaa1ce23b1c06b00d2019c0328763042e038c7ab47639d36167474c475b9abe16746ae4755877e09b43aa82d4868b0dfc1a2411d80d201943ad815302391d6e03480671c8616747204757865e18a23aac9c303e11d4673c832a8e9f0b9c93246e58ae22682371c5d90e711b5633592248da3121420446c58de613f235ec5ad053d1a6e22886cc86571a6c29d832a8d6b1a4447c468f86f614aa195c109035e1a3a188c31106551a7e1c4832a8d371a3c0d488de8d333a8c952469580d2019469740358cba00d2349c54104d51a4603580690b7a1a8c74e468f93021a3c29d81088d1f06ac46e436f8dea0dbc90f468d8dfe1c044a246078aee181a345c5910bdd19b696583ba8c9f13445b8429b8ca2195c14d921e8c8f0a64241463d896212d45d7463b870a3e3a31cc24d1c72382231acf5511ed11e634084790d61183e1d592fe8497092c9659108843f0e2410f91cb1f2d18364b789d924cd18260cf89be84b71f3c12d460789a20d122aec55d09424a5a2ffcf031df211dc6ec45f79bbe3c5423b8f0c8bdb124c20745e99e4613f22f2d20d2579178e37f918c89cb1bd427384e5006517465c88c1707122f722e7c3dd1bc9080e4de82031b4e11ec73345cd95ba2a141588aac8b8f122435784b884af199c12b45a18b661a046dc459581aa119a2c9c4c10d9916365f581af187108de33a85c5046e194a1e5c3cb0b51161e04890248b07065c1b58f388b031b2c07c849d098d11e623c84710c7505160cd81448af3383418381791bb2013c05280c11c1a0c0488381731cf901f601c80e302aa01f22b4c09304f63f9a2b1c0f9099504e61c0866d0556077409c429f89a2057c14f455f840218422adc6f90cca4b422abc3891f264baa2a9c52b239e4baa285c6f90a15152637886ef0286047a15dc0e905764b8c0db452d85b209ba295c3891a2914a679c8f8302d1149e7318c028a131424534865f14e114963a38197039d1426332865d14cd13561bc8c0303522982255ca63035e28e2253c9410a36443c89c449f8d2e) (ReplayFast.packedGroup 6 0x3a22189c22903750c2e1938e3885a30adc55942b18b5a0b7c38290750a5509f63ee8e2484d7071c21b425d8dda1bc417481071efa10da12dc8b11fd6057c4ed87e10aea0e1c1b18068848f091c97682990e89095e2de92c08487145c7684205840a47c211dc2df016e16bc1148e0106ca19fc3f3901d10fe1c1c5ef41658e0205920fdc5b303f5081612d886082ef0a641218177226107ee16f870510fe4384438920081a342ec068843683471f8434e870f0b7a068c20e41f985be1c0443f41ad8ce216f420e92fd1e86119c018908283473d0c0bb832e82fb02840be41778dd64a5c2ae90ca82cb02dc7c7412986fe101a067c6670cd630f2066c56f0b0a1bbc37485650c92047205fc70909b23e0470485ef086219242c186f4816f033c09480b70e52291c06681a917d102de0678571229e02fc06784d90ae202dc27e83f907a210c42c2858f0a861c240bb4129802202fa05bc0cf017e004406780b70a7a02fc38489e109b20b9c37a8125019a1ca40f981ac816f03340d18129016e1ca40b240b7819e15c439c858513ca190c05b8748825304a42a141a38252033c0d1843083e7005487b41ad86f230da0d1c5850a8505de17383d282cb2fa40d48a468253033c05f8011002a342c0b285710b1e3c3c218871113c2136417392571a6e25040198fb5235e445a05bc0cd025205dc5f68727025203340bb8bed0e1202fc1d18b4b016e0b9c1d380cf06023ed451881ad197e04c45ef41778e36033409480bf07462d2c05b82e7070e033c36f86d315461c7444f87db063207cc0fe8be70e1e05da094c0b7017e0b9c06781f9034604a438d862e83f304a438d870f0c5d07963399132825302dc05f83a50746033409486e90e1e1c2439e8211188a2d9c6258ab90d0e07f415b82d3199504a605b80bf05ce0e8c1c380cf0dbe1b4c398812916ce312c55c82b707661ffc3ef831903e607f462281778d4616f437a8e9d0c62137c31a4129816e02fc17380cf025205dc0d1c5bd0343136437a4177956e02fc1d18b65016e0e1c36f86d3188607f418c87df0ffe475c0d08b128253033c05b80bf07460e1c36f86d30e6204a450889f3056e0ecc3ff88010fbe1d7c18c825703fa019c0358a448253033c05f82e707460e1c397873102ee0adc1d987ff10021f7c3af81a302522d74888832c82530e1c06786df0da60c6418d8e2503fa04a40d68c1b183e161498041ad89be163c435852f0dea1a9430141a38e620e1c15b83b310021d7c12b41a1819e19d48994177802a033c05f893b05ce05dc15182b114fa146448e81eb03ce059c83284e482ef02fc1d18a8b070e1b7c39883b30ffe20043ef875f1c4a095c5578537156504d635185ca816f02fc1d18387019e033439486df0e622fa45b18c47016e21ac6108ab5056e0ecc3ff87df1c4a291a08ec5850e8502de3948c47019a2fa41c3867f0e521cbc3988ab5056e02da084c10702823ffc37686e906e602cc32840cf8e56033c61380cd035e2f82067c72b0e5230b408487091862047433f8697019e30ba08ec1090dda1cac3948c2d017e04741d2823b06e104763958729185a02fc08486e90d0e2c340668be10e1230c438786d3023a1ab4158871d11421f2c09a86730c4d04d639787310ca6088c050825c823b00540bb872b133204743a4858b01b204243878729185a02fc3748687161a30ac3898b5b185e19c421b85931e3e03c455881fd014232da08ec01502ee1cac3948c2d017e04243748687161a03345f08709186226643698731070e0e9c09a80d9185e1304338811d0d9905de3958729185a02fc08486e90d0e2c340668be10e1230c406285890e920e1c09a8c2f05a2110209ac6d30e624742084c72b0e5230b405f8135021216248654135874a1a9c3a241098e56042429e8c308213005439580cd17c21ca46168999017e1b4c3988109185e1a5c3388107070e0e9c06c8593023b0a8c3ae41098e5603345f08729185a02fc36987310e3a22ac40180cf0cfe1d0c3a2838707660ac4586867504721a1c32a80d18b86353a067c6d30e5603345f0872f067a0adc55840cd817e1ca4369872f0e560e5c06680cf0b0a30b40688c310212005406680cf01a216242c580bf072e468438783bd1f0a18ba067c72b019e03446188729185a309c0668575017e1b4c08e86ed0dd21c4439d8f73016619447bc8671224d047639580cf01a230c43948c2d017e0e5c369872f02131d14083867f185e358c19e40d186ea02fa067c0bf06ea03342c78542819b033405f91eb072e38242a140cd817e0e5c0f187491aca3c2c394872b0ae61ce43228c2d10f610c205fc01501a21cb43948bad019a2e4c3958ba5019e2e9c2c2806b259202fc3a4839d073615bc3a186eb0aca3f5c260862e817f1b4c396872b174a033c5d380d117621c74453875f259212b43948bad0e5e02fa068c0150e5a03345c9872b174a033c5d3858525921ca45d689650e124b6439392d5062502fe33f8697017d033e39689650e562e943948bad019a2e4c06780d1176204243878bab03ca2ce435686df0da61b6c38e88a7113e22a443487db10a62a540fe842f06320a3475681850fed042600a86710d2e1b4c18581070e860e742ba8f85026a1b32068c72d019a2e4c3948bad019e079459c86970c323e3454a8bab073607f41088727199d)))) (q (q (ReplayFast.packedGroup 6 0x8941138c1903f23082113c2df0ae6329c3f189e5034614c482f825b0452089c16f8a3f056230ac3f083871c4a473c1b042b18e3a228442c8d491561096e29885730fc6417c4f28c2d0b0a276c38e88a110b20cac55a422789b21614744843102b211641b291d51d3d08962b98b6316b607e611484d90b0a3a24218815908b2103474f41a38a62417c5868b1115c613642c28e890862056422c871d11421f944378d151e26499a091cca70fc6417c1bf812303f2068c610815f198a181c22f84cf0819068e16f86f7016e13440af81a3044a16bc114852a844b1bdc05b8c410b5a477a0fccb5916c6069e0af84d10c0d048e37b80b716162c44571815f09a23ca42d781f91079033e032823b00ce15cc6538aed0a622e8c37f896112c61ab43f189e5143e2ce45d68131014216bc0678ba509b2161474489db086205645d58459081a3a7c933871d044e089433f88a1113e1d2442c88230fb620c41c38d49024611f418b8e2507ca069c9b98fcf0db1033e09886ff12c2258c05b84d108be033c5d589db0aea383c2a5423b84b608ec2f4425b97520194493874a81a3117c268815f0fd61542032c0d100ca292a068c0d100ca28c20f0c4a5040103460f0806501a107860f0806700ca15cc4f28a470a6228f437f8ca71402493c4f941e180ca290a0d1c9db0aea0d120bbc15f226903460d78a4080cb01940d48756819b48fc218406585a215cc0338ca7019a01940d48bec80cb14c42b98ca7065a19ac06889e50b3606a4050817709b2019474480111df63bb4054926906a236820bbc32d0cd603440bb871307463bec88e82f51b7505de5f48be108be2f7c4bf8983016e2d2c93480cf17ce276c680835124223952067c4d108be16bc37f86f90e3a228442c8823107621bc44991f123ca11f47948e470c82499c17082e303c20f940758489031a08947dc40cd85a2096c5d8858d0a62309458a832d00ce033c06684d91d1216140bb89db16ce1c4c19340cf976216342988c25162a0cb461884d1019e181c62440cf8a62309461884d117622fb437c8067016e033c0d18713188a0ac45b34327864e1d1a12dc531065a0b44335825b00cd181e92d8cc48a57386c373425b8df202dc43c88a10e423e5c5ef8ba3183e096c387869d023a3062068c0d116150b4629880b717ca30fc60e83830dfe4b3211dc573229105de29586f905be166c5f485af047608a470084d106ca19fc5f087e700ca1f7c3a4838706a5034605b871f1629033e34b8671019a041c3a180bf82ee0342033c067149227740d58c3880cf033c3ae82d10c6202dc1ba834f0a6a14f43bb86f90f060dfc30383bb017e15d43c2893100cd1e160d5834f07760e1c60d855b0fba0d4a303c37f0df214f429a80b70f0a28f451f860714811e16184834f0a6a18e429e83750356306c61383bb0262057c1ce816d1c4d1e0e31882d10a7a0dd43bdca1f03562e9a3bbc6310a7a17a652181ab186502fe26c87091f0202fc2f785e9064d1da60af90268ebb0b44318853d0fc61d4650881ab16b91d2e3f18b5e8b1b05640af8751186111e69778744883b135c32442d185a216345f2841d146214f43ab441d97d628c43ab8bed0e46199405b853117be1bfc7c78573114e1d7c450886f10b219944c2832d0e7219d420e82e717d213b409381250b5e25bc23c876317cd16362c6853d0daf06bc3a5458d8eba1b5c2c683830df202dc7638a4b036630ea36bc383016e15cc3b48c4b0dae24623b4c75d07061be405b8ec70352292a3b1c70f0d1a1bd23aec1a914850b46318853d05a21d6e518875783562f8a2f4c58323c10b4631882d10bd11d565ac857716b51b7e5d1857717490b4629e858d0df214f436f866505a11d2e0d48a408bd318c429e85e885a302dc43c874b110a0e1c7c6867f0d6606bc168475189b23a223a5c0b70ffa163415b89f08e7713f431d84dd09b607ac0f38032862b163c18a46df87060dfc5c945fb8b5241440e745f18bf617c408546dd8e1e1a8c3a545cb9b4238bc1298e4481f703ec2e545ff8bfe1b6e36d847508e2374a36dcef708f6375a00bc017061f0c3c238847b19e91b1635587488d6b162c3a3452b871214ac8e783528d2b00841a3455f8dde1bcc2af469381aa1aaa2b2c58b077a0b3c2b2459382d6058409e89708497108c12545658982164c92e435f86be32642b242f58b1635fc0b582f522b11a4607880a6827316b405081388bd306bc6194015802a17a2336c0150cd9179600a85e4872300541c841f5802a07d20a7c015029d062e00a818a82270054089468d802a26e2324c01524ad018600a8060849700541254645802a3f5a002c015000918fe00a91648c7b005431f4635802a39ca313c01525ed17ae00a92da8b9700549654593802a451a2a6c01525410a2e00a828a8a73005494044bd802a12f2294c01524f1146600a92588a07005488543ed802a0fb2208c0150821139e00a917089cb00547a844c1802a3e12253c0151e7511ce00a8f3c81b3005406c4033802a00ca220c0151e4510be432842e88670b9c38483a320651076952897104d2445c1a844078b86484a1bcc7271ca90d8e1a892a4865b0e0c1c28afc865731046538d4916210c9e0cb816909ce14a218ec299020d0c6e7aa8610862b1c4425340cd8d2e161408e80cd1ffe1bac389843722a2) (ReplayFast.packedGroup 6 0x3d740f68c0b03d6079c0ec92a505ce263442c812502f6304c8c7832d181d05ee33c8ea28257076c095817b0f321ca45708663244905ee0bd81db87061984394922482f704ac38d83510dee1c8c450885902f63d743cb88f082f707640f691f116a504ae39482cd02f604ac19a81db097e253a19ac7010e3a228c39486f714720cec4ff417b866a05ec32e8729129d05ee19a812b0e021c7445487611142228c39486f7078e14ec2c6833b0e022bf4298807b15fe04c40ab817b110116362c688f0878f1c0438e88a30e521bdc19d87ae866b0b340958b070da50c9e2da8e6a825704ac38d83510e361eb210dca5f096e29120edc65d129d04ae09582cd0e3606c629d863082570b34380871d1142216445187290e360d4437b812b0a120cd43948a351f1e47c44e28794825706a42bf871b06a20b344f887010e3a1ca432f88a110b247c40ec8f5d064e077c0ed886f136a25bc2d7812b0cbe1ca437b8878825707647ae87010e3a22a43b088a70ebe2284394871b0dee1e4c93d82ff02420b7444983c7025e12d434286830d7206c4095821b02ad0c9e5cf9224859b0b34380871d064e2282166c71b06a20b343d68dc90e021ca43cf87290f5e198c1c292248f5f06ac580479f8f3e27fc3318f8e8f5b344c163c1ed058e1bf674286078c0e0bfa2f4c3ef0a71120e16f823c859b0b3424185e90da71ca433091e689070b34380871b0e3a22841a886f709061a6633c86988c8f3e7477791408c7315bc65344838eb623c2166c2cd0e021c74450885923e21c6c1a881d91eba1c0438e88a107321bdc47842cd8e021c6c1a8871d114221648f881d924f60bfc7ae82e907fe0134052867901860b3424182708c07198c42e43278dee0c9a2e3c8db0316004c378800e8aff3b4c70b8bfe863f0c7c301455386f6154a076c0ed0b8d087e37e821e820b1b4c082447f890e15fa132c0e304c9112e3768638863f1c4418f436d85ca112a1a6c3690c8d0cc6198847e826f0db409b4079869a01e20dec70503791cbe02e8fc6820b1cbc08247ab81d24ce2003c187000d15fe0c3857e8f5319d447541f591de07d20a7cd13029d062e689818a80471c0c011452789aa197c7698e170a4d1e9e74192d302911e961c2837f15ed1e561c187948f3f0e144ff4799870a2b823cbc37f166d1e561bf8a1c8f270dfc5cc479187060e14582478f87060dfc5ce47858e2a1bc43c2853886b30d0c23480d5225e0d6231cc6f30c723a22279cdb324490cb6387832c87e7003c91543eb87e60fac46d86b50a5213cc281478989e61bd23c3c5b11f1d0cb6346832c8f0b1064308428589a20a12292c4d90b0a149474447838e1e450469581e3026e1d123bdc3a72566078a3bbc37f070a29e23aec37f070a2bca3adc37f07062e6a3abc37f070a2be23aac49b093a26fa3a8cd7f0de91d2e37f870116dd1c862c887488e3f36b46f746e78e5a1ca454f46df9f1e18fe37e863e8bd30e0c2f446d9870a0dfc57a46d78b06065c89783008d6b0fcc1f585388d430b9c7ae913d06e10c86190905b18150c4e16f83128c7f1bfc3808b6c87430e8413846398b0a160c3a3460787de0ba415845e9870a2c0a271c4e3094d16c6396872917b116361c2838314f5034616f80d08ad7043498f4565802a15462b985428a971cb43948af68a57232c84c86a508cd096e38983a3222e46e412d44cf9526057c55344cd8e5a1ca45ce43a987521a846dd44bf94e2198c50544bb870e475a244c10f1eed11f606980c105a910ce8d483be88230ac427e40b1a37202c2206c1a9035e297a1d0d08d04e50a2e25385b905150e7e38983ab0d690e661c1837f070a2baa1bec031003e07c2113c72d044d0d8626b852e86b317bc2508342868b275c05c81f0868713642b8846f021e15aa196c4410de90a8615086f4865713b437a4327870623c218dc4bb097e036217ac39f07420362171c01f08210b867768d2a85a3377431f42b1824e0ac212fc66f04bd0ac6092803284b70bb41b98eed068d089e3948bd0834704341a141238cbe16c2033c31b2235019611387e300ca089c1ba806681a308a4068406780ce089c3de80650e120d3c1dd839d02460d6428c41238562019c0328227069e0b44799853d0c3214d431c82e10df20b8c39c84f706020b7412d812305ea068c18380491a05068e37c8a45147e068c51e42f58df202dc5d18bad174a1b7c22f87070b5e1344870412382462e9a12dcb5d04b62b8a171c6c7077d0b865d48b5f1852290c619876918390b4612e84cd13c90ac6033822700ca0d3c705425b96722d6c5ac8b630eaa33146a18e4684773bec1d18433264234aa113c0650a7a1b5c3ad4225a1de3d820fdd27f0d9902fe34b8671017e041a091c0b7186a309c5ae8c1b186e117c26881fa821316640e740cd8d2e19c4084406580ce019409180cc83f315c42b541a38b5a1c14067c57709a2330a066c0cf019a30ec0d58a4a819b033c5d88c3f1356019403385730346329c5b38b1505be16341be8531184a15cc4f28c49045203441b28c310fd2161443980cc82cb117c09881fd1c7d033e0338065019e048e1cb8122819f08ec335806500ce033c1cc81238fc218b2067c123019e0dfc0b2875082471dec067c23b0246033a0d1c95507321592091c06700ca15cc653837f0a621f8c4f281230346)) (q (ReplayFast.packedGroup 6 0x1ce431786310bb2174c17f83bf07761bcc37685811b9e0cba046c5430ae61a6439c862f0c623e242eb85d9025a0bfc7ae83071eaa17e41748245024e023405486da82b729d46358b35172204c42e5412d871a198c8e98d5c815f0d24294897111a102367838f030c6e3b5a038c0d7015d008e29e8023069e0dd43f1806524c21e9c26a8615070e0e6c1088071015e1aac04681bc815f0314494408d8fc649841c38375069e019430a87a70736084403886a10d321354681832909ee1a0439c8b61161e04c43134071988629245b28c231d9e2ada037d2a50b7e0caa011c34f06ea1f8c1ae80af00461854930839b073a1b5c42d806f00e219fc096815b135e02342cf412d825a2ed41288aee825b0dfc3068c5315761b4c58b406f869e008c30a856303761a6405787e30f4e0d741ba839d0dae216c038867f0e8204b40fc806f02b602361bf808c83f34bb41a6863880df0d3c2b187e300de04c40ad859f1299056e354834f0bd60efa096cfa700de04c40968b4104a22b7a096c1ab151a2dec3698ae480e33e040fc89d10b7d008e0dd834f0d3202bc3f187a706ea1d4c31583bb09aa0e6c36b885b1f4e008c03886810c06151a038c1ab18a9008e7d380710d02008c202837910ca3564098886f00f629dc0e08a8680e301c45a1812d153901c6038813103562df2038ce531c4e391468b8e3b07fa056c038807b055906ee1a78699015e0dd40dd856300e612dc6ae857909da049427b84f91df210a477f8f550be617e430082071f1a0e740fc41bb815e0d3c1ae87e306ea1ca412a87530c560eec26a838707360c4c0dd821b0c071aac06288e88437336c10d41bb8d0206ec3018a5e8a8f3b642a381ab1765151e11481ab162d0de67298e271cb61014355874123661a2c24e8e5906f2395c2a384b718dd0bce37883e084373e047808575080a297c10d86d9202d06ee394867f0d023e0452f821b0db215d480b40af815e31640d58a50815f0d3c34c87e306ea06ec05786150eaa04c44ad8b87151e2d1c1dd85bf00f60e7436b885b03f2349c33f874102be0bcc5bb4755869e158c3f187a706ea345c72b807b0856248c72983bb0b7e17e4300839d0dae07e2057c34f0fc61e9c1ba87530c560eec26a8fa7015d06ee1a7835d0fc60dd447f8a63143228b41dd870706fe0e7436b885b0376185453486f90b5e16fc0fc867f0e820bcc0678a5883f31c247c08e9d1eaa12942af81f90b3116fe37885bf0b8212be158830083770e1c31584d51f4e06ea057c0af026239147298405095d02be5a38b8b015e2b9a3a9d15323323e02257cbd5165906ee5288a19145a282c53682df045216cc20281bb1daa19fc8a98f80831b04c456040779c7234043a3406f8bbe345c7228e271cae396403b807b095e10ac0c6806f1ca6180471d46d3855e077410241bd955e2e8c5ac81bd183d1a865228a1113e606f450f43138cba293c5018a13144216cc340838506251a660238ff1060d1a1652981ab18b51a0e53281311705158e3aa8563077d198e82c84271aad06f62d98681037909f6303827c8c73079c17f4295852a1aaa303c53f0a76198a218c5db0c0d09f6218827d14e6312431c8adb00f60d245c789eb0c6218bc2da86630a6215cc6348131227617642eb88db078e0524093804722be33a433d80a1166518e63f1855b166629cc5c786630a6215cc63487a70e7204c431c466394e606ac64946398c62189e2ec85d70ba60bfc7ae830705d20914093915f0b95156e26a863084fb09f429e8c91035629c213ec27d0a7a30dc0d58a4684fb1f8c1a7827d06bb342426a8b3084fb0d7429e834f22d214d43138c8514c22dfc5e58c5707760b7c2ad838704f9189e29e834f22d212dc2cf86270c720dfc515463980f60efc86c82751ab9189e1bf8a9e8b3f12dc1a79169077e0eec15186d70d72221444688530b3e15d47c085ef0b0236cc677460d896e0efc15182d50d7203e44428cd919dd0d7629e834f0a6a1e9c30a84d507760e1c8b4825506ba32f43018a6116fe04c462b4603896e335c1df91130c4d135674284f9029d0d763d2835d096e06ac4fb8a2b14121cb48ec435d96fe322c5e58ad125a21f741ae412d80f604b2218c43118290a0e141812e886314f426a42f3886217bc22c912f05e618322c6c15f17f514261c18796899b011469c44bf82be1a3a25dc9b524ce3a7c1438752878f4adc31d83f70a510cd625d914086430114882827685e70f8c372414f829e344c0f685c713164adc1fb8538859b1ca430142c785e608d40edc37713ea0582095c1ed07e2171a082c12b020a285c0d48b54820b04ac38d83510e021c74455880303b628dc4fb810514120aac8eb8387071228ac7ae86470d424504695828f1b622452082c12b03b628dc4fb87010e3a22ac40188a10fca0e0c0828a2b07121a3c1d9815f09aa0adc52b863914e1041638d83511eba076409581db03da299c0828a3707060b1c284922483b706a40ed42c380a633aa0edc7010e3a04ac16684cd03b6228458286f705850b360958aab03b62c1438d835105ce3d747bb8db1059a13546e4853105a6304c5f982af1c950b3609581db0f221c6c1a88f5d03b2302c1908dea83b706a40ed42c786a21a620edc12b0e360d440ed84cd0f1e263438d86d5058e302a0edc12b0e021c74450871b06a2) (q (ReplayFast.packedGroup 6 0x8c1678349069e0124961808b008e02240618305003a082c3788277048619dc2ee42438c5a1a7412189da84ef0b3c02c8049008e081c030831284df09bc13b867521410c4e1a78630859f1a6402c424b85f643ba02cc0230a6a092c317802300b2092c172839280b3008c29a8058828b1d5c7c74059849618bc02c83132412092c1678301060e008c318814f03de0512167c3130046092c16782fb07270c9c31842cf80b218c417f81270046482426a8145a38a0eec29c82eb028a1182125c7e30495084e10d821284970c4c16780230596167c125431380b20efa168d0070e8d0166103802306260bdc168805886270164189820700c10c4e011834f040e016417c83270625016602c83b5069e18b43f0863086c3049c20e42d18baa3b7c90984e280b3008c298805884e71ddc91240af89be3b7a02cc059015e175417b919b004502be011834f0c5a1c5402c82f7040e02bc78c82d0815f008c26b8059069e18c431680af05fa0bdc37284fd0e6e39ac8f085f30d9a4884139801b009e05ac1a6c00300c909ce31884d709fa1cdc31691e10d9a1c540e483bd03e2421c13983972535000e4e790b9085236dc00181751bed02be02c82f70046135c05785b71dbd070e70e8e151c2502be02c802305ee02141a7862c810b16f4735405980b214c401140598726081c02c806180c20f1a02cc34f00b218c40118393069e0d2418282e9069a13d439c86f10dda021435d85170e8501661a78393060a1bcc27e873706920ef41758ff505d20d3437886ed004618b405780590c62070c36685f906c1070e21880f3038502be18282eb1fea081c05784618dda1e1420c83618e820d821dccca70c610e4e1a7812711b6008c26b82f9040e1924189c62f0c5a270c27d83928617312c25a8c3a81530c2c08f40238046081c1a780a905fa0c4c0f485db03de1592189c02301520bdc1898207069e0ee42308ca7015249441dc446180ae18b42778f190a050ee601180a905fa0d3c3168313077213f437585430e721aec3f0907f1f8a157a215c7a524921d721dcc023069e15421c9c42b072502a61dc802306260d3c2a184f909d602a418286ed0de24294230907f211d118635d862d065e1f82218c6bf069a18421dcc313077200c4011801d015e0d3c174842b086218b20c6c9fb031a2a42215c6770b7617721dcc023069e150c011834f040e0c4c1c9862d11b60ee21c9c6770bba1bc42dc842a8627008c1898023069e0e4c00e862f006202bc174843189da21da1f7ca49096a29021c9c0230726081c1a7863107ee176c1f782b1015d0ee62b983b90c7510ae158830487270e4c46d8023040e0d3c318862f195e1cdc1e383b9824e0be4196439380460c4e1a7863103f2150a011c6990045023625884b314c5008e011808d060e0c4c1a2c4f713c90c4e0468023060e0c4c31888ef08620a22189c307024e0bfc17486f10dda1bcc7ae89d7077213e427b828923b61ce4315859f095e0c4c7aa85f90cb244c493043138de21bcc1f086431db9023604680230ce244ec2a18023011a156c30f831306fa19c489989e50e4a13a427b92a506021bc41c9829b243e347c23343138d2e430a046c08d00460d142ed86310c560c4c27a91da868b008c1a286310ce614a21fdceef045e232a1a2c023011a0d14189862b0b6e167c0f481ef095e07d433987390ae601c421083e108b244cc3d384f70986340c0968a49148228f42308a3e86270c4c2de861506fa01c435183fa868b0234011867503da18c431585bd0e160c4c3518066811b008c04682e50c6218bc0fa9160811b0b944f4870d09ee13b437a81c923b616dc1a24023811a0c1c27c8022810b1aec85f4023877e008c2b987390d8e02121aec46b0bfd02160118573010a023417f835d0b521624225846b07760e6c16a80f10bfd0d761ae85808773482440b83b8817310ac69c408d810a15b401185730172270c04640b98ada008c04285730a8e0bec09280b90b3e169c6e480648b4f169c276853d0ae6270c195862d0bfa04b205cc9e909f215b401185731386008c2b6808513d2107c05c837d19d645341ac846d0bfe169e1ae83be8b3f24ec1274581877603e414982d48adb008c2b986e313b9107e7ef83be8047107c18384f9083e008c183854309ee186430f90890ea604b40324563941a2c7c5748afb164a1da458d441f883e150a2adc6cb077d107e0118619010a187c1be841f0046021430f855b00ca187c046812c8ab71b2c4f3408d80ae13e487f4085811a02142b1853d0ab5158e04680850047150c38d83af004609f2257c539095d0236705808c8a8f22dc27e4529a276150a046c1ed21ea01941d7808d04f9094e7158e3704a6367a25bd2b5119618b2202cceb080910ae75b842b1d7510e67aa85f911ed0b8618582e0880b194c32a809d03e50f761ee91e087fb07f438f438d8d46232a1a6cffb22de0ef2042c439010a0d3417f43798c2646621bac4630ad90d7636485a68657014c0e486f5072216e40f843298f4a13ca189cf9b1f3a0ee2186cd25070a27f2156c5fd040109466768d3508f634c210dc05500ae0c1a103c349127623420fcc5730dc50236011808c837b27ec560877f152106ee116841a811b023431786310a8602a42da85730e72176431d82f90e1e0c32054c573234502362a1808d0ae6) (ReplayFast.packedGroup 6 0xef2129c0310c5104e65eb8139174100d611586628063002c17e8351003a1944741862107e242041448b31006a181c194854b05060d6401890fb041e09141678ca117222cd420e8252859f0fbc5748b2f059e2c921f7c5b117ae31945c68c8f045204c425a8e48850708ac31383ef0b661a042d88ae905062c921f7c22b07dd16c615786810d662214443886f10ce070491a8b488a9706ac56a40358c7e152c3ab86d90f4a1ddc38e8681114e08f4434875f246a00d425a8ae48a9719b491283cd8e5a1ca42a585b1079a2f2a129c1fd04a519b637392248ca318dc1a840d18456034231bc53b003903460688a848aa72e0c6478553179d168633b91328b2b19c434b854d0dd210dc32885951ffe12846a785990062034c11f40d195962b6c5608a9101a22a82295cbdb18fe0c0464f440597ae2d245e28bdb03fa117c0508eaf0d22371219eca8515d22cbc57d8b1f0603057c2a9400b80160c02135c13d080908f6157833c801708f4135800a87fb464c8ca839b07790ca653a89fb14de286c53282cf8d0216cc14140fb81f60ef2135c351003a1134372423d8132025c12a8351125d069e64981a714e507361be81d9039a0512105c66f0cce2cd2005c30106a2007418281d90a7609ac00586210289052e0a58b24828b051411585630726198c0a58277034e082c42b91f084171f6c1058b7918fa2f1462882df0e0a08f2105c86d106233145a48f7f1775069e5ed8c69171e1da463f414b98b62f3c63981a7192505167998db30c7e10ac36f411f98a6321463682cf178d002e135830106a22cc418281d90016082c6d9801d0456181c33180898b5e1002005c30106a209ac0a58b31003a14ec18281d9002a0ff40a285630112181c2d0800b023e0abc13b414b9c7234040a5411f83d207bc220811f06510ff60b6855901a603541ce86c486530fc40f481ef0882129c31e8457088a0f842359177122d09de5658ac115221da4550400b95aa323c5e782af001505166d9863f04ee0512167c15f09a23ca213bc63f1b661b7c19486d90d0219b2135c30506020d4400e853b04d609dc31b854c84ef0b3c314420b841609da167c30506020d4483e801d0a7609ac69e81f50b6e14ac84c88cb0dea00bc22c867f0e7a1bec0b782cf04560d242b180890cde0ef415183fd0d66221441d88790d9e1a1478e8acb16f20a0c63e43fd95aa2e0c1fe8c8e859f1c74450883b077a0a8c345833d059d1a2e333866f16322c7478e8b228cdb1c74453875f067a1ac433682af096a1a0e6928af08cdb1ddc36f872b0e5a2a5a135c3d5232500560f481ef002a0fc42a141cd8a9a0734374826a8acf334c2b343a7874e40ea32fc1a914e517ee1c1837f17410fae4f086e507d6150a2adc55b178d1746703865f1939167e3418c5a8b230b9c695816101aa4acc362456f98ca31f415c8c8e85232f742e88b910522320218ec601063a041a2b3c59f0b2112c696c86aa8583225c08682c087df2f5c6328c7d171a034459741078d2e0fbc083449f8b0a15bc24f85670dd617ea201cf330732326c5e98c7b0962057c22f8402896312c464d466399362f4c5c48c7b1656034463046578cae194435391928cb30d6469483428bff06a42ff45fb8ade16142fd46558e260d0498f87468c9327ac4be893f1b5e2722321c24d039d168653a8a6f14a6296c5328a7309a215dc2d044bda14a1b921e5c371097a0f2a31cc5ff147518de374843689fb13f45848b5717ee2e845fe80d11829052e0a5874901a61a4a0d9c1b314e9189e6518b9118d62cd464080d117b91836689863c8c071cb43948bda8c033cd47d387448bff06bc53245eb875a11e22f4ca2f14ea283450d8a3b0eca29ca2ebc903035226422e9c6e50b9711342a145038a0630322c8ca550b2116ee6448c7b18c229ac8138b888b7329d460b81b3836632522d4cf7d1afa1d122cfc1a90b3d05c6951817103321d222d3c5911611140e2818c88832f05b40cb81990e8d16567be8299075a00c42ca459f945e0e2450d459183522832088c111006504ce3d4804d02650fbe8558742832719ac643408d811a0fba01dc03b03250f1e1fb919a85371bcc376829b07a2112c23391c101aa073a0e6c6710d2e07342a686cd0dd24aac21b41cd8a9a07341e345899a9e119c3a480d50d6d0d3e1a782b08b031a8c387806b03fe1d122b6cb7505722daa2b2c72d0e562e5c0d78bbc8ab70e245bd4551978e06bc5cd43158ae214cc18a449fa25e414496440bf8d2e1c4424f80be8a9b1a5c05fc0bf0e85151e16f85ad23fd140e0d98a6a89fb0e141c18b0889df21d426a816089c710c451d44d581a609044fa44b38d6a18ea0a8c1c3002e0544101441d883a29d21fbc3f70bd112c65e9822916550bce37982f284e3239413843c78dd20f1a185c4b30615118614486730a9a0a6a218c1ab0352301a20ecb91026231aa200c6f91dcd0f1e33884010ca10dce6d8889706e50e4e5398a5314b628bc53581a714190dd61dd866d0dae16441ba434f88ca0d0a13bc63f059e1c7413b88a10e621cac39691bf177d0b3e167814486931cac3968bc486271cac3968bbe859f1cac3968bc284ef1c747c788a110b21d748c786d8848710542de917c8417199c335866f165102266358a7517222f7464a87691901016636f87570f4a235436c401d80b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4e40b782e9001619d401a89e1069e12f201ac16f05ba002c0188675227601641a48035014203440a286f9019e2dc45bc8b8d09a20ae42d68f86819f09cc01a80ce82ef00d454882831595051663d8ad7192e2e241808c0c81a306bc5d040a1849e2f3a02cc00b0cea44ec319824900b202840a280d1036a082a068c63f01a2081a0a2c20b036a0512050c63f014205dc2848204814318fc0508a8c82df002c33a913302dd0ad600782ff03ce12ba0b7c00b006219d489d816f07de01a409cc01d04aa04e4314429b8356296a034c6f90692064c127829b16e22de45ab84d10aee057c3358068853700d41278273019f1be40d78c11019e2fda142c1af09c50a0e37c8ad91582033e2d680ce84e706bc5fe424f980e31cc56a815f0aa5064e5d081af179d05be00580310cea44ec37b863f00b205bc00e82550e7204e40c9821f04d6093c3e6426b967a2d1c59d84b525e9087e5b98b3f043e2e020c9c63f0dee44ec0c9871d114220ec127825d84ba1cac36a83570356288212ec1ab1445093e33592d0832718fc122863f001e1c7445088590fca093c16f872b06fe057c931836503263234111914b03b209c2127ce6103b213dc1824245977a31c41bf872d1c3d087e395837f24c505be31f8675227609240b78509040a082e31f871d114220ec10581af169a0ae459b420b835e2d3a103c1af151108165b9872b056905be31f863302de06d60da863f037f19ac69241b58c7e05dc38e88a1107606d439581af172a0d5c36a41b5835e2e5a0bbc63f0dee1c74450889f0fca1f6c0bb81b5097e30045f785ad050906d65fc92eb18dd05de37b8bbd17321cac1c1866b10f105be05080d1028b06bc54940d181a21cb438e889f11561f6c401814506f60e246fc88ed0766498c0df81b50fa505162679135154903460d78aa681431bdc5618a9915762b3c7cb872b09a2151a02cc63f001600c433a913b0626016400e82550272028438e88a1107603442b68b408273451434b812987360e7418d90c281a30c4c37b87231142227c41d88310142034409482b918be199c968412998ea04a463c40d1977e2ed47bf8a268143320c5e38129190d016631f8059014204e406882df0aa104e65a981af16f50346068871d113e1f6c18c81fd035e3022068cbff1906087c5e340a18c7e028406881af16a5034638e889f0fb6034409c8bf107122ed209cc8a1107640042a883890b19034663a8bbf25d62fea050c55b17fd01665628a9b157a05dc5664031825607b4011835100620bfa01ac03516e21c0c5c640358e0a1c1c632400b801602840b78059040a00d2050c13901a2028402c81448273002c02c8035027205bc102c24f003a0bac37686f3066615c489986b50c7611bc33e82f906b2118c1dd839d0a3105be01a824f003a0164005815b85d21bb41998571069e12ca09cc0a11b660164799863f01a209cc1da80fb88560c32068c637006b00d4050852a806b0164005844b0142041401a84fd01a20cf420282ab03ba081409c40a18016016412e862880c3015c97d405980b241f400582f705f602841dd8583125d01660b7800b05d6028400e82e9049e0fb437885dd0cb603ec12286210de6018474182f921020ac4222827507c2116402c8207003a181c0ad82cf0651016631f8345079a01620b7c6370143002c050826b02de0414105867705d61bb489986210c923c5c25383f705e60de48a9874282df002c378867304d60bac32b88ef094e11940b7907d05f60bdc497426b8142002c07d81050de2082c33b85dd07ee2784324420b8de6082c2b892bf07ee11f4372420b820a0344105840481f70bac17486f10dda1bcc12e828908c20fd431740a180160bac22580a105f603ec0828649094e07362b992b68143002c22586f10142041403886490cee0fdc2ee40a18de219cc14d828880e314ec317403191de0fdc144400b806209ac17f801d0016014c038862106fa02841fe81f1039610dc1ac81cc8417082c14143458eee1b9c7c740718c5209ac050803100e210cc00582ff07fa049420f8053049e00740f483f108820cac1a2835d0bb244ca1a2c8cb0e7a0eea135c0a1093e002c01880a1068a152c2d081270732041431f86970ce209ac2ca840d1f1e1cb46638a9317360774575440d8c7e1c74450889f10b21f6c4f8857f081a35240d784828b2b19ac2bf454b8c5211f623e852b820a127e2ff84e288fb27841a781e905120fc43174405820a2e3c2958c14868b0d140508595020a13f40d48638868b18a400584f7006242048a7834281430284129c53b0c59028631b80310016420407d83450cee168c08284fd01a2169c78b865f0556094c6a392af014208a420240a18142371a1a2d081068614ec24f434385a604141cc84fd0c4e03442d382b704a702846e540fb8ce644ea018c00b0062194407d8252840f2b540d589fa81f70d44103801d068a11f4840834322660d6423184510d8e115c07d4483940e2c8458b8ae509062bc2215c1dd085637aa113c227244911f6338913287df16ec63d815f17a509de13b89fa868b0fbc1a281458ac600d406881dd028909ce799827287df18fc27b873913ca196c0a28db304e60ed40ee865b061b3e3c34181ab06190ed66d9875d244909ce6d9827284ef09dc56a429da2ee0ed414a847d242d08466a38211053a) (ReplayFast.packedGroup 6 0x31c06491c713a61ef47a7810506a20eb44c8897d12be1a7c48140598026002c38884d70a6201644ed87e10d3a165c40b802506a20eb429980c3052607ec26b87370b7e39ac76882e90426106420840598016009400585310026016404440a1a35e091a044c105050a028202cc7110a9a041c02c81408027004c00580258a660072009c0130112002c0128123182d00960098089001600940678105035e14c464a40258026022400580fb020a00940d940fb8b6a0472009c00b0112004c06781290bf6047c60a8c0d0a160f9c07d411f8016022409480130a62033c08f86f90afd047e2fd86030cce047c15b8879110a1ae4299830a823f06bc56a40cf8b7a1a8c2c084d2802700940948013132204ac04485b500160f1c0b18aad023e0abc5844013819e04a409580890b6a002c012814503da004c68983c6828b0adc08fc2d3258e180c2fd8617023d033e0948025019d04ae04485b50016047638886a30b0223dc08e86108253022400581238e2204142de86a30b02184426988f7023b10643518de281f714cc5f640cf95aa06bc5564089801601a6299862e804b14c4005c00b00d200944ed87e10d3a067c02c83ad0f7a033a02cc67901860b1414c83a0804b04ac012811d004a01a4011800b01f617443018059025604a41d7812303b209f40448c89035629aa094c025025616e4005870f00d20094095805901f6008c30185d10326051437c89e10ae2136409492270a1607641f188db0dca11bc093845906a2150c3468cd105fe19fc29c8413065e1d120a2c0230a050166095802500b204761bf8bcf035628ba02cc025001601a407d80230ba204ac387811d07de01641d7827d028a117c1a4815f0df222c466888390cfe47b42a74145853631ca02cc02307de1be42e883490e6a22c43f6883900b20a42094c1451829016637c8129028a01640af8f290d1e193a02ccacb00b22de20a2cadb00b22e3a08ec025001601a407d80230ba20d241248aa117762f6c4bd8bc5023a2f4a094c12916ad04ae0348023036104a616f86f917ee30545fe87070b5e057c26891ee823b134422f86f91162489c2858eeb10da077c1f2815d0975034635180d107f6254a012c0690016008c08e80fb020a009409180fb03b2342408e812903b203ec095837f028a053c5a285e31675053e3809249035628aa0a2cb6924922f2a094c1290e961e1a094cded044d048e4f084d90e1e0fac32c835905f20efc1648374804b03ec684811d09e600943a5871d114220ec091814f06fe2f32091c129190e317c15c8c78804b13cc091870f0256056c7928145114e22a43af8853004a0dfc5d9415b843e0dfc13541458dfe1c74450883b028a053e1bf825c828b1bfc38e889f10621f6c453875f00e6091409884d10a1a15d44df81e30cfe0e1c3598353062e2f2c10a924882570dfc094412386fe04aa07dc70f0b7a19d435186531dde03ec033411da27619d408e40fb888a1842068c4390c6101de1cc8565244901a6005806900ee186c00e407780d2002c3f0861313b6067c38781ff075a035c14980770b320ccc1a889f11a5e174c30d804680ef01a4005870f13b616140cb85730fc2067c1d6829301ae030c0ff89570c261a7407d835100ee14ec2af808b01a234bc1be813d03920e44925803281a32a84565818d02be389a034c0fb00d2180c115800b221a034409183af003a185c0a783ef04ee158c13e85af03ba1002091c0d100d203ec21885e8823f130c1858cd481a318dc0d8800b0e1e149411680690b6a03444df92150b1607fc30b83ad0c22030c20d8201003e073405182f90685034633f80fb00d2002c38786010a4a065c06882d306a2048c88686030456047c58482b70acd048e1158626823f0abc3598cd3238503461698a8515b62a842e68acb0452057c73b406980161c3c068806881f7002c0918105003a186c005811f0246041400e8617028a053c0ad80fb0dfe2da40d58a1282b71c0407dc15b164e36cc07d415b964e0ed20a7c67d22650516005811f0246041400e8617164e1ddc37391e7151a06ac4f641238016047c38780698b7a1a8c52e8069024600743a18745073a05142cc841509420bbc74e414582b60682091c00b0e1e048c18e92b48247002c351870f0b7a16043088069088a18c208fc0d1023b18dc08240d18e1e1a8c03592150b1601a431b83ad01a2186c14c84b681a301ac2c5870f0d46047490a85bd0b020eb431886110532104c12140698ce623dc12b86171ea900c67928fb32469002e018800b0046047c0688ca70cf244ec2b8806904aa0b2c06783ef0cfe19ac0a2814f02462dc45c68b8f16f22e1414f4123829e069c0b28123107e15ba0a7cbd7169205945ed414595aa05dc55040698016034465385710cf244ec08f802300d205145e94139841e34f42aa411f8016008c01881050c7e095431b821101a219e40c782cb251a04e4067867f029e06fc08f41658b5e1b84217411f8c7e1bdc38e88a11076047c968866118ba0ae463b414f825204ac0a78b3f0356283a0a7c14f1e4a229c44f812310622f045db8f7f1455033e0679144829f2ef45e58a25179205945d941399c724512095ca99035627ba094cbc70356289a068c00b0c52008e689814f025607b401183510df9033e094801c80b30e2419b403587da18ba018c00b0062)) (q (ReplayFast.packedGroup 6 0x24dc91285d681a3034400c40e791de0162068c53b03f218b2053c0a7019f10c41c940a7964e01da01acf330a861c4c2288457019a100c1c9814b006a1d0c33f80ce806b401c01a80a702a1033e0c981af17ee304460a86bd17f903366d98f33244902a66d98061a44a1922021d31f068d00d6060919680270184005871305ca00640e480cd0dca3e54067800f0026458c8f08713137e1d1401a83ab1eb61662009c00b0e2607644f4804305ca1bd42d580110c520ea406880a90025039638982d1068d004e6d980e5002610042bf40e59b66149c91240d18b861a5c2c490ba819f002c06686e50e2600640ec806100860b9437a85ab13d2033c2de8db31e660e6403b84010805033e005871306fa0b9400b8088819b01842e540a98e6617ec926875a80c3010c005871305ca4dfc1e980610031019e305927c8087002c17287130dea175418240258c9224dc91240118016004488e83a30e2600946bf8746804b002c172801107461c4c7ca82e1068e096c30587448023002c1728305038e1c4c123800b05ca004418281c703d6026c220801100160b9418287130dea08cc16b864b04d209844c58024806b1d140cb80a8804b18a434d862c8023002c38982e50022096c1d1911d1dda0d1c47e80238b7a1d4436e40119af6002c38982e500221bbc00c81c723263df406986948033002c4f4927a802f002c389854d0c51004638986f5235e16a2005c0110e22002c173801709be163c89f801906ee059c173893b06a236c47ae92a50a5e43bc1c840198016004438880170b1e44fc26f8023046a0b9c49d8351254a0dcc29790ef0561005e00582e7002e1d3c00c4017804a008c0bd800b004a008c11a801706a23d740f6811e804b002c9528011004a0d42018c5231d39008e008871100160b9c49d80230e9e0ddc1a88f5d254a076c08784d90655008e008871100160b9c01183511ee60e5c8f581372211008e173893b1eba4a9402981c7022633ac37a832b0b6e122200cc1db06c50046005806700220064173926504c204aa00cc0110016019c1cb914500ce002c008897105ce499411a8023023d005e1739265046208e41cb8f7302c21dec2c840118016019c00b801105fa45a2008c14100160b9c0339265002e0e5c8b38043019a039c06091772352415483e81c71ee6455c0ac801d002219cc1f891330b32006464c815114ea296c5298a6510662132008c1f10022164a00cc00b00ce0e5c1739265002e05048b38043019a1c8c453875f0f76228c3c1863f0dee039c060917723520a8c83e81d91ee6455c0ac801d0ce60fc48998599242e326433f80190062088439580cf006a44d4097825f1631033e0aa81c2808718dc033403594c603945034031806229640728a04806300c40978c4f0efe2dda018cb730efe313200cc6f701a2048c00c872b067500660978ac2802f002c0338017072e25c449d8019074e15c40a084c104c61c8200cc39705ce3dcc0b092b3077a1d2427b8262802f002c1738067003a25c429d83970f06499401a80170cfa44cc1ea8590802f00d4598800b12e2049c1738067003a14ec8408f73021e04847ae83970f06455c0ac92651dde088c212893b0b9218f41f885dd0e6e05048bb90c9051e46a414e829508f20b541af86fb01b635c42228575002e181c00c81bd00621e3442780cf02ae010c10b814f1c8211c471f40cf883a35ac2cf403190de041c0d58c8e802f1bdc39188a111521e6c42980cf002e094402180311ad629c41668a0a8087054c7198e3508e238c200bcd1b02b6041400b804307860fa4404877100fe0c3a00bc01725ca085c3b58ca91d823b1476481852589041608281451ad2085c761415b82b60c3c0a9820282b7005c0a7c153042e38f20a2c4710bed041676582171ae5033e0678f79035604120a0c00b00ce04ae1cb83bc820f16cc01f8641083a26f2018ca6114be298c0188a14806b002c4b8812705ce019c7b9810f072e1e0c49d81f3006a18a2082c4b513f1033e53f838502f9019e08280cf0ae2329c08381e700ce002c1a892a5023f047c31441058016033c1d38067020e04f4095810505ce00441998ceb06e20e9439f91330cfa0f2c24f4133826625c2095c1450ce2002c0678067020e191c17384d9025618a2033c067020a050424f4145a266033a0a0c107019e17642d1406783ca033a01ac28907f6075c0338034825716f43518f5f1d3904a639e8d2880cf16dc339870f0d46185c0334123950604bc53f40e58cd208f2068cac9157e44d456940cf8016039406880cf058e047e173893b001e049419640e586c6002a068c0cf00160b9c07281db01a20b0c083d24100150346005861301a24902072c0cf0e1e002c4b880e50c261f844ed869d24be041c0d68f7481cb002c0688107038e33ac08f80e50c61047e173811f10e9039638786a3088a0392068c00b0e1e0b9c2da81e90dea048c30b80d0824721d426a8f26823f13542c9411d8cee1b342ea926a820f0b9c1bb89f50b25033e0058351254a033c0bd800b05ce0d447ae92a503b6014c67586770c4214a2067c00b06a23d7406781ed0c5103ee0fa86f4819f002c1a88f5d05ce4a940ed81c700a633ac27786731d4502260e490f280b31a9c35280d880330ca453940138cc22752005c0130016006402c858f13b60c5200cc019017a) (q (ReplayFast.packedGroup 6 0x42ac3a2402380061c2433a9301013e1a8c09a92fd0e8a008c30480d109cd049630e801c81cb039425540e781ce1aaa091c53f0039048629e84c2823f15846a7411d812642ba089d0a3081e3bf42f38eb4822319a4907410f803a2fac0d48a488017000c0058049869601da005c065000600745ef8aaf021e307c30f8c23056e01245ac807903fa3aac169867b03da3a147ae8321174602c41c4800a8093019408780490005043e00181078c2a0192011c34b0b7a1c5c7ca823700460acc0298110820b316415b8aba8107038c04140eb80c602542458fe681d303a412c905681cb06ac0d48c0481c3147c0a440cf8e1209340678e0881af0e0486e40d39032000a068c0c301820eb2067c19b0c850336070856881970dac8b540c98f02202c28384911eb210d2063c0c7019227fa055c0d30155032615b82ab1415031e15782ab147102fe0988b80816345d414980ab81820b62054c26d05a5029e1178f8d03fe3e02050c0d7205102260c78332810b03048834079871639347c64077803a407a038d15323321d0a034ceb709223af2024c70d05ca3e5402481e921b5019e172870d1f2a049402790da80c312c47c04057a52249f47c6402d8cd2470c90740298e1a00b405882f0804b1c5c01240278a7a278429a802905ca032c06480c7004e1c3494a859922863e02027d295111246ac1a080d3028d0126024929103464a52024c341067e02ac02d40438a2a426a01ac2ed072a01e47bd40318df23eb2012cfb1021a4a52011c6750b9e446a00cc23b0005005e38b85f0802703ac9b9401184fe0ec415d400f8e36000a005d2ad1d21000e001800b1276447400882e50026043c1b09117223a0e8c38982e52372003c1a340138016000c49d801112e2445c1728713223a0e8c00983472372008c0e38297048207ac27080190c69004e88e800f9d2a163c77d40038062005c0bd800b0022004c0018017004a386400740198c0a36ea00bc00300160b9400880131f2a0c9438987450e8e144430540038022002c1728013001e00644ed800305fa146c7d84003801e010c0f680110026006434e861b00ca01244ed8ca70ab2002c00b858f03d6079c17284e10e2600d404b83f30be6000a00cc011001e010c0f680188087003c008800b00261c4c018860f13b61a742c780170c3605b437785b5009241ec027805300ae019418f80028063004c008800b05ca0c9c00cc5330c61005e0188972801f002c4eb801300220b944bc80850b82005c00788db065a025c1ff8070802f002c4eb801100260b944bc85c1010a010c2708019056246ec72780168087004c008800b004b0b94193401380260044005871305ca25e426b81d100ce4a443a240138022002c172801300c200944bc817b0396014c2ea81f0804b01a403080130022002c38984d7024e0284012867904e1009600880430016275c1cc801100d20c546d98013024e04941728979004a18f2034c00b0022018400982e5080e274c17289790b8a0ac2030c069002100d601980350bc9004e008800b05ca004c4c580438a6618b201ac7130a92050c0b683ab068d004e00884d7062a002c17289790e26004c307816d0a92006401a837d017e022201ac4230a62135c00582e513d214cc14580e5017a4ac4262811c80270064314801100160b942ea89788023002c38982e50022004c49d825b074644741718eed068e005610482b0802700440058013002a0bf402983a90e260b9409292950caa01dc8d581c5075619644ed82e31eb616642b986130ee50056005801305ca00543f08fc10016004c00a87e10c260b94008871300ee19646d98127024a275c01a868d0152005e1cc8f3300c10056008800b0e26004c1d48015041a13b47cc401580161c4c008801305ca01dc09280430152029c32c89d7002a005a054c127194e19e413884f1235e4a6a00bc017019d010e38980431de9005600582e50e2601dc32c8127024a275c4e184f109f61bd42e3863d07320052053c013227619dc1294077824e04944e9867103e60a82038c09b012e02f4064852c802701c40088013024e0494005871305ca13b437a8763012e02f406380c9028e0db416c826f05fa17d416d40718022004c3148127024a002c38982e50c1a1e240c5406b91de129c144401380161f8c0088127024a1c4c17284ed0dea004c03585bd10ee458419689e1014d01ae314800b0fc6004c1728713002213b437a8127024a18f44f0893700ee175a009c00b05ca0044276853b00e2458431840118016004488b8012806b1a744ed8e9d0c36078200bc3990199005649b80a88027004c377800b13d21c4c1728019002e00d42a184db09b213a427584dd0c3600544c581eb03ce1cec7ad8097013a02f40638969118a13247a7802100d648940a8890280d705443ca4015802e00d42a1861b002600d426c8011002e01ac00a800b13d2029a035c06b0aba24d200ac013006a13a426c80170032004400589e9002a0e3449b80770c9100d6005803505ca262c00984e90a760ee201ac01920fa002c1cf8035027a05a43898013002e08b417284eb0a760124100834c806b07e400c40178026002c17284e9002e262c6538628802f004c06884dd09d613a426c84db0032002c4f48105002e11b41cc8034802f002c4f480130032034426c84e9002e04161cc801512d2) (ReplayFast.packedGroup 6 0x167475e40019d7a02bc75b80011b82001c0478063006e3aec24380db018a061c02d8fe70eea00347e58d3908ea11ec07a8eb91d6a3aac025844f0085016e00380371d76016c69c80f51d5609ec75280f9006e3aec23d890507a23ad202dc187006e3aec24380c5001a211423a847b1d7203b475a400d80da015401b8ebb018202f47f1876b01ba0af40aa81271bfe043402d84ff0e32145436883c10722436a003c0371d7603e475f800d1d5603d469c806300aa00dc75d80c1000e02d445f882b10521dac42180dd08fe0af40aa84ff026d02d60068eab030e03d469c80371d76121c062868908f63ad405a884501db15f42a28dbc816b01540608fe30ed617b422a80dd09fe38ec0aa8136800f34e40c3808f006e3aec243805501b603040038fe70ece3f8c06e81551bfe13e4089400d811e018c01b8ebb00aa02d2000c0af1d6e018c75e8055006e3aec0788eab00023ae404a800d1d7e02d614086af0025003675c80371d763af42388eb51d7202540c380f11d5603bc69c8063006e3aec02a80c501860034752827b1bb6004c2ef86ad0d5642642268064801b014475c80f11d5603bc69c80371d76003401d826719ed00ee69c8d2f00763a1a006c3c9012a018c01b8ebb090e015406d80c50182030c3b3877110161eac417902308123acc25c85df09fe141c35686ab1c761cf432580208003061c0788eab00c600dc75d848700aa036c00084b901da1ab475f80f31d4a09ec2b4800d1fc602d2079c90507ba343a006c0f11d56018c06d80c5001a0f0c3ba8eb51f9601442268042816b015401b8ebb01e23aac0768ebf090e036c5dc84b90d5a061c0778d39018a0304204888b09fe141c2ef8e3b1a1e3a9422488470afa151494b84670dea00bc389814c800303bc69c8063006e3aec243805501b620ac4148fe3016a001c0008587001a0af4738840909fe3bb205ac0f11d56031413f828104f63acc75f8ea50c9a04a423440af815e03cc75c83d7016a370407880f6816b3af405780f31d720f5c05a8d3901ea03de07b8eaa816b02d407440f7850209ec75f89051d4902d60798eb9016a00dc75d848701ee1d9c42191cd1e8503de03680550182037415e851f00b503ce01b8ebb08ea11c46e08eb501e23aac14080f6815f00dc75d8ebd00aa03cc6e080ef01e23aac07e80ed015e3afc75c817f129103f669c805d006e3aec243805501b620a4000858701fa0af2000c05d105620a43b58007000201fa057cf4300aa00dc75d80ed1d7e17e45dc80af1dd103ce01b8ebb1d7a121c06d80c5011e03cc71d805f03221df4425847b08ea3ad475c8f430a8a15ec27f908e81fb373473840f782fe3afa079c0f309fe03da07cc4751d7103de01b8ebb018a11ec8478eb481e73af40c3808f006e3aec24380db01ee48ec2a2847501e503de02a805d1a72111c28f899281e73d0c75c405580aa109401b8ebb018a03cc0bf85f90256278c07786da81e7015406280f301ee3ad486985fd0e8503de01b8ebb085a34e40778ffc81e700dc75d8055084a35bc9838eb5017311c475c4055884a00dc029cebb01723adc21392c31d69010e1e8890508d20fe475286330bb64574743403781b603e407980f71d56370469c803700a63afc0218055195a01fc74384250d7e03f422e85db024218c207ec0531d7e03dc69c80f31b82010c02a803701b601fc212817f01f901560298ebf01ee03cc6e08055084a05e46ff813509f203f675a85f913c6050a02ac05502823ae202ac0f31b82014c75f80fd02f237fc9bb8054828303cc6e081791bfe03cc6e08477027713e475a40fd830e061475e80cd8e823aca02aceb70ece1e0402180531d7e03dc69c805d01e6370407c8eab0182015424580691d72033427f851b1c76062409d8e7101fa3372066c5a5016602060ba8e7080ab1d9c405876b011e1eac0668eb31d4a015427f87411d7a032402d8e3a80ab10244c383c1120a3ae2021c0531d7e03dc69c805d01e6370401b808f01f23aac06080bd057a05540938dff00b6043427f851f0a3614542908eb700d23af40c3814101021d9c3b5880b0f56033485184091d663a9475a83c10086075402a8032828303dc69c82bd018205546ff805b0a3e04d627c845c8103017407b80f901b602f40408d2f0d7e11441c8810f07820a9c3ac405381ee34e40798dc1006e036c09a80531d7a051422e814100fe052e15e81550a3615ac6ff4141828a3adc24980531d7a03e4755828101ee34e402e80f31b82023c06d8767028221540c08e70828b014c75e81351d6a03cc6e08517087e3d540a1c4771d71014e0798dc100a603a60bc8dfe80a7061c0798dc1011e03dc69c849501b603e47558281026a01746da876b08a2030433f8fe3022611740a280e9017a014c0a18e3b029613fc289851d1972072407e824b0065052e99892e907b20bec7af4143818a03040a1414581ee031406082bd0287147c84e41139a72037415e81551bfe016c27f851f02263ada0a0c767026a3ad407c8eab050203dc69c805d01e6370404780db028221540c18e3b08ee25d475c41418926123c75b8c671d7104d607981351b8104de02d8dfe826b05e4097c4f91bfd03a60478d3900ba21543e880371d5634bc74380e90e5d04ae69c8ebb017210b48698eb4824f34e415e81551f6a37fa04fc7091f02)))) (q (q (ReplayFast.packedGroup 6 0x3ae42458063012a000442a82790012036475584a91d7e04748cf8ea48087010c017404d81be038c2668dc0805f0004017849b007a0134262405980423adc00d8eb9000a01646ff403d889a00f202cc4ff0a36261c02c8e3a809b3ad400d8eb90b4a00c201ec451005f3ad400d80311d71008622280010042145c01e8517094a106c00f91550002008475d8d6f1d6a013430a802e809b145c2a1402f810e34e42168064804312942d2843f0989006e0028dff0122020c75a80051bfe0044000804d1d7600bc06a848109423af40c3859d02e641740528e711a72006c287802102d501667b2929e805f01a404e80051bfe000402e81731ce2158408f846b005e007c1ef805902e21a1c0514069809a3aec0418eb50022000475e8487030e167482e80a51a72007c287846700431d9c2a28020809b0004034843f009a422a04cd0d91d55024e21a85070f162054851409182f23702041c08301023702003c0051bfe0654003408f8f3a01fa042c0051bfe004427f851f0f6e38ea041c001224501a600980831d6e125c0028dff0022000403680850ece202c0bc8dc1014a24cc20b8d19003e158475a845d08d23af403483c30192102471d84ff032a443c8ab8645047243c2042c0e3000a37fc01c806d092e0044000807d00fe109422e84c707a238143658d2e810700140038dfe81030014074403d807a0f3c21d81bb230d01760028dff00ab0664003403d9d6a3aec2388eb9088a3d52002c13b000a370401e8142809b013435f85f9023214dc317404d8b4a40744df92e8807b013401e808100b900f601e8ebb00aa04ea01ec13b009a169475e8001203234e407180691d6e0044214803d00fe1d9c40580c9214638ec27f810d1d060e7c0a34081809a1504001405d8a623d5202dcebf05023aaa004c001001209fc75f84e51d65013627c8eb5009a3aec02ac00108f6418c6e0404d8002114426184c524fe12742118f810a85012e29f8002808700047a340118022004e69c8e231d6a004c2298ebb08f641746e040138002022a008c06d02aa0af46ff810d0022004c28f80e1028e009406a90711dd2108475a8eb9087e00c62388eba8027004403680431d7a05546ff82bd1d6e01a4009804b09f23ad422e819b1d6639c408682ff03b200c47ef81751b8100c61e1803d0122061c071805d199e3aac13f87ab1fce201c7f183e90812102c33584ff0a0214140a4803106120d6c1ed404b80da05546ff82bd021a051c01bc5350005004e036804300d2004475e818702aa37fc15e810d01c601740008099032a36c4776832309fe418c6e0808f03563a540b4919d0a8a0bd4752923b050e3afc83384a301f23aea008c2e50022370403682bd1b620202008c1551bfe00168318001818200040258dc101de016c0258dc101de34e402e80f11d56001475e8187006e3aec2ce804d090e000402a80db0182004c75280850492099c697808300221d9c3b687711d661e8c41780cb036e22fc73882a90b0d004e02e81870b3a121c049827b089215a400987a30ed606dc15b8082810b012c6e080ef1a7201740788eab000a3af40c380371d76167424380010de21bb437980db0186074c11f836f06d239c4759809107623eda02dc2e5024d013602680050bdd013604280008043210c2be4005815e370405a8e7102e637fc0268001000a3ad4059802100b600dc75d80bd08e23ae41eb8538816b001475a803700023aec08d8cdd017102ce0628005800a34e40778dc1009700040608175220e39c201dc18503063acc1988e3a801f003c4fd400782e639c2002c0b51c76060c036802100ba000401b8ebb01b635bc75b8485016603c4755803b0ed615a475281d3000e02540488eb91ce2046c002400780da35bc75b80b301e23aac02e80b51c76060c01b8ebb090a008401d876b000e012a01dc06d0002015401b8ebb01b601fc01d80390199001e0368d6f1d6e02cc0788eab006e3aec242805d00aa1eac3b38007007502d600080b50182045c172814c804302d400086f10dda030401082bc816b00dc75d84ff016a3ad406e80ed1a72143c3b3880b087a03ca06ec0ed01b903ce28b8eb681db02d4062ceb501de03146e040dd8a360af2066c2fb1bfd02d605a8e231a7102d601b8ebb0a2e02d475b40c5806e11ec75d4007889a176c03240018002001c059cdc1015f00dc75d847b1d6a05d423a8e71200a3ae2003c0070002015406d80ef1a72010c02d8eb5015e01fc01c812e815f00dc75d8001000e3adc077804300b63ad4242805501b61d9c3b787710fb220bc05980af097102d627f851b04ca38ea057c0f11d5603bc01b8ebb090a018c02a80db089a043c0578eb30e823afc05a8eb9071e176c007861f252502d61408063224a06946fe80650bb634ba059c001000e03bc021805b1d6a03c475580371d763adc242806300aa1abc75f844d019a02be1c383b10f560edc4c1405b81e23aac0778d39006e3aec75b848500c6015406d80c5018600f4782807f0bbe1d9c3b8876b105e016c35686af1d7e1d043558eb3030a4cd42388ea50c9a3ae202dc0371d76202c21e84ff01e23aac242806300aa036c23884b91d72166c0598e71012206043d5804b80123acc3a08ebe8087052c69c40078002031428b8445055a454a000c00700010036222851d0a260892003c0371d76) (ReplayFast.packedGroup 6 0x2c418840218012000c0928aa900e6001430e806500f62d4400f8ff11a2e04c429a8bee803b000c0928033014e191c7ae40198046000a005caa916a230040fe87270001001600186150042000c39380090006188c00e8aa916a200146004009801a000c1d780190012002c16980a1007607b47c480b10c2a3e3414a84f50511002e0048003001600861a58013a1b6000c1a5861505ca1c240f485d500ae042a005c003004201e41d78019019e0024014800d0e12002c71190d71fe2030c06082890bd5002e3938d2f03b207b4009802f0016054c725402180061854004c0030062002200ac93905c600540124009801200a401a807300061874032807b075e034c02384f91aae0f9c2bf4009805200d403980030c3a019403d801900120dec1d7800d03b23fc429a8039019e345c0108d4b056e02fc0824021801a000c05080ab015244cc010403980060ebc00682e5002e3e341c380e5056e3da43dc8220806b000c006845a80330034001801900664a947ae845b0bb23a8a019c031000500be15b82ab164500660018709003200b649d82e70a7e01dc0374029875e27c2010c70902110036001853f001a0124001400d8006189434c800c803f000c06782c12549003e016813e801b000c30c8037005e01e400187090c4a187c00680290066008427a84eb09f2033c6538d03001e491c697400d801a12b4001801f025a000c30c86250e1214d403840218d823e34149809e801b003400186bf1f021864384802105ca00ac288851b057d00b600082191aad008600680030d7e3e0430c80791de21c240198f8d033e1694365861f0a6a0f140448d2f13e1003600186190c4a007c010800d22aa00d42bc400d8042000c30c8625003e399401682e50af2003401ac047025900b60018e6500421864312801f005a0b9c0068699025900360018709001a01c2016c0030e1200cc31286191f021b0403c8e0901a2073c0cd808b1dca395c0008d5d0432054c007402985ce086c915402189f215e2003c021000e0022010c0030a7e00740d78a1c8027285430f86230c2a298c52f800f0e0a07f400e8a33056e08743da87db10c623b491a800914c21c2417385b701f5004600180130022043a009c003003a00a45008013142200ec03240138026291c0108a1f00ca07b409940219462003c15b8013148e0dec2ab8021148900a6518800f056e0e040168a1f005228442ab803880531ab40098a4711c21c341a582e5020e18ac2db86730dea00a4172834b0e1a0acc239804e805b00b400c8a10805b1ab412482d3146200b433f8107061219a400782b7016e29140fe8f8d00f20e1c66480d6805b0c241c0800f056e004c52380b700ca185452283fb03fa33240164013806a284401f800f0026043c01e8a01000604444438867246a00e601c8064806b00d401fc04100c900d60018065007200f4500800f0026043c088888f100622144378003038200fc50f8223006a0cd4518403d803a00f2020c013021e000c3408038807b0194009810f001e28c415b865d0006185452286810d66221c4339235142200ee0f682b28073185452240338c4a0072018c04b0091003e007853d001e14fc00e89f0805f1864015c34b00cd008e311801c80433674011401f8c4a004200dc01d000e2a8c0d78ab28027019430f80028023187c032400582720012004c0030a7e0022005c7271a95002600e8b9903522892003c53d000500160fe8001800202046e0800522463ad2002c01b1d7200c4004818700363ae40028dff0022008475a8041000e002c2128453087e34e475b80e300fe1dac075400b80423ad400d8eb90016008400f8eb7002633f422e401f800e006c75c8009091a061c04a8001003e147c0428e3b1ec6017c01580ba8027001c0028dff00423ad40208009030e006c75c8011009a03ac3b5807f0025007e848801f014900ae07184cc800f004c228806d00420004003845d093200bc7fc4007804200ac27f80051d6a002400080071d6e126484883d926fe1312003c011000a37fc02080ad00fe1d9c13c801b1d7212340008f050192177c71d80391d56001c019849d0d86039c03240339d7e1a24017810e805702b40028dff00423ad4020801b1d7200440198e3b007634e401e802b1d6e1174047402b84f2000424c851f2122108401590cf1d6617e41468ebe807b00146ff80211d6a010400d8eb900121234008842500fe1d9c40590a3087e3ada01dc0331c76026401cc00104fe09ec1408eb31d4a3afc04d90668067008475a80051bfe002494f80331a7202046e08045000a37fc07f801b1d72123400884250886024c75b40339ec61db47e987a1015a09e40028dff00423ad40208009030e0044000806d00fe01f422e8425093200bc265859b036e0ebc15290151d5500be36586bf00b500860028dff02f2105c6e0400b88ee3702004cebd004200f400480531d7a00f4000894a801300440028dff1d7a010c69c803901c601fc3b3876b005e008475b80811b8201440058e3b03060154004400b9d7a00bc0408dc100a2025c01e80590016008475b801b1d72122c1e48011000a37fc0218d390072038c03f87671016102c381876b00c602540008ccd199e06740048181007606147388eb3022a455c27283391d7e0f4c2f0803303721d340808103106e0d52004c0970036)) (q (ReplayFast.packedGroup 3 0x11c27c82751a5e04b400d400b801a000c38485db03d207bc2ea86f509b613742208f5b00d62744030400983da0bfa002c0030696004c001800d00160b941a58535004e005400182e506961c24006800b002e3e341d58027003a3e0429a861d000a01941be813d0666425c16d8075078a04b2002cff1008e24e2000c00d00060024002800102460d2c602898917fe28cc554800b0c3a019403d801d05a62c048fc81dd1a963fc4746401d85ca0b8c15a400b8ef200aa000c0030246000c00080790012002a000c003006200240028073003a000c0928aa916a2003400f80010c3a019403d802101a63d740238d2f1a2e) (q (ReplayFast.packedGroup 2 0x494000800d0e1200b4003872d0f2a03942bf86650df20d9a005c1ab0001002601a8019001a000c00280790c46002434c801f13e2002c0f682fb1a06031c00882d30bb609d483e808d025a003c6e889e303ed002e69782d31d0a13e418340098006188c00c800500f20034384800905a600dc038800b0606) (ReplayFast.packedGroup 0 0x1853d000600c400580050006002430a861d00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36069 : (runProg 6 (evenMask 217) (s36069,get4 s36069 0) p36069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h28 h38 h52 h64 h76 h84 h90 h94 h106 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z4772 u76 76),Z940,Z940⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨(R u116 Z2649 116),Z7099,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z164,Z3824,Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5069 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨Z2826,Z7378,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z395 1),(R Z4042 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5240,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2200,Z6737,Z2200,Z2200⟩,⟨(R u57 Z3022 57),(R Z7753 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4422,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u62 Z1515 62),Z5491,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2427 u63 63),Z6884,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4817 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1816,Z5676,Z1816,Z1816⟩,⟨(R u116 Z2704 116),Z7166,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3859,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u71 Z1175 71),(R Z5113 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2860 127),Z7547,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z440,(R Z4176 u84 84),Z440,Z440⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨(R u108 Z2225 108),Z6765,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4495,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1591,Z5519,Z1591,Z1591⟩,⟨(R u108 Z2481 108),(R Z6907 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z4842 u76 76),Z1072,Z1072⟩,⟨(R u116 Z1850 116),Z5698,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2744,Z7222,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z320 71),(R Z3895 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,(R Z5163 u84 84),Z1207,Z1207⟩,⟨Z2076,Z6215,Z2076,Z2076⟩,⟨(R u116 Z2911 116),Z7597,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨Z1390,Z5425,Z1390,Z1390⟩,⟨(R u108 Z2285 108),Z6815,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z825 1),Z4631,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5562,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z4885 u76 76),Z1103,Z1103⟩,⟨Z1897,Z5805,Z1897,Z1897⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7267,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4004 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),Z5209,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z6619,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),(R Z7688 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,Z4373,Z615,Z615⟩,⟨Z1469,Z5449,Z1469,Z1469⟩,⟨Z2336,(R Z6847 u28 28),Z2336,Z2336⟩,Z3337⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨Z1706,Z5590,Z1706,Z1706⟩,⟨Z2625,Z7037,Z2625,Z2625⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z4780 u76 76),Z958,Z958⟩,⟨Z1787,Z5638,Z1787,Z1787⟩,⟨Z2656,Z7121,Z2656,Z2656⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3829,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5089 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,Z7494,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z402 1),(R Z4132 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2209,Z6741,Z2209,Z2209⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7773,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4444,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5497,Z1554,Z1554⟩,⟨(R u127 Z2435 127),Z6889,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z4821 u76 76),Z1032,Z1032⟩,⟨Z1822,Z5681,Z1822,Z1822⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7179,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3863,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1191,(R Z5120 u84 84),Z1191,Z1191⟩,⟨(R u71 Z2023 71),Z6001,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2868 127),Z7573,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z493,Z4196,Z493,Z493⟩,⟨Z1375,Z5300,Z1375,Z1375⟩,⟨Z2233,Z6770,Z2233,Z2233⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4506,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u127 Z1597 127),Z5526,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6912,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z4846 u76 76),Z1076,Z1076⟩,⟨(R u116 Z1854 116),Z5703,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2757,Z7233,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z325 71),Z3939,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z5169 u84 84),Z1222,Z1222⟩,⟨(R Z2080 u102 102),Z6405,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2920,Z7611,Z2920,Z2920⟩⟩,⟨⟨(R Z543 u76 76),Z4340,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u90 Z1421 90),Z5429,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2313,Z6824,Z2313,Z2313⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5567,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z4891 u76 76),Z1109,Z1109⟩,⟨(R Z1920 u102 102),Z5812,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2787 62),Z7308,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4020 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5220,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6714,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u121 Z2955 121),Z7705,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4392,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1484,Z5474,Z1484,Z1484⟩,⟨(R Z2345 u125 125),Z6856,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3352⟩,⟨⟨(R u90 Z899 90),Z4712,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1736 u42 42),Z5594,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2633,Z7046,Z2633,Z2633⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z4801 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨Z2665,Z7145,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5100 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5847,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u63 63),(R Z7522 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5254,Z1358,Z1358⟩,⟨(R u108 Z2216 108),Z6747,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7809,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u63 63),Z5506,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2441 127),Z6893,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R Z4826 u76 76),Z1051,Z1051⟩,⟨(R (R Z1842 u44 44) u52 52),Z5685,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7207,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3873,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R Z5130 u84 84),Z1197,Z1197⟩,⟨(R u38 Z2041 38),Z6027,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7587,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z503,Z4224,Z503,Z503⟩,⟨Z1379,Z5307,Z1379,Z1379⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6798,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u16 Z776 16),Z4598,(R u16 Z776 16),(R u16 Z776 16)⟩,⟨(R u16 Z1614 16),Z5530,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2515 57),Z6921,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R Z4873 u76 76),Z1081,Z1081⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5794,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2766 u125 125),(R Z7249 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3980 u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5174 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),(R Z6455 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2936 57),Z7636,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨(R (R Z1445 u76 76) u84 84),Z5436,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2320 u46 46),Z6834,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3319⟩,⟨⟨(R u65 Z853 65),Z4658,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5573,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),Z6987,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3545⟩⟩,⟨⟨⟨Z156,Z3805,Z156,Z156⟩,⟨(R Z1124 u94 94),(R Z4898 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u38 Z1925 38),Z5820,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z2800 126),(R Z7322 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4024 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5228,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2169 106),Z6723,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2962 121),Z7717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,Z4403,Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z5479,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6862,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3359⟩,⟨⟨(R Z913 u84 84),(R (R Z4755 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1752 106),Z5619,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2640 116),Z7056,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z4810 u76 76),Z976,Z976⟩,⟨Z1805,Z5672,Z1805,Z1805⟩,⟨(R u116 Z2697 116),Z7153,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5108 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5857,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,(R Z7526 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),(R Z4164 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5282,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2221 108),Z6756,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z746 71),Z4484,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1586 127),Z5514,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2449,Z6898,Z2449,Z2449⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,(R Z4835 u76 76),Z1058,Z1058⟩,⟨(R u108 Z1846 108),Z5690,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2738,Z7216,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1201,(R Z5136 u84 84),Z1201,Z1201⟩,⟨Z2055,Z6149,Z2055,Z2055⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7591 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z514,Z4235,Z514,Z514⟩,⟨Z1386,Z5419,Z1386,Z1386⟩,⟨(R u108 Z2276 108),(R Z6808 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z811,Z4614,Z811,Z811⟩,⟨(R (R Z1654 u94 94) u128 128),Z5556,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3510⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,⟨Z1088,(R Z4880 u76 76),Z1088,Z1088⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R Z7254 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3994 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R Z5185 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6551 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2941 57),(R Z7651 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,Z4358,Z599,Z599⟩,⟨Z1458,Z5445,Z1458,Z1458⟩,⟨Z2325,(R Z6841 u28 28),Z2325,Z2325⟩,Z3326⟩,⟨⟨Z864,Z4675,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5581,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2599 116),(R Z6996 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3550⟩⟩,⟨⟨⟨Z160,Z3818,Z160,Z160⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨(R u38 Z1936 38),Z5825,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 Z2813 126),Z7337,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4034 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1317 90),Z5232,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6731,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4412,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1499 u125 125),Z5486,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2408,Z6868,Z2408,Z2408⟩,Z3386⟩,⟨⟨Z922,(R (R Z4765 u76 76) u84 84),Z922,Z922⟩,⟨(R Z1761 u102 102),Z5625,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2645 116),Z7061,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z4775 u76 76),Z942,Z942⟩,⟨Z1771,Z5634,Z1771,Z1771⟩,⟨Z2651,Z7100,Z2651,Z2651⟩⟩,⟨⟨Z166,Z3825,Z166,Z166⟩,⟨(R u7 Z1141 7),(R Z5070 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,Z7489,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z396 1),(R Z4044 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5241,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2204,(R Z6738 u28 28),Z2204,Z2204⟩,⟨(R u57 Z3032 57),(R Z7754 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4423,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5492,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2428,Z6885,Z2428,Z2428⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z4818 u76 76),Z1023,Z1023⟩,⟨Z1817,Z5677,Z1817,Z1817⟩,⟨(R u116 Z2706 116),Z7174,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3860,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1182,(R Z5115 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z7567,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4180 u84 84),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1370,Z5295,Z1370,Z1370⟩,⟨Z2226,Z6766,Z2226,Z2226⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u16 Z765 16),Z4498,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u127 Z1592 127),Z5523,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2482,Z6909,Z2482,Z2482⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1073,(R Z4843 u76 76),Z1073,Z1073⟩,⟨Z1851,Z5699,Z1851,Z1851⟩,⟨Z2748,Z7224,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z321 71),(R Z3903 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R Z5165 u84 84),Z1210,Z1210⟩,⟨(R Z2077 u102 102),(R Z6255 u28 28),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2914,Z7605,Z2914,Z2914⟩⟩,⟨⟨Z535,Z4322,Z535,Z535⟩,⟨Z1391,Z5426,Z1391,Z1391⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6818,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z827 1),Z4636,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),Z5563,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6964,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z4886 u76 76),Z1105,Z1105⟩,⟨Z1908,Z5808,Z1908,Z1908⟩,⟨(R u62 Z2781 62),Z7269,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4014 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1251 57),Z5210,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),Z6635,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),(R Z7689 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,Z4375,Z625,Z625⟩,⟨Z1470,Z5450,Z1470,Z1470⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,Z3339⟩,⟨⟨(R Z885 u26 26),Z4695,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨Z2626,Z7042,Z2626,Z2626⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z4781 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5639,Z1788,Z1788⟩,⟨Z2657,(R Z7130 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3830,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5090 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5843,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2847 u63 63),Z7503,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4136 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1352,Z5249,Z1352,Z1352⟩,⟨(R Z2210 u44 44),Z6742,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3046 121),Z7777,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4451,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,Z5500,Z1556,Z1556⟩,⟨(R u127 Z2437 127),Z6890,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z4822 u76 76),Z1044,Z1044⟩,⟨Z1825,Z5682,Z1825,Z1825⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7202,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R Z5123 u84 84),Z1193,Z1193⟩,⟨Z2024,Z6003,Z2024,Z2024⟩,⟨Z2874,(R Z7578 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z496,Z4200,Z496,Z496⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨Z2234,Z6772,Z2234,Z2234⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4508,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u127 Z1598 127),Z5527,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2507,Z6918,Z2507,Z2507⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z4847 u76 76),Z1077,Z1077⟩,⟨(R u116 Z1856 116),Z5705,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2758,(R Z7238 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),Z3947,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R Z5170 u84 84),Z1223,Z1223⟩,⟨Z2081,Z6407,Z2081,Z2081⟩,⟨(R u116 Z2923 116),Z7612,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z544 u76 76),Z4342,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u90 Z1424 90),Z5431,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2316 u46 46),(R Z6829 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z847 65),Z4650,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1674 1),Z5568,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2581 u52 52),(R Z6982 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z4892 u76 76),Z1114,Z1114⟩,⟨(R Z1921 u102 102),Z5814,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7309,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4021 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5222,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6715,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u121 Z2956 121),Z7707,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4394,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1485,Z5475,Z1485,Z1485⟩,⟨(R Z2346 u125 125),Z6857,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3353⟩,⟨⟨(R u90 Z907 90),Z4716,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u106 Z1740 106),Z5595,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2634 u52 52),Z7048,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z4804 u76 76),Z969,Z969⟩,⟨Z1794,Z5647,Z1794,Z1794⟩,⟨(R u116 Z2693 116),Z7146,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5102 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u63 63),(R Z7523 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4154 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z5255,Z1359,Z1359⟩,⟨(R u108 Z2217 108),Z6748,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7811,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4477,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z5509,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2443 127),Z6894,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z4831 u76 76),Z1053,Z1053⟩,⟨(R (R Z1843 u44 44) u52 52),Z5687,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2719,Z7209,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z310 7),Z3874,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1198,(R Z5131 u84 84),Z1198,Z1198⟩,⟨(R u38 Z2042 38),Z6029,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7588 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z506,Z4226,Z506,Z506⟩,⟨Z1381,Z5308,Z1381,Z1381⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6799,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u16 Z777 16),Z4602,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5552,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6922 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z4874 u76 76),Z1082,Z1082⟩,⟨(R u108 Z1862 108),Z5796,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2767 u125 125),(R Z7250 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3982 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R Z5175 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2097 57),(R Z6493 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2938 57),(R Z7644 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u16 Z551 16),Z4351,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1447,Z5437,Z1447,Z1447⟩,⟨Z2321,Z6838,Z2321,Z2321⟩,Z3321⟩,⟨⟨(R u65 Z854 65),Z4660,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5575,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2587 116),(R Z6993 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3546⟩⟩,⟨⟨⟨Z157,Z3806,Z157,Z157⟩,⟨(R Z1126 u94 94),(R Z4899 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z1927 38),Z5821,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 Z2803 126),Z7324,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4026 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2171 106),Z6724,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2963 121),Z7718,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4404,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5481,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6863,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3382⟩,⟨⟨Z917,(R (R Z4756 u76 76) u84 84),Z917,Z917⟩,⟨(R u106 Z1753 106),Z5621,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2642 116),(R Z7058 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z4811 u76 76),Z982,Z982⟩,⟨Z1813,Z5673,Z1813,Z1813⟩,⟨(R u116 Z2698 116),Z7155,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5109 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5858,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,(R Z7528 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4168 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5283,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2222 108),Z6757,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3071⟩,⟨⟨(R u71 Z748 71),Z4486,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),Z5515,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,(R Z4836 u76 76),Z1064,Z1064⟩,⟨(R u116 Z1847 116),Z5691,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2740,(R Z7217 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5158 u84 84),Z1203,Z1203⟩,⟨Z2062,Z6151,Z2062,Z2062⟩,⟨(R u116 Z2905 116),(R Z7592 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z515,Z4240,Z515,Z515⟩,⟨Z1387,Z5422,Z1387,Z1387⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6810,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z814 1),Z4622,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5557,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6947,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨Z1098,(R Z4881 u76 76),Z1098,Z1098⟩,⟨(R u38 Z1874 38),Z5800,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2772,(R Z7256 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z334,(R Z3996 u76 76),Z334,Z334⟩,⟨(R Z1234 u84 84),(R Z5188 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6565 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2942 57),Z7654,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4360,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1459,Z5446,Z1459,Z1459⟩,⟨Z2330,(R Z6842 u28 28),Z2330,Z2330⟩,Z3328⟩,⟨⟨Z868,Z4680,Z868,Z868⟩,⟨(R u65 Z1701 65),Z5582,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z7009,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3572⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z1937 38),Z5826,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z2816 126),Z7338,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4036 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u90 Z1322 90),Z5233,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u106 Z2180 106),Z6732,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,(R Z7745 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z4413,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u62 Z1504 62),Z5488,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,Z6869,Z2423,Z2423⟩,Z3388⟩,⟨⟨Z924,(R (R Z4766 u76 76) u84 84),Z924,Z924⟩,⟨Z1765,Z5626,Z1765,Z1765⟩,⟨(R u116 Z2646 116),Z7088,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z4776 u76 76),Z943,Z943⟩,⟨Z1773,Z5635,Z1773,Z1773⟩,⟨Z2652,Z7102,Z2652,Z2652⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3827,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5071 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5839,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2829,Z7490,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),(R Z4130 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5243,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2206,Z6739,Z2206,Z2206⟩,⟨(R u57 Z3033 57),(R Z7760 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4424,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5495,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u127 Z2430 127),Z6887,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,(R Z4819 u76 76),Z1027,Z1027⟩,⟨Z1818,Z5678,Z1818,Z1818⟩,⟨(R u116 Z2709 116),Z7175,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3861,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1187,(R Z5118 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2021 71),Z5957,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2865 127),(R Z7568 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4182 u84 84),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨Z2230,Z6767,Z2230,Z2230⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u16 Z768 16),Z4500,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u127 Z1594 127),Z5524,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2485 108),Z6910,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,(R Z4844 u76 76),Z1074,Z1074⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5700,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2749,(R Z7228 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z322 71),Z3918,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R Z5166 u84 84),Z1212,Z1212⟩,⟨(R Z2078 u102 102),Z6281,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u116 Z2916 116),Z7607,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z540 u76 76),Z4334,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z5427,Z1392,Z1392⟩,⟨Z2295,Z6821,Z2295,Z2295⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z840 65),Z4640,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5564,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6965,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z4887 u76 76),Z1106,Z1106⟩,⟨Z1914,Z5809,Z1914,Z1914⟩,⟨(R u62 Z2783 62),Z7273,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4016 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5215,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2126 121),Z6679,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7692 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,Z4376,Z641,Z641⟩,⟨Z1472,Z5451,Z1472,Z1472⟩,⟨(R Z2342 u125 125),Z6849,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3341⟩,⟨⟨Z887,Z4699,Z887,Z887⟩,⟨(R u38 Z1718 38),Z5592,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2629,(R Z7043 u28 28),Z2629,Z2629⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R Z4782 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z5095 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,(R Z7512 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,Z5250,Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z6743,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3048 121),Z7798,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4456,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5501,Z1574,Z1574⟩,⟨Z2438,(R Z6891 u28 28),Z2438,Z2438⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z4823 u76 76),Z1046,Z1046⟩,⟨Z1831,Z5683,Z1831,Z1831⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7203,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1194,(R Z5125 u84 84),Z1194,Z1194⟩,⟨Z2030,Z6009,Z2030,Z2030⟩,⟨Z2878,Z7581,Z2878,Z2878⟩⟩,⟨⟨Z499,Z4206,Z499,Z499⟩,⟨Z1377,Z5304,Z1377,Z1377⟩,⟨Z2235,Z6774,Z2235,Z2235⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4594,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1600,Z5528,Z1600,Z1600⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,(R Z4869 u76 76),Z1078,Z1078⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5789,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2761,Z7241,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),Z3955,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R Z5172 u84 84),Z1224,Z1224⟩,⟨(R Z2082 u102 102),(R Z6409 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2928 u128 128),Z7613,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z545,Z4344,Z545,Z545⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨(R Z2318 u46 46),Z6831,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3317⟩,⟨⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),Z5569,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2582 u52 52),Z6984,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨Z1115,(R Z4895 u76 76),Z1115,Z1115⟩,⟨(R Z1922 u102 102),Z5817,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2790 62),(R Z7310 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4022 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5223,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6717,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u121 Z2957 121),Z7709,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4396,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1487,Z5476,Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z6858,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3355⟩,⟨⟨(R u90 Z908 90),(R (R Z4753 u76 76) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1741,Z5596,Z1741,Z1741⟩,⟨(R Z2635 u52 52),Z7050,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z4806 u76 76),Z971,Z971⟩,⟨Z1797,Z5648,Z1797,Z1797⟩,⟨(R u116 Z2694 116),Z7147,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5103 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,(R Z7524 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),(R Z4160 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5256,Z1361,Z1361⟩,⟨(R u108 Z2219 108),Z6753,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3058 121),Z7818,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4478,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z5512,Z1580,Z1580⟩,⟨(R u127 Z2444 127),Z6895,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨Z1054,(R Z4832 u76 76),Z1054,Z1054⟩,⟨(R (R Z1844 u44 44) u52 52),Z5688,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2729,Z7210,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1199,(R Z5134 u84 84),Z1199,Z1199⟩,⟨(R u38 Z2044 38),Z6031,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2901 u52 52),(R Z7589 u28 28),(R Z2901 u52 52),(R Z2901 u52 52)⟩⟩,⟨⟨Z509,Z4228,Z509,Z509⟩,⟨Z1384,Z5310,Z1384,Z1384⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6801,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u16 Z778 16),Z4603,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1637,Z5553,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6923,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1084,(R Z4876 u76 76),Z1084,Z1084⟩,⟨(R u116 Z1863 116),Z5797,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2769 u125 125),(R Z7251 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3984 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R Z5176 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2099 57),Z6513,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),(R Z7645 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u16 Z557 16),Z4352,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1450,Z5439,Z1450,Z1450⟩,⟨Z2322,(R Z6839 u28 28),Z2322,Z2322⟩,Z3322⟩,⟨⟨(R u65 Z856 65),Z4662,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5578,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z6994 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3547⟩⟩,⟨⟨⟨Z158,Z3808,Z158,Z158⟩,⟨(R Z1127 u94 94),(R Z4901 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z1928 38),Z5823,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z2807 126),Z7326,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4030 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6725,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7741 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4406,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5482,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,Z3384⟩,⟨⟨Z919,(R (R Z4761 u76 76) u84 84),Z919,Z919⟩,⟨Z1754,Z5622,Z1754,Z1754⟩,⟨(R u116 Z2643 116),Z7059,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4813 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1814,Z5674,Z1814,Z1814⟩,⟨(R u116 Z2700 116),Z7158,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5110 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z5860,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2856 127),(R Z7530 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4171 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5289,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2223 108),Z6759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4490,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),Z5517,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u16 Z2463 16),Z6901,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1067,(R Z4840 u76 76),Z1067,Z1067⟩,⟨Z1848,Z5695,Z1848,Z1848⟩,⟨Z2741,Z7219,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z318 71),Z3879,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R Z5159 u84 84),Z1205,Z1205⟩,⟨Z2064,(R Z6193 u28 28),Z2064,Z2064⟩,⟨Z2908,(R Z7594 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z518,Z4244,Z518,Z518⟩,⟨Z1388,Z5423,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6811,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z817 1),Z4624,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5559,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z6949 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,(R Z4883 u76 76),Z1100,Z1100⟩,⟨(R u38 Z1877 38),Z5803,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u62 Z2774 62),Z7265,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3998 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5190 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6611,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2943 57),Z7662,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u14 Z606 14),Z4362,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1461,Z5447,Z1461,Z1461⟩,⟨Z2332,(R Z6843 u28 28),Z2332,Z2332⟩,Z3333⟩,⟨⟨Z877,Z4684,Z877,Z877⟩,⟨(R u65 Z1703 65),Z5584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u122 122),Z7011,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3574⟩⟩,⟨⟨⟨Z162,Z3822,Z162,Z162⟩,⟨(R u7 Z1135 7),(R Z5061 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5830,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2821 u102 102),(R Z7357 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z387,(R Z4038 u76 76),Z387,Z387⟩,⟨(R u90 Z1328 90),Z5235,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6734,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7747 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4416,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u62 Z1509 62),Z5489,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2425 u63 63),Z6875,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3390⟩,⟨⟨Z926,(R Z4770 u76 76),Z926,Z926⟩,⟨Z1767,Z5630,Z1767,Z1767⟩,⟨(R u116 Z2647 116),Z7090,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,(R Z4777 u76 76),Z956,Z956⟩,⟨Z1779,Z5636,Z1779,Z1779⟩,⟨Z2655,Z7120,Z2655,Z2655⟩⟩,⟨⟨(R Z190 u84 84),Z3828,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5088 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5840,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,(R Z7491 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z401 1),(R Z4131 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5244,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2207,Z6740,Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R Z7762 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4442,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R u127 Z2433 127),Z6888,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R Z4820 u76 76),Z1030,Z1030⟩,⟨Z1819,Z5680,Z1819,Z1819⟩,⟨(R u116 Z2713 116),(R Z7178 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3862,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1189,(R Z5119 u84 84),Z1189,Z1189⟩,⟨(R u71 Z2022 71),Z5959,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2866 127),Z7572,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4184 u84 84),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1373,Z5299,Z1373,Z1373⟩,⟨Z2232,(R Z6769 u28 28),Z2232,Z2232⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4502,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R u127 Z1595 127),Z5525,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 Z2491 108),Z6911,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z4845 u76 76),Z1075,Z1075⟩,⟨(R u108 Z1853 108),Z5702,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2755,Z7232,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z324 71),Z3927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R Z5168 u84 84),Z1217,Z1217⟩,⟨(R Z2079 u102 102),(R Z6363 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u116 Z2917 116),Z7609,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z541 u76 76),Z4336,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1393,Z5428,Z1393,Z1393⟩,⟨Z2310,Z6822,Z2310,Z2310⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z843 65),Z4642,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1668 1),Z5566,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2556,(R Z6972 u28 28),Z2556,Z2556⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z4890 u76 76),Z1108,Z1108⟩,⟨(R Z1919 u102 102),Z5811,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7278,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4018 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5219,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2128 121),Z6713,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z7698,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4386,Z644,Z644⟩,⟨Z1473,Z5452,Z1473,Z1473⟩,⟨(R Z2344 u125 125),Z6851,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3351⟩,⟨⟨(R u90 Z895 90),Z4703,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1724 38),Z5593,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2632,Z7045,Z2632,Z2632⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z4799 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,Z5643,Z1790,Z1790⟩,⟨Z2659,Z7140,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3832,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5099 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u63 63),Z7517,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4143 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5253,Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z6745,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7800,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4462,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u63 63),Z5504,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2439 127),Z6892,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R Z4824 u76 76),Z1049,Z1049⟩,⟨(R (R Z1839 u44 44) u52 52),Z5684,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7205 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,(R Z5129 u84 84),Z1195,Z1195⟩,⟨Z2036,Z6011,Z2036,Z2036⟩,⟨Z2888,Z7582,Z2888,Z2888⟩⟩,⟨⟨Z500,Z4220,Z500,Z500⟩,⟨Z1378,Z5305,Z1378,Z1378⟩,⟨Z2241,(R Z6796 u28 28),Z2241,Z2241⟩,(R u62 Z3181 62)⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4596,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1606,Z5529,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z4871 u76 76),Z1079,Z1079⟩,⟨(R u116 Z1860 116),Z5793,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2764,(R Z7248 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3978 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R Z5173 u84 84),Z1228,Z1228⟩,⟨Z2083,(R Z6411 u28 28),Z2083,Z2083⟩,⟨(R u57 Z2935 57),(R Z7633 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u16 Z547 16),Z4348,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u90 Z1433 90),Z5435,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2319 u46 46),Z6832,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3318⟩,⟨⟨(R u65 Z851 65),Z4655,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u52 52),Z6985,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3534⟩⟩,⟨⟨⟨Z155,Z3803,Z155,Z155⟩,⟨(R Z1123 u94 94),(R Z4896 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7320,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4023 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5226,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2167 106),Z6719,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2961 121),Z7713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4400,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1490,Z5478,Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z6860,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3357⟩,⟨⟨(R u90 Z910 90),(R (R Z4754 u76 76) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u106 Z1746 106),Z5618,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2637 u52 52),Z7055,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z4809 u76 76),Z973,Z973⟩,⟨Z1799,Z5650,Z1799,Z1799⟩,⟨(R u116 Z2695 116),Z7149,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5107 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2853 127),(R Z7525 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4162 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),Z5278,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2220 108),(R Z6754 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3059 121),Z7824,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4482,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1583 127),Z5513,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2446 127),Z6896,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,(R Z4834 u76 76),Z1056,Z1056⟩,⟨Z1845,Z5689,Z1845,Z1845⟩,⟨Z2735,Z7215,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1200,(R Z5135 u84 84),Z1200,Z1200⟩,⟨Z2047,Z6051,Z2047,Z2047⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7590 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨Z1385,Z5418,Z1385,Z1385⟩,⟨(R u108 Z2274 108),Z6806,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u16 Z783 16),Z4610,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5555,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2538 121),Z6924,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1087,(R Z4879 u76 76),Z1087,Z1087⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5798,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2770 u125 125),(R Z7252 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3990 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R Z5181 u84 84),Z1232,Z1232⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6549 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2940 57),(R Z7647 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4356,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1455,Z5441,Z1455,Z1455⟩,⟨Z2323,(R Z6840 u28 28),Z2323,Z2323⟩,Z3325⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5579,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),(R Z6995 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3548⟩⟩,⟨⟨⟨Z159,Z3809,Z159,Z159⟩,⟨(R Z1128 u94 94),(R Z5058 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z1931 38),Z5824,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z2809 126),Z7332,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4031 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1316 90),Z5231,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6726,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),Z4408,(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5485,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,Z3385⟩,⟨⟨Z921,(R (R Z4764 u76 76) u84 84),Z921,Z921⟩,⟨(R u106 Z1758 106),Z5623,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 Z2644 116),Z7060,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4814 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u116 Z2703 116),Z7164,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5111 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z5864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2859 127),Z7541,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z436,(R Z4172 u84 84),Z436,Z436⟩,⟨(R Z1366 u28 28),Z5290,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2224 108),Z6761,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4494,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5518,Z1590,Z1590⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6904,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z4841 u76 76),Z1070,Z1070⟩,⟨(R u108 Z1849 108),Z5696,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2743,Z7221,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R Z5162 u84 84),Z1206,Z1206⟩,⟨Z2075,(R Z6195 u28 28),Z2075,Z2075⟩,⟨(R u116 Z2910 116),(R Z7596 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z519,Z4248,Z519,Z519⟩,⟨Z1389,Z5424,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6813,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z823 1),Z4628,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5560,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6959,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,(R Z4884 u76 76),Z1102,Z1102⟩,⟨(R u38 Z1879 38),Z5804,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 Z2777 62),Z7266,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4002 u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1248 57),Z5208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6617,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2944 57),Z7668,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4364,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1464,Z5448,Z1464,Z1464⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,Z3335⟩,⟨⟨Z880,Z4686,Z880,Z880⟩,⟨(R u65 Z1704 65),Z5589,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7017,Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5066 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5833,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2825,(R Z7359 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4040 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5238,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2189,Z6735,Z2189,Z2189⟩,⟨(R u57 Z3021 57),(R Z7749 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,Z4421,Z705,Z705⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5490,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R Z2426 u63 63),Z6877,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3413⟩,⟨⟨Z938,(R Z4771 u76 76),Z938,Z938⟩,⟨Z1768,Z5632,Z1768,Z1768⟩,⟨(R u116 Z2648 116),(R Z7097 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36069 ok36069)
