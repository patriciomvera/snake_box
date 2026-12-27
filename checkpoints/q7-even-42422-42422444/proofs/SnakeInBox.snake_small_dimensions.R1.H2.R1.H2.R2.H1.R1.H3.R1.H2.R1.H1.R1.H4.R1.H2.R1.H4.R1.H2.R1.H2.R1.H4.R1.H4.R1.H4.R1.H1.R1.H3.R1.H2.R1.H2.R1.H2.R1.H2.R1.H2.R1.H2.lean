import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s23272 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654616164) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 126450683002934) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712333) (lf 7453367386077380771848) (lf 1712333) (lf 1712333)) (lf 3506491)) (node (node (lf 1269899) (lf 85767947468828) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1117004865827684428) (lf 16040583343) (lf 16040583343)) (node (lf 15369789635) (lf 6493974571253223391252) (lf 15369789635) (lf 15369789635)) (lf 3457393)) (node (node (lf 5704491029) (lf 125351037157416) (lf 5704491029) (lf 5704491029)) (node (lf 32439015923739) (lf 1103490769752735756) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040943791) (lf 6789149501329412243482) (lf 16040943791) (lf 16040943791)) (lf 126450682626059)) (node (node (lf 990879889489084556) (lf 1116994970222805044) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 5534653800828964536328) (lf 1630279) (lf 1630279)) (lf 3227913) (lf 918836583665713163))) (node (node (node (lf 1597575) (lf 1117021359777448042) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 9150449853951027707962) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531270608053633044) (lf 7305577262904345001996) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244363)) (node (node (lf 7527046286980976582794) (lf 94563771711528) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 1026937270790029396) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003074083391570215076) (lf 6494019607249497178132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3187075)) (node (node (lf 10134634630) (lf 1117019159478976552) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 1103483074513403936) (lf 106115691405487) (lf 106115691405487)) (node (lf 2007251) (lf 7674593222366639472676) (lf 2007251) (lf 2007251)) (lf 1053936877918584843)) (node (node (lf 105563922071696) (lf 1035944469373550644) (lf 105563922071696) (lf 105563922071696)) (node (lf 1712325) (lf 6272559592575707807752) (lf 1712325) (lf 1712325)) (lf 3293463) (lf 1053947873035026443))) (node (node (node (lf 4630683653) (lf 1116978477548240924) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 8634112156672061128762) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901719) (lf 6272586616372495335436) (lf 8120901719) (lf 8120901719)) (lf 3359063)) (node (node (lf 3288473613) (lf 136347495333928) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 128650377510998) (lf 34638307581975) (lf 34638307581975)) (node (lf 1925227) (lf 6125039690877872898070) (lf 1925227) (lf 1925227)) (lf 954848891969896476)) (node (node (lf 3825377289) (lf 9150449846254446313516) (lf 3825377289) (lf 3825377289)) (node (lf 1597507) (lf 1103492970520854566) (lf 1597507) (lf 1597507)) (node (lf 7986798679) (lf 7231952430489609371686) (lf 7986798679) (lf 7986798679)) (lf 9328836660)) (node (node (lf 55528357437477) (lf 1053968763756265524) (lf 55528357437477) (lf 55528357437477)) (node (lf 128656485138570) (lf 6125012661583527231496) (lf 128656485138570) (lf 128656485138570)) (lf 3260711) (lf 116557292945492))) (node (node (node (lf 581639) (lf 1053928081825644572) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 105560633163840) (lf 7449485359) (lf 7449485359)) (node (lf 14832738461) (lf 7453313345080875483148) (lf 14832738461) (lf 14832738461)) (lf 3506533)) (node (node (lf 14027071633) (lf 105560632983592) (lf 14027071633) (lf 14027071633)) (node (lf 66524816023605) (lf 1117021358502314090) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906726117) (lf 7969786155846221561878) (lf 15906726117) (lf 15906726117)) (lf 9060122664)) (node (node (lf 1286173) (lf 9150638997438796218412) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 1103490772705525816) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023615) (lf 7674674293757002055728) (lf 2023615) (lf 2023615)) (lf 116557292929078)) (node (node (lf 88858040197222780681601030) (lf 105559156588598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 7969732104954111623176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3244337) (lf 9329049686)))) (node (node (node (node (lf 286731) (lf 1053968765702455398) (lf 286731) (lf 286731)) (node (lf 10920724715757726105608) (lf 128649974726710) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1728595) (lf 7969930263337716285448) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 42334217805837) (lf 85769423863836) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 1035940071998275660) (lf 62125695672361) (lf 62125695672361)) (node (lf 15772442787) (lf 6125057704176870785044) (lf 15772442787) (lf 15772442787)) (lf 3424627)) (node (node (lf 117108525670533) (lf 136347495612456) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834533905444192282) (lf 1103473178103300116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7584210993) (lf 6125057710773940551712) (lf 7584210993) (lf 7584210993)) (lf 7516520459)) (node (node (lf 2214846487) (lf 105559156588596) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504384708614) (lf 6124949611188743929864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3195149) (lf 1035930175722176523))) (node (node (node (lf 1335443) (lf 774704900767809564) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 9150503897146556252218) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834406084) (lf 8781316788803793485836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3539277)) (node (node (lf 647199) (lf 94565516541992) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 9150639019429028773972) (lf 3959873587) (lf 3959873587)) (node (lf 13208400242012121219110) (lf 7674674278363839266836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060024331)) (node (node (lf 1543675913) (lf 94561624293420) (lf 1543675913) (lf 1543675913)) (node (lf 105565935583406) (lf 1103478676735262756) (lf 105565935583406) (lf 105565935583406)) (node (lf 2023603) (lf 6789194542823244169252) (lf 2023603) (lf 2023603)) (lf 1116987274648551468)) (node (node (lf 2886000675) (lf 125351037157428) (lf 2886000675) (lf 2886000675)) (node (lf 1613961) (lf 7453151213295266594824) (lf 1613961) (lf 1613961)) (lf 3522841) (lf 1116998269764829248))) (node (node (node (lf 11074084997) (lf 774704905331245084) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 1116994970223247418) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711885013) (lf 6051252709085342334988) (lf 16711885013) (lf 16711885013)) (lf 3359067)) (node (node (lf 5435957257) (lf 5771804712) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 1117018059967332442) (lf 1515577) (lf 1515577)) (node (lf 1630363545428901930) (lf 6272631657866327261206) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85767946993675)) (node (node (lf 5972959241) (lf 954857686519414828) (lf 5972959241) (lf 5972959241)) (node (lf 6644359235) (lf 1103478677137915946) (lf 6644359235) (lf 6644359235)) (node (lf 2023655) (lf 7969822193439333613606) (lf 2023655) (lf 2023655)) (lf 126452897726516)) (node (node (lf 88255274378863047984037892) (lf 1117021358502264884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 7969687068957837836296) (lf 42336231399437) (lf 42336231399437)) (lf 3408169) (lf 116557293158484))) (node (node (node (lf 1630343) (lf 837755300114546716) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 105560633196608) (lf 4228243495) (lf 4228243495)) (node (lf 1777825) (lf 6051207677487115059220) (lf 1777825) (lf 1777825)) (lf 3457383)) (node (node (lf 10134659219) (lf 112156226453544) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 1103478674856214536) (lf 4362543145) (lf 4362543145)) (node (lf 15906676909) (lf 7453367393773962166294) (lf 15906676909) (lf 15906676909)) (lf 3624206347)) (node (node (lf 18143888187405) (lf 112155286749236) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 1103489673596534846) (lf 13758931139) (lf 13758931139)) (node (lf 991297) (lf 7305766438277950718008) (lf 991297) (lf 991297)) (lf 6040240139)) (node (node (lf 95668720124038) (lf 105560632983606) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854107422429315212) (lf 7305658325498614562824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3424565) (lf 126450683035659)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166243942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 125351842578486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 5903624713299868942348) (lf 14295916739) (lf 14295916739)) (lf 3227973)) (node (node (lf 95118293082253) (lf 1035913683719208988) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 1117004865827897420) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 195719848542276) (lf 7305649324896429572116) (lf 195719848542276) (lf 195719848542276)) (lf 3252619)) (node (node (lf 116558232961156) (lf 7516930088) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466155454618) (lf 1103496267847827476) (lf 104466155454618) (lf 104466155454618)) (node (lf 974931) (lf 6789149504627947126816) (lf 974931) (lf 974931)) (lf 136348770959400)) (node (node (lf 4228112407) (lf 954875276826345524) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 7453115184498247565320) (lf 126457193447558) (lf 126457193447558)) (lf 3162383) (lf 1116994971498381370))) (node (node (node (lf 1089541) (lf 918820090991149084) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 102262098280506) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 6272568601973985820684) (lf 48934106488855) (lf 48934106488855)) (lf 3293521)) (node (node (lf 1187975) (lf 105557411659816) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869924) (lf 136347495645270) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040911015) (lf 7674728321559367811092) (lf 16040911015) (lf 16040911015)) (lf 85765396856843)) (node (node (lf 3825475607) (lf 1116987273641361452) (lf 3825475607) (lf 3825475607)) (node (lf 106115691389105) (lf 1103496268921569316) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108019663920054450) (lf 7969786163542802956324) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 9328574516)) (node (node (lf 15235063971) (lf 136347495612468) (lf 15235063971) (lf 15235063971)) (node (lf 972891882010476680) (lf 6051207670890045292552) (lf 972891882010476680) (lf 972891882010476680)) (lf 3473693) (lf 1026932871938015243))) (node (node (node (lf 13221601413) (lf 1026906483658752028) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 954868679890862144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 190221619118106) (lf 7969732107153134878732) (lf 190221619118106) (lf 190221619118106)) (lf 3490139)) (node (node (lf 9731940489) (lf 128649974431784) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 136347495825498) (lf 66524279136309) (lf 66524279136309)) (node (lf 131407411962027) (lf 6494001593950499291158) (lf 131407411962027) (lf 131407411962027)) (lf 1053928081825431563)) (node (node (lf 1269787) (lf 94565516886060) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1103512761998884906) (lf 15235326147) (lf 15235326147)) (node (lf 16711884985) (lf 7969930279830390702118) (lf 16711884985) (lf 16711884985)) (lf 128652189450292)) (node (node (lf 125355869642914) (lf 102260353220662) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 6789122469836043321352) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195179) (lf 1117009263874179083))) (node (node (node (lf 9740061023700435124228) (lf 918820093407363100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 9150620994035402981440) (lf 11879702695) (lf 11879702695)) (node (lf 1859683) (lf 6789077440436839301140) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 10403111059) (lf 1117004865827602472) (lf 10403111059) (lf 10403111059)) (node (lf 1573049) (lf 1103492968507588616) (lf 1573049) (lf 1573049)) (node (lf 62129856929895) (lf 7674755344256643710998) (lf 62129856929895) (lf 62129856929895)) (lf 112159514787880)) (node (node (lf 1279039888305586188) (lf 128649974431796) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15369609413) (lf 1103512763743715396) (lf 15369609413) (lf 15369609413)) (node (lf 3195139) (lf 7969885253729721565240) (lf 3195139) (lf 3195139)) (lf 126450682740747)) (node (node (lf 1035923583015338118) (lf 112157702848566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 7969759126551875895304) (lf 7449747535) (lf 7449747535)) (lf 3359031) (lf 9329049690)))) (node (node (node (node (lf 1335429) (lf 128650377510923) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 128650377510966) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (lf 3260743)) (node (node (lf 112711552966797) (lf 1116978477548830748) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1117009263874195540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15369789605) (lf 7231871355800711905300) (lf 15369789605) (lf 15369789605)) (lf 3449251)) (node (node (lf 5838659603) (lf 125351842578472) (lf 5838659603) (lf 5838659603)) (node (lf 35738356244535) (lf 1103478675795738646) (lf 35738356244535) (lf 35738356244535)) (node (lf 679987) (lf 6494001601647080685604) (lf 679987) (lf 679987)) (lf 954857684640038923)) (node (node (lf 106113677893777) (lf 112157702848564) (lf 106113677893777) (lf 106113677893777)) (node (lf 1712327) (lf 5682263782215928414216) (lf 1712327) (lf 1712327)) (lf 3326223) (lf 105559156588555))) (node (node (node (lf 4630585349) (lf 1026906483658653724) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 102262098313274) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12618104419007622332438) (lf 7674521151578461880332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424597)) (node (node (lf 95667176423558) (lf 6040223784) (lf 95667176423558) (lf 95667176423558)) (node (lf 1387139475112755220) (lf 1117018059967332438) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1892581) (lf 7969930269934786052116) (lf 1892581) (lf 1892581)) (lf 85771235541020)) (node (node (lf 5973155863) (lf 1116987273641377836) (lf 5973155863) (lf 5973155863)) (node (lf 106115624272048) (lf 1103478676869480486) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543)) (lf 116557292929076)) (node (node (lf 12013887651) (lf 1035953265466703924) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 6789077433839769534472) (lf 129206375243971) (lf 129206375243971)) (lf 3195173) (lf 112159515082828))) (node (node (node (lf 1105927) (lf 1116978477548339228) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 954868681635692608) (lf 1433647) (lf 1433647)) (node (lf 1810637) (lf 7453250294686092181516) (lf 1810637) (lf 1810637)) (lf 3375461)) (node (node (lf 10805715081) (lf 1116994970222805032) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136297) (lf 1117018059967430756) (lf 66524279136297) (lf 66524279136297)) (node (lf 1071986469458690218) (lf 7674593214670058078230) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1116978478555529244)) (node (node (lf 837755303000948874) (lf 1026915280557473836) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161633475) (lf 1103496269726875696) (lf 14161633475) (lf 14161633475)) (node (lf 1941725) (lf 7453313361573549899818) (lf 1941725) (lf 1941725)) (lf 136347495333899)) (node (node (lf 1368103) (lf 1116994970222805046) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (lf 3506477) (lf 126452897726550))) (node (node (node (lf 221195) (lf 8412670146501176623132) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 954875278705459276) (lf 12819226795) (lf 12819226795)) (node (lf 6913024067) (lf 6051225691885624573972) (lf 6913024067) (lf 6913024067)) (lf 3244399)) (node (node (lf 14161240211) (lf 1035944469373550632) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 1103463281961631756) (lf 16644571321) (lf 16644571321)) (node (lf 13503521126143398363182) (lf 6051252716781923729434) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 9328869416)) (node (node (lf 121506840682637) (lf 102260621656116) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543813) (lf 1103496271471706186) (lf 15369543813) (lf 15369543813)) (node (lf 3514795) (lf 8781623057767711047736) (lf 3514795) (lf 3514795)) (lf 9329049654)) (node (node (lf 31339370061863) (lf 1053958868151468086) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712209) (lf 7969786148149640167432) (lf 1712209) (lf 1712209)) (lf 3359035) (lf 1035953267681312868))))) (node (node (node (node (node (lf 286725) (lf 1117018060974129252) (lf 286725) (lf 286725)) (node (lf 31338833158153) (lf 128649974693942) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432081) (lf 7674728314962298044424) (lf 14027432081) (lf 14027432081)) (lf 3522875)) (node (node (lf 1400971) (lf 1026906483659030556) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 112157702963276) (lf 1450033) (lf 1450033)) (node (lf 15369789603) (lf 6789122476433113088020) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 5704687637) (lf 126450683002920) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629418) (lf 1103496267310956556) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16040911023) (lf 6789167515727921758234) (lf 16040911023) (lf 16040911023)) (lf 126453166161960)) (node (node (lf 990878240020267148) (lf 918839882200645684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687883331) (lf 5682227753418909384712) (lf 56630687883331) (lf 56630687883331)) (lf 3293449) (lf 918836587893719098))) (node (node (node (lf 1204363) (lf 136348502524016) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 8412634134196832010298) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522401300) (lf 7453151215494289850380) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3375437)) (node (node (lf 7527046286980775231620) (lf 94564040146984) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1035944470044786772) (lf 1466419) (lf 1466419)) (node (lf 1892455) (lf 7969759133148945661972) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 10134634630) (lf 128650377510952) (lf 10134634630) (lf 10134634630)) (node (lf 12953575611) (lf 1103489671583268896) (lf 12953575611) (lf 12953575611)) (node (lf 2007219) (lf 7969741127546529169444) (lf 2007219) (lf 2007219)) (lf 94567060602924)) (node (node (lf 1335331) (lf 1053958868151468084) (lf 1335331) (lf 1335331)) (node (lf 14027366537) (lf 6493920521460625080328) (lf 14027366537) (lf 14027366537)) (lf 3326231) (lf 105562176880704))) (node (node (node (lf 4630814725) (lf 774704901304713244) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 9150620990736868098106) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901717) (lf 6789095450437302304780) (lf 8120901717) (lf 8120901717)) (lf 3408215)) (node (node (lf 5435957261) (lf 102258474139688) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1117021358502264918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 61030076604459) (lf 6789122477532624715798) (lf 61030076604459) (lf 61030076604459)) (lf 954848888546885643)) (node (node (lf 5972860937) (lf 918828889500385324) (lf 5972860937) (lf 5972860937)) (node (lf 4765294659) (lf 1103496269055787046) (lf 4765294659) (lf 4765294659)) (node (lf 7986798647) (lf 7305739406784581795878) (lf 7986798647) (lf 7986798647)) (lf 6040223755)) (node (node (lf 55528894308389) (lf 126451354222644) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 6493947543058389352456) (lf 1679437) (lf 1679437)) (lf 3309863) (lf 116554273030155))) (node (node (node (lf 1122439) (lf 85769423601692) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1116998268757917760) (lf 3154468903) (lf 3154468903)) (node (lf 1810641) (lf 7674674273965792755724) (lf 1810641) (lf 1810641)) (lf 3539301)) (node (node (lf 14027202705) (lf 1116998268757737512) (lf 14027202705) (lf 14027202705)) (node (lf 3825639465) (lf 1103458883646619656) (lf 3825639465) (lf 3825639465)) (node (lf 15906726093) (lf 7010591492808599076886) (lf 15906726093) (lf 15906726093)) (lf 3489988619)) (node (node (lf 18143888236565) (lf 1116987273641852972) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 1103492971728814136) (lf 55531042021381) (lf 55531042021381)) (node (lf 1958079) (lf 7969822198936891752496) (lf 1958079) (lf 1958079)) (lf 116557561364534)) (node (node (lf 88859811084653856798556166) (lf 1026926274868150326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 8781388844198808289288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3309873) (lf 136348502523990)))) (node (node (node (node (lf 548875) (lf 1053968763756265483) (lf 548875) (lf 548875)) (node (lf 10920724719606218145800) (lf 7516930102) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5839167571) (lf 8781623031379431981064) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 1116978477548617756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 9150621000632472748108) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634112179769926238370) (lf 6272631656766815633428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473779)) (node (node (lf 85771907383428) (lf 125351037190184) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 1103478675661520916) (lf 105015911276699) (lf 105015911276699)) (node (lf 62129856716849) (lf 6493992592248802672672) (lf 62129856716849) (lf 62129856716849)) (lf 9329049640)) (node (node (lf 4228128799) (lf 1053947873035026484) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 6272523563778688778248) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 3244301) (lf 102263910432826))) (node (node (node (lf 1597587) (lf 85765396955164) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 954865383100809274) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 5682272791614206427148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178833)) (node (node (lf 647215) (lf 1116987273641295912) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 1117009263874408532) (lf 12550824099) (lf 12550824099)) (node (lf 15504007367) (lf 7969822183543728963604) (lf 15504007367) (lf 15504007367)) (lf 136348502523915)) (node (node (lf 3825393685) (lf 954857684640104492) (lf 3825393685) (lf 3825393685)) (node (lf 1581121) (lf 1103483074781839396) (lf 1581121) (lf 1581121)) (node (lf 1859795) (lf 7305703376888051138596) (lf 1859795) (lf 1859795)) (lf 1116987273641295883)) (node (node (lf 11208532131) (lf 126450683002932) (lf 11208532131) (lf 11208532131)) (node (lf 1777873) (lf 7969660047360073564168) (lf 1777873) (lf 1777873)) (lf 3244315) (lf 1116998268757737483))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 8486421113790339317824) (lf 130304007577741) (lf 130304007577741)) (node (lf 2040025) (lf 6125039685380314759180) (lf 2040025) (lf 2040025)) (lf 3391835)) (node (node (lf 3288604689) (lf 6040240168) (lf 3288604689) (lf 3288604689)) (node (lf 35737953558581) (lf 1117019159478976602) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630361895557480490) (lf 6493992586751244533782) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235835932)) (node (node (lf 5973155849) (lf 9150539918246993887276) (lf 5973155849) (lf 5973155849)) (node (lf 13356277955) (lf 1103483075184492586) (lf 13356277955) (lf 13356277955)) (node (lf 2039929) (lf 8781478932684030279718) (lf 2039929) (lf 2039929)) (lf 126453166161972)) (node (node (lf 125905692565667) (lf 136347495825460) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 6051252706886319079432) (lf 44535388872717) (lf 44535388872717)) (lf 3457321) (lf 116555749425163))) (node (node (node (lf 1122313) (lf 9150422815860589019164) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1116998268757950528) (lf 7449468967) (lf 7449468967)) (node (lf 1712289) (lf 6124994653782087483412) (lf 1712289) (lf 1712289)) (lf 3359083)) (node (node (lf 10403094675) (lf 1026932871938015272) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 1103483072902791176) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906480301) (lf 7674728322658879438870) (lf 15906480301) (lf 15906480301)) (lf 102263909990440)) (node (node (lf 1279039888305635348) (lf 116553870131252) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369543875) (lf 1103490773108179006) (lf 15369543875) (lf 15369543875)) (node (lf 925761) (lf 7969849224932702535736) (lf 925761) (lf 925761)) (lf 9328869430)) (node (node (lf 1035923583015338118) (lf 1116998268757737526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 7674593206973476683784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3473717) (lf 128649974726667)))) (node (node (node (node (lf 1106053) (lf 1117019160485757030) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1117018059967332406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (lf 3162439)) (node (node (lf 112710479126669) (lf 9150620974244193681436) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494582086001678942224) (lf 1026937269984608340) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 195719848542244) (lf 7969732111551181389844) (lf 195719848542244) (lf 195719848542244)) (lf 3375481)) (node (node (lf 954848892909928580) (lf 136347495645224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155389082) (lf 1103512760522489876) (lf 104466155389082) (lf 104466155389082)) (node (lf 974899) (lf 7969741125347505913888) (lf 974899) (lf 974899)) (lf 94561490010123)) (node (node (lf 1318945) (lf 112155958018100) (lf 1318945) (lf 1318945)) (node (lf 14564253893) (lf 7674476113383164837896) (lf 14564253893) (lf 14564253893)) (lf 3211535) (lf 918839882200645643))) (node (node (node (lf 872488965) (lf 954848888546983964) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1116994970223034426) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 6493929530858903093260) (lf 47834326425623) (lf 47834326425623)) (lf 3342673)) (node (node (lf 1433745) (lf 112155286732840) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869908) (lf 1035953265466703958) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15503777959) (lf 7969876226739257507860) (lf 15503777959) (lf 15503777959)) (lf 85771235524636)) (node (node (lf 5972959255) (lf 94563771793452) (lf 5972959255) (lf 5972959255)) (node (lf 106115691389089) (lf 1103500666968145956) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040053) (lf 7969822192339821985828) (lf 2040053) (lf 2040053)) (lf 102263909990452)) (node (node (lf 11476983971) (lf 128649974726708) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (lf 3490077) (lf 1035940071326973963))) (node (node (node (lf 11074183301) (lf 1035913683047710748) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 954868680159297600) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558295504352788506) (lf 6789149493632830849036) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539291)) (node (node (lf 10805715085) (lf 7516635176) (lf 10805715085) (lf 10805715085)) (node (lf 4362543159) (lf 9150621013826612281444) (lf 4362543159) (lf 4362543159)) (node (lf 131407411765419) (lf 6789149499130388987926) (lf 131407411765419) (lf 131407411765419)) (lf 85770967580700)) (node (node (lf 50031738724379) (lf 1116987273641639980) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1103483075587145776) (lf 13624729795) (lf 13624729795)) (node (lf 1121531563521802424) (lf 7453277332776530870314) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9060614196)) (node (node (lf 1026915284114751620) (lf 102260621656118) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 7969714090555602108424) (lf 114912724082885) (lf 114912724082885)) (lf 3375405) (lf 1117009265149542484))) (node (node (node (lf 79174032212100) (lf 9150503880653881835548) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 1053947873438023744) (lf 12819243183) (lf 12819243183)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 3506539)) (node (node (lf 12013723795) (lf 116554004594728) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1103496267042521096) (lf 16644571321) (lf 16644571321)) (node (lf 62129856929871) (lf 7969903249436533407766) (lf 62129856929871) (lf 62129856929871)) (lf 116557292929064)) (node (node (lf 88521223397525) (lf 7516635188) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931077) (lf 1103496271203270726) (lf 13758931077) (lf 13758931077)) (node (lf 3318163) (lf 7674755362948341383224) (lf 3318163) (lf 3318163)) (lf 128651921014838)) (node (node (lf 26940786663461) (lf 1117004865827602486) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 6789194527430081380360) (lf 5302214727) (lf 5302214727)) (lf 3408183) (lf 136348502523994)))) (node (node (node (node (lf 1597573) (lf 128652189499498) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 1117021358502264886) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522516036) (lf 6789068428839538032652) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293511)) (node (node (lf 6346382602072256233604) (lf 94561490010152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 116555749474388) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906676933) (lf 7305658332095684329492) (lf 15906676933) (lf 15906676933)) (lf 3473785)) (node (node (lf 5838725143) (lf 1117018059967332392) (lf 5838725143) (lf 5838725143)) (node (lf 35738356244511) (lf 1103483073842315286) (lf 35738356244511) (lf 35738356244511)) (node (lf 1666396739890462770) (lf 6789149506826970382372) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94564040146955)) (node (node (lf 10805813393) (lf 1117004865827602484) (lf 10805813393) (lf 10805813393)) (node (lf 1777863) (lf 5903624711100845686792) (lf 1777863) (lf 1777863)) (lf 3211543) (lf 1026926274868150283))) (node (node (node (lf 1409392645) (lf 1035913683047612444) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 1116994970223067194) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1777753) (lf 7969669056758351577100) (lf 1777753) (lf 1777753)) (lf 3473749)) (node (node (lf 1187857) (lf 125351036878888) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1053968763756265558) (lf 34638441930791) (lf 34638441930791)) (node (lf 2040039) (lf 6125012669280108625942) (lf 2040039) (lf 2040039)) (lf 837755301926486044)) (node (node (lf 2214764553) (lf 837764096207568940) (lf 2214764553) (lf 2214764553)) (node (lf 106115624272032) (lf 1103483074916057126) (lf 106115624272032) (lf 106115624272032)) (node (lf 8121147495) (lf 7674638259462424887334) (lf 8121147495) (lf 8121147495)) (lf 116553870114827)) (node (node (lf 15235113123) (lf 1053967664244621364) (lf 15235113123) (lf 15235113123)) (node (lf 112163810721930) (lf 7010438362724686807048) (lf 112163810721930) (lf 112163810721930)) (lf 3309861) (lf 1117004866834595916))) (node (node (node (lf 73735) (lf 837755296490635292) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 9150539929242110165056) (lf 3288719403) (lf 3288719403)) (node (lf 1810589) (lf 7969759128750899150860) (lf 1810589) (lf 1810589)) (lf 3391845)) (node (node (lf 11879456905) (lf 954868679756480552) (lf 11879456905) (lf 11879456905)) (node (lf 8120639543) (lf 1053968764158951526) (lf 8120639543) (lf 8120639543)) (node (lf 1071986469458493610) (lf 7969741119849947774998) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1116978477548142603)) (node (node (lf 85772310036618) (lf 9150611975841031946284) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235375299) (lf 1103500667773452336) (lf 15235375299) (lf 15235375299)) (node (lf 16376496348) (lf 7231952435987167510576) (lf 16376496348) (lf 16376496348)) (lf 136348770959412)) (node (node (lf 30239321546787) (lf 918839882200645686) (lf 30239321546787) (lf 30239321546787)) (node (lf 130306155323533) (lf 6789140484234552836104) (lf 130306155323533) (lf 130306155323533)) (lf 3522861) (lf 126450683002891))) (node (node (node (lf 352267) (lf 8486457122796149047324) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 9150539935839179931724) (lf 16040452267) (lf 16040452267)) (node (lf 6913024035) (lf 6125012668180596998164) (lf 6913024035) (lf 6913024035)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 116555749425192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1103473177566429196) (lf 16644571321) (lf 16644571321)) (node (lf 13503516619794991923246) (lf 6125039693076896153626) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 125353386082344)) (node (node (lf 121506572181645) (lf 1035930175722176564) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377247941) (lf 1103512764549021776) (lf 125908377247941) (lf 125908377247941)) (lf 3547567) (lf 136348502523958)) (node (node (lf 26940786663433) (lf 116555749425206) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513254010252525584) (lf 8781442887394336833544) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3391803) (lf 1035953265466703883))))) (node (node (node (node (node (lf 548869) (lf 1117018059967332363) (lf 548869) (lf 548869)) (node (lf 31339370061833) (lf 7516897334) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027432081) (lf 7969885227341442498568) (lf 14027432081) (lf 14027432081)) (lf 3244351)) (node (node (lf 1663115) (lf 1035913683047989276) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 1117004865827717196) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772475619) (lf 7010483405318030360596) (lf 15772475619) (lf 15772475619)) (lf 3359091)) (node (node (lf 46732801187861) (lf 128649974693928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 1103512759985618956) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407344877742) (lf 7010591495007622332442) (lf 131407344877742) (lf 131407344877742)) (lf 128652189450280)) (node (node (lf 990879889489035404) (lf 954868679756480564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664488512300269574) (lf 5903588682303826657288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 3326217) (lf 954865384912748602))) (node (node (node (lf 1335435) (lf 136347495825419) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 8486421110491804434490) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510330785941) (lf 7674512144379207122956) (lf 121510330785941) (lf 121510330785941)) (lf 3457357)) (node (node (lf 253969) (lf 1026915279751708712) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 9150621005030519259220) (lf 3691421747) (lf 3691421747)) (node (lf 56631493189671) (lf 7969786154746709934100) (lf 56631493189671) (lf 56631493189671)) (lf 3416479)) (node (node (lf 1237126) (lf 1117021358502264872) (lf 1237126) (lf 1237126)) (node (lf 12953575599) (lf 1103490771094913056) (lf 12953575599) (lf 12953575599)) (node (lf 2023651) (lf 6494019616045590200356) (lf 2023651) (lf 2023651)) (lf 94565516541963)) (node (node (lf 2617548835) (lf 116555749425204) (lf 2617548835) (lf 2617548835)) (node (lf 1777861) (lf 6789068426640514777096) (lf 1777861) (lf 1777861)) (lf 3408153) (lf 105560632983563))) (node (node (node (lf 9463472261) (lf 7822194192156302082076) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 1053944574903140410) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777877) (lf 7231817308207136849932) (lf 1777877) (lf 1777877)) (lf 3424599)) (node (node (lf 2214731785) (lf 112155286749224) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 136347495825494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630363545429098570) (lf 7969714098252183502870) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954848892238331932)) (node (node (lf 5973155861) (lf 9150503889449974857772) (lf 5973155861) (lf 5973155861)) (node (lf 5033730115) (lf 1103500667102363686) (lf 5033730115) (lf 5033730115)) (node (lf 7986667575) (lf 7453313359374526644262) (lf 7986667575) (lf 7986667575)) (lf 9328869428)) (node (node (lf 55528894341157) (lf 1117019159478976564) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 7305604282303086018568) (lf 44535388921925) (lf 44535388921925)) (lf 3326247) (lf 1035944471588290644))) (node (node (node (lf 1237127) (lf 1116978477548355612) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1026926274868363328) (lf 4228243499) (lf 4228243499)) (node (lf 1810593) (lf 5682272796012252938260) (lf 1810593) (lf 1810593)) (lf 3359079)) (node (node (lf 1204243) (lf 954875276826345512) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 1103472077786349576) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906726061) (lf 7969822184643240591382) (lf 15906726061) (lf 15906726061)) (lf 9328558120)) (node (node (lf 18143888236557) (lf 102258474139700) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868503918561476612) (lf 1103496270263746616) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16510730430) (lf 8781478938181588418608) (lf 16510730430) (lf 16510730430)) (lf 9060401206)) (node (node (lf 88859811120682653817520134) (lf 1035933474257109046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 6494001586253917896712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3375413) (lf 136347495612427)))) (node (node (node (node (lf 286739) (lf 126452897808486) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 136347495645238) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (lf 3178821)) (node (node (lf 81000833945388945089052676) (lf 85769423896604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416572945) (lf 1053954470507790412) (lf 35737416572945) (lf 35737416572945)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3506547)) (node (node (lf 954848892909928580) (lf 126450683035688) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 1103483073708097556) (lf 105015911211163) (lf 105015911211163)) (node (lf 7583965233) (lf 7969732118148251156512) (lf 7583965233) (lf 7583965233)) (lf 136348502523944)) (node (node (lf 2080595991) (lf 105560632983604) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 6493884492663606050824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3260685) (lf 1116994971229945914))) (node (node (node (lf 1597603) (lf 85765531172892) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 9150539925943575281722) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 6051207673089068548108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211601)) (node (node (lf 81605370723245044590002182) (lf 3624304680) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 126450683035734) (lf 12550824083) (lf 12550824083)) (node (lf 15504007335) (lf 7969849205141493235732) (lf 15504007335) (lf 15504007335)) (lf 85771235426332)) (node (node (lf 5972877333) (lf 94563771777068) (lf 5972877333) (lf 5972877333)) (node (lf 35738356162593) (lf 1103489671851704356) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859763) (lf 7453277329477995986980) (lf 1859763) (lf 1859763)) (lf 1116987274916986924)) (node (node (lf 11476967587) (lf 128649974693940) (lf 11476967587) (lf 11476967587)) (node (lf 1712265) (lf 5682272789415183171592) (lf 1712265) (lf 1712265)) (lf 3375389) (lf 1116998270033264704))) (node (node (node (lf 10000375941) (lf 85765531271196) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 918839884616663104) (lf 130303739076749) (lf 130303739076749)) (node (lf 190221619183690) (lf 7969714092754625363980) (lf 190221619183690) (lf 190221619183690)) (lf 3440987)) (node (node (lf 5436088337) (lf 125351036895272) (lf 5436088337) (lf 5436088337)) (node (lf 31339772813353) (lf 128650377511002) (lf 31339772813353) (lf 31339772813353)) (node (lf 130307900137643) (lf 6789140491931134230550) (lf 130307900137643) (lf 130307900137643)) (lf 1026906486276390940)) (node (node (lf 10330428900450144256008) (lf 1026915279752052780) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 13624713411) (lf 1103489672254357546) (lf 13624713411) (lf 13624713411)) (node (lf 1693419988264353848) (lf 7969876236634862157862) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 128651921014836)) (node (node (lf 125905692565637) (lf 918836583665713206) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 6125039683181291503624) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3522857) (lf 116557561593940))) (node (node (node (lf 2751537157) (lf 864776897878818844) (lf 2751537157) (lf 2751537157)) (node (lf 7449600047) (lf 1026926275673751616) (lf 7449600047) (lf 7449600047)) (node (lf 14832836769) (lf 6272568606372032331796) (lf 14832836769) (lf 14832836769)) (lf 3391851)) (node (node (lf 12013707411) (lf 1035940071326973992) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 1103489669972656136) (lf 8120705081) (lf 8120705081)) (node (lf 1067481769849749676) (lf 7969876227838769135638) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 105562176487464)) (node (node (lf 1279039888305635340) (lf 5771804724) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 1103490773510832196) (lf 125908377182403) (lf 125908377182403)) (node (lf 3162371) (lf 7453367412465659838520) (lf 3162371) (lf 3162371)) (lf 125353386082358)) (node (node (lf 126455045701766) (lf 1026932871938015286) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 7969741112153366380552) (lf 5436465227) (lf 5436465227)) (lf 3506485) (lf 9060614234)))) (node (node (node (node (lf 1138821) (lf 1117019159478976523) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 126451354222646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 116562394103954) (lf 6124985642184786214924) (lf 116562394103954) (lf 116562394103954)) (lf 3211591)) (node (node (lf 112711552868493) (lf 1053928082228723740) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 1035944469373567060) (lf 106114751783085) (lf 106114751783085)) (node (lf 1603336999258325028) (lf 6494001592850987663380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249)) (node (node (lf 116558702747780) (lf 1035953265466703912) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816283967642) (lf 1103472078725873686) (lf 102816283967642) (lf 102816283967642)) (node (lf 811091) (lf 7969786161343779700768) (lf 811091) (lf 811091)) (lf 864785690750451723)) (node (node (lf 4362346525) (lf 112156226453556) (lf 4362346525) (lf 4362346525)) (node (lf 1630405) (lf 7969624018563054534664) (lf 1630405) (lf 1630405)) (lf 3244303) (lf 954868679756480523))) (node (node (node (lf 1409359877) (lf 85767678656540) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458404) (lf 1026922976333479994) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12618104419557713788950) (lf 7231799293808627335180) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375445)) (node (node (lf 1433739) (lf 116553870114856) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 1053967664244621398) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076870067985174806694) (lf 7674755343157132083220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85770967105564)) (node (node (lf 3825393673) (lf 1026915279751790636) (lf 3825393673) (lf 3825393673)) (node (lf 106115691323553) (lf 1103512761596231716) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007269) (lf 6789167522324991524902) (lf 2007269) (lf 2007269)) (lf 105557411659787)) (node (node (lf 12013854883) (lf 7516930100) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 6272568599774962565128) (lf 58829979623499) (lf 58829979623499)) (lf 3522845) (lf 1053954470104891403))) (node (node (node (lf 13221666949) (lf 1053928081825628188) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 8412670166292385923136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558295504352788506) (lf 7969741114352389636108) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 11879456909) (lf 136347495350312) (lf 11879456909) (lf 11879456909)) (node (lf 66524816023607) (lf 1053967664647323748) (lf 66524816023607) (lf 66524816023607)) (node (lf 129207851638955) (lf 7231871356900223533078) (lf 129207851638955) (lf 129207851638955)) (lf 85769423388683)) (node (node (lf 85231410240267290920763402) (lf 94565516918828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 1103489672657010736) (lf 14161600707) (lf 14161600707)) (node (lf 2007277) (lf 7969786166841337839658) (lf 2007277) (lf 2007277)) (lf 7516618763)) (node (node (lf 125355399856260) (lf 1053944574500094006) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871749) (lf 6125057697579801018376) (lf 130305886871749) (lf 130305886871749)) (lf 3440941) (lf 9328869462))) (node (node (node (lf 1138699) (lf 954848888681562140) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9150639008433912496192) (lf 16040468655) (lf 16040468655)) (node (lf 7181475939) (lf 7453160227091591118868) (lf 7181475939) (lf 7181475939)) (lf 3539307)) (node (node (lf 14161207443) (lf 116554273030184) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 1103500665089097736) (lf 16644571321) (lf 16644571321)) (node (lf 110620845065368920025317422) (lf 7969930271034297679894) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116557561364520)) (node (node (lf 121506572230797) (lf 136347495350324) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369674949) (lf 1103500669249847366) (lf 15369674949) (lf 15369674949)) (node (lf 3350935) (lf 7969903268128231079992) (lf 3350935) (lf 3350935)) (lf 128652189450294)) (node (node (lf 31338833174565) (lf 116554004594742) (lf 31338833174565) (lf 31338833174565)) (node (lf 7449731147) (lf 7305703361494888349704) (lf 7449731147) (lf 7449731147)) (lf 3424567) (lf 136347495645195)))) (node (node (node (node (lf 1204359) (lf 1117021359509012586) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 136347495825462) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522515988) (lf 7010429357724455305228) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3342663)) (node (node (lf 7526974222789667537028) (lf 94561624227880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1117009263874228308) (lf 97318457409680) (lf 97318457409680)) (node (lf 15906676901) (lf 7674593213570546450452) (lf 15906676901) (lf 15906676901)) (lf 3506553)) (node (node (lf 5838921751) (lf 1053968763756265512) (lf 5838921751) (lf 5838921751)) (node (lf 96111964126363120197550110) (lf 1103472079396962336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2023669) (lf 7305658340891777351716) (lf 2023669) (lf 2023669)) (lf 1026915279751708683)) (node (node (lf 12953329821) (lf 116554004594740) (lf 12953329821) (lf 12953329821)) (node (lf 14564253833) (lf 6051198663690790535176) (lf 14564253833) (lf 14564253833)) (lf 3227927) (lf 1035933476472012864))) (node (node (node (lf 2483134469) (lf 1053928081825529884) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 8634103149472806371386) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882133) (lf 6051225687487578062860) (lf 66526426882133) (lf 66526426882133)) (lf 3490133)) (node (node (lf 1140957193) (lf 126450682724392) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 126451354222678) (lf 31339772698647) (lf 31339772698647)) (node (lf 2040037) (lf 6272586621870053474326) (lf 2040037) (lf 2040037)) (lf 864776894657298443)) (node (node (lf 3825475605) (lf 9150422824656682041388) (lf 3825475605) (lf 3825475605)) (node (lf 106115624206496) (lf 1103489671985922086) (lf 106115624206496) (lf 106115624206496)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479)) (lf 116557561364532)) (node (node (lf 1351717) (lf 125351842578484) (lf 1351717) (lf 1351717)) (node (lf 128656552321162) (lf 7969669054559328321544) (lf 128656552321162) (lf 128656552321162)) (lf 3162407) (lf 1117004865827602443))) (node (node (node (lf 188423) (lf 954848888547098652) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1026926274868330560) (lf 3288719399) (lf 3288719399)) (node (lf 14832804045) (lf 7969786150348663422988) (lf 14832804045) (lf 14832804045)) (lf 3424613)) (node (node (lf 14026940553) (lf 105558888153128) (lf 14026940553) (lf 14026940553)) (node (lf 35737953542185) (lf 9150639029324633423974) (lf 35737953542185) (lf 35737953542185)) (node (lf 1062978719843958954) (lf 6494019608349008805910) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116978478823964700)) (node (node (lf 102265051635850) (lf 9150620983040286703660) (lf 102265051635850) (lf 102265051635850)) (node (lf 1613893) (lf 1103512762401538096) (lf 1613893) (lf 1613893)) (node (lf 2023663) (lf 7305739412282139934768) (lf 2023663) (lf 2023663)) (lf 102263909990454)) (node (node (lf 56627600613411) (lf 954868679756480566) (lf 56627600613411) (lf 56627600613411)) (node (lf 121509793800333) (lf 7305649318299359805448) (lf 121509793800333) (lf 121509793800333)) (lf 3178801) (lf 126453166162006))) (node (node (node (lf 614411) (lf 954848890426392604) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1026932871938097228) (lf 12819226791) (lf 12819226791)) (node (lf 15504023779) (lf 6051252713483388846100) (lf 15504023779) (lf 15504023779)) (lf 3309935)) (node (node (lf 1220629) (lf 1117009263874179112) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1103478675124649996) (lf 1531963) (lf 1531963)) (node (lf 16040943847) (lf 6789140494130157486106) (lf 16040943847) (lf 16040943847)) (lf 125351036780555)) (node (node (lf 720662262378037388) (lf 1053944574500094004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182341) (lf 1103512765085892696) (lf 125908377182341) (lf 125908377182341)) (lf 3178761) (lf 136347495350283)) (node (node (lf 31338833174537) (lf 1117009263874179126) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226540220432) (lf 7969822176946659196936) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3440955) (lf 1053967664244621323))))) (node (node (node (node (node (lf 155659) (lf 1117018061242564708) (lf 155659) (lf 155659)) (node (lf 10920724719606218145828) (lf 136347495612470) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712273) (lf 7674755336560062316552) (lf 1712273) (lf 1712273)) (lf 3309887)) (node (node (lf 1155085) (lf 1053928081825906716) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1026932872743518284) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772442819) (lf 7969714097152671875092) (lf 15772442819) (lf 15772442819)) (lf 3391859)) (node (node (lf 117108525670547) (lf 7516897320) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 1103472078591655956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7584211025) (lf 7969822186842263846938) (lf 7584211025) (lf 7584211025)) (lf 9060614184)) (node (node (lf 2214846491) (lf 105558888153140) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 6051162634893771505672) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3178765) (lf 102263910219834))) (node (node (node (lf 1597579) (lf 136348770959472) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 918836586081779770) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307415701) (lf 7969660049559096819724) (lf 119311307415701) (lf 119311307415701)) (lf 3490125)) (node (node (lf 385055) (lf 1035922479140667432) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 1053958868554301524) (lf 3959857203) (lf 3959857203)) (node (lf 61029808136231) (lf 7453313349478921994260) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 2214780949) (lf 136347495825448) (lf 2214780949) (lf 2214780949)) (node (lf 12819325103) (lf 1103473179177041956) (lf 12819325103) (lf 12819325103)) (node (lf 2023635) (lf 7969759141945038684196) (lf 2023635) (lf 2023635)) (lf 94567329038380)) (node (node (lf 2885984291) (lf 1117009263874179124) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 7010429355525432049672) (lf 14564237449) (lf 14564237449)) (lf 3490073) (lf 105562445316160))) (node (node (node (lf 10000343173) (lf 8412490002516081475612) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 9150639005135377612858) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885013) (lf 7453178237092054122508) (lf 16711885013) (lf 16711885013)) (lf 3490135)) (node (node (lf 3288473609) (lf 116553870131240) (lf 3288473609) (lf 3288473609)) (node (lf 93696104703966975552176150) (lf 125351842578522) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630363545429098538) (lf 6125057705276382412822) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85771235803164)) (node (node (lf 3825475593) (lf 8412670155297269645356) (lf 3825475593) (lf 3825475593)) (node (lf 5033746499) (lf 1103512761730449446) (lf 5033746499) (lf 5033746499)) (node (lf 2040055) (lf 7674674288259443916838) (lf 2040055) (lf 2040055)) (lf 125351036878859)) (node (node (lf 88253503491431971867082756) (lf 128650377510964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 7453178234893030866952) (lf 44535388921869) (lf 44535388921869)) (lf 3375401) (lf 1035944469373550603))) (node (node (node (lf 1368199) (lf 8486340029205837201436) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1035933474257322048) (lf 7449468971) (lf 7449468971)) (node (lf 1777873) (lf 5903633724897170210836) (lf 1777873) (lf 1777873)) (lf 3408231)) (node (node (lf 1812127763) (lf 112155958018088) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 1103473177297993736) (lf 8120639541) (lf 8120639541)) (node (lf 15906676941) (lf 7969849206241004863510) (lf 15906676941) (lf 15906676941)) (lf 9060139048)) (node (node (lf 15944730714125) (lf 105557411676212) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 1103500668310323256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 991345) (lf 7969849220534656024624) (lf 991345) (lf 991345)) (lf 9328836662)) (node (node (lf 88859811120685952352403462) (lf 1053947873035026486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 6789149491433807593480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3391797) (lf 125351037190155)))) (node (node (node (node (lf 548899) (lf 126451354222603) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 1035953265466703926) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (lf 3195205)) (node (node (lf 81000834017446539126980612) (lf 1026906484464451612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 9150639015030982262860) (lf 62126769446953) (lf 62126769446953)) (node (lf 55531981545509) (lf 7010501419716539875348) (lf 55531981545509) (lf 55531981545509)) (lf 3539315)) (node (node (lf 116558702747794) (lf 128649974726696) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466155454634) (lf 1103490770289606676) (lf 104466155454634) (lf 104466155454634)) (node (lf 1657386792661942320) (lf 6494001599448057430048) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136347495235595)) (node (node (lf 4228112411) (lf 1116998268757737524) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 7231754255613330292744) (lf 15503777987) (lf 15503777987)) (lf 3326221) (lf 1116994970222805003))) (node (node (node (lf 7158066364012550996100) (lf 837755296490520604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1035930175722405946) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 6124994649384040972300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244369)) (node (node (lf 1187979) (lf 102258474123304) (lf 1187979) (lf 1187979)) (node (lf 102266595197074) (lf 7516930134) (lf 102266595197074) (lf 102266595197074)) (node (lf 16040911047) (lf 7453367392674450538516) (lf 16040911047) (lf 16040911047)) (lf 85770967089180)) (node (node (lf 2214780937) (lf 94565516607532) (lf 2214780937) (lf 2214780937)) (node (lf 4362592289) (lf 1103490771363348516) (lf 4362592289) (lf 4362592289)) (node (lf 1728691) (lf 7674638258362913259556) (lf 1728691) (lf 1728691)) (lf 9060139060)) (node (node (lf 12013838499) (lf 7516897332) (lf 12013838499) (lf 12013838499)) (node (lf 1777801) (lf 5903633718300100444168) (lf 1777801) (lf 1777801)) (lf 3440925) (lf 112159514902604))) (node (node (node (lf 11074117765) (lf 85767678754844) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 9150503900445091135552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 190221619183642) (lf 6125057699778824273932) (lf 190221619183642) (lf 190221619183642)) (lf 3473755)) (node (node (lf 5436219409) (lf 126450682740776) (lf 5436219409) (lf 5436219409)) (node (lf 3825655861) (lf 1117021358502264922) (lf 3825655861) (lf 3825655861)) (node (lf 131407411962059) (lf 7969732112650693017622) (lf 131407411962059) (lf 131407411962059)) (lf 1035913685531148316)) (node (node (lf 10330573028833030750228) (lf 1035922479141011500) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 14161584323) (lf 1103490771766001706) (lf 14161584323) (lf 14161584323)) (node (lf 16712130745) (lf 7969885243834116915238) (lf 16712130745) (lf 16712130745)) (lf 128649974415371)) (node (node (lf 94569074278532) (lf 954865381221548086) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 6493974564656153624584) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3162411) (lf 1117009264881107028))) (node (node (node (lf 2751602697) (lf 9150449837458353291292) (lf 2751602697) (lf 2751602697)) (node (lf 11879702699) (lf 9150611986836148224064) (lf 11879702699) (lf 11879702699)) (node (lf 120960776274080) (lf 6493929535256949604372) (lf 120960776274080) (lf 120960776274080)) (lf 3441003)) (node (node (lf 14161191059) (lf 112157702848552) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 1103490769484300296) (lf 8120639529) (lf 8120639529)) (node (lf 1957999) (lf 7969885235038023893014) (lf 1957999) (lf 1957999)) (lf 112155286634507)) (node (node (lf 1279038238836817932) (lf 125351036895284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295867589) (lf 1103500669115629636) (lf 14295867589) (lf 14295867589)) (node (lf 3187075) (lf 7674728341350577111096) (lf 3187075) (lf 3187075)) (lf 126452897726518)) (node (node (lf 126455515504774) (lf 1053954470104891446) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465223) (lf 6494019600652427411464) (lf 5436465223) (lf 5436465223)) (lf 3522869) (lf 7516930059)))) (node (node (node (node (lf 1204357) (lf 1117019160754192486) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 1117019159478976566) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 6272559594774731063308) (lf 1744981) (lf 1744981)) (lf 3227975)) (node (node (lf 112711552835717) (lf 9150638988642703196188) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 116555749441620) (lf 106114751766673) (lf 106114751766673)) (node (lf 195719848296484) (lf 6789149498030877360148) (lf 195719848296484) (lf 195719848296484)) (lf 3424633)) (node (node (lf 1237015) (lf 1053967664244621352) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1103473178237517846) (lf 1564735) (lf 1564735)) (node (lf 811059) (lf 7969930276531855818784) (lf 811059) (lf 811059)) (lf 918828887084204043)) (node (node (lf 10625612834976808796176) (lf 1035940071326974004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564335815) (lf 5534689829625983565832) (lf 14564335815) (lf 14564335815)) (lf 3293455) (lf 105562176667712))) (node (node (node (lf 2483101701) (lf 85767947091996) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 1035930175722438714) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511405016791359471638) (lf 7453160222693544607756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391829)) (node (node (lf 1433735) (lf 5771788328) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 125351842578518) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711999717) (lf 7969903248337021779988) (lf 16711999717) (lf 16711999717)) (lf 85765531074571)) (node (node (lf 5972877321) (lf 94565516623916) (lf 5972877321) (lf 5972877321)) (node (lf 106115288670369) (lf 1103475378334548006) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007253) (lf 6789194543922755797030) (lf 2007253) (lf 2007253)) (lf 112155286732811)) (node (node (lf 15235080355) (lf 136347495645236) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 6493929528659879837704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3277089) (lf 112157702848523))) (node (node (node (lf 13221798021) (lf 85769423585308) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 8486457142587358347328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1810645) (lf 6789167508031340363788) (lf 1810645) (lf 1810645)) (lf 3514795)) (node (node (lf 14026940557) (lf 102262098051112) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 9150639028225121796196) (lf 3825655849) (lf 3825655849)) (node (lf 1071986469458690250) (lf 7305658333195195957270) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 85771236016156)) (node (node (lf 102814874558611) (lf 1116987273641672748) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 1103490772168654896) (lf 15235342531) (lf 15235342531)) (node (lf 2007261) (lf 7010591503803715354666) (lf 2007261) (lf 2007261)) (lf 136348502523956)) (node (node (lf 125355869642884) (lf 102262098051126) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 6272631650169745866760) (lf 112713566560397) (lf 112713566560397)) (lf 3457325) (lf 125353386082390))) (node (node (node (lf 106507) (lf 954848888949997596) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1116998268758130752) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 7969669061156398088212) (lf 7181492323) (lf 7181492323)) (lf 3162479)) (node (node (lf 12013756563) (lf 1026937269984591912) (lf 12013756563) (lf 12013756563)) (node (lf 2031801) (lf 1103512759717183496) (lf 2031801) (lf 2031801)) (node (lf 13503521126143666798638) (lf 8781623039076013375510) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 9060401192)) (node (node (lf 88521223348365) (lf 918836583665713204) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 1103512763877933126) (lf 14295801989) (lf 14295801989)) (node (lf 3482023) (lf 7969930289725995352120) (lf 3482023) (lf 3482023)) (lf 9060614198)) (node (node (lf 22542605918217) (lf 1026937269984591926) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 7453277314084833198088) (lf 7449731143) (lf 7449731143)) (lf 3522871) (lf 136348770959450)))) (node (node (node (node (lf 1335431) (lf 1117021358502264843) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 864793390553235514) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544182333624451366932) (lf 7231790286609372577804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3195211)) (node (node (lf 7527046280383705464964) (lf 954857684640038952) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 8486529211176512684116) (lf 105564995960976) (lf 105564995960976)) (node (lf 15369543845) (lf 7969741118750436147220) (lf 15369543845) (lf 15369543845)) (lf 3539321)) (node (node (lf 84023517546408279781031942) (lf 126451354222632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 1103478676466827296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2007267) (lf 7453232293481722200100) (lf 2007267) (lf 2007267)) (lf 1035922479140667403)) (node (node (lf 12953329809) (lf 1026937269984591924) (lf 12953329809) (lf 12953329809)) (node (lf 1630345) (lf 6124985639985762959368) (lf 1630345) (lf 1630345)) (lf 3277079) (lf 1035933474257109003))) (node (node (node (lf 4630618117) (lf 85769423487004) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 1026922977138868282) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973401685) (lf 6125012663782550487052) (lf 5973401685) (lf 5973401685)) (lf 3539285)) (node (node (lf 2214731789) (lf 7516618792) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 1117019159478976598) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644882660) (lf 6051252714582900473878) (lf 16644882660) (lf 16644882660)) (lf 918820095219302428)) (node (node (lf 5972959253) (lf 864785693971841068) (lf 5972959253) (lf 5972959253)) (node (lf 106115221553312) (lf 1103490771497566246) (lf 106115221553312) (lf 106115221553312)) (node (lf 8121147447) (lf 7010591501604692099110) (lf 8121147447) (lf 8121147447)) (lf 9060401204)) (node (node (lf 29140078370853) (lf 1117018059967332404) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053954476615417994) (lf 5903651732698609958920) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3227943) (lf 1117004867103031372))) (node (node (node (lf 319495) (lf 85767678771228) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1035933474257289280) (lf 4228259887) (lf 4228259887)) (node (lf 14832803997) (lf 7231952416195958210572) (lf 14832803997) (lf 14832803997)) (lf 3457381)) (node (node (lf 11879587985) (lf 105559156588584) (lf 11879587985) (lf 11879587985)) (node (lf 4362543157) (lf 1117019159479058534) (lf 4362543157) (lf 4362543157)) (node (lf 1071985919098699946) (lf 7969759134248457289750) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94560953106443)) (node (node (lf 102264984453258) (lf 1053936878321745964) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042021443) (lf 1103489673193881656) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577847487) (lf 7453313364872084783152) (lf 16577847487) (lf 16577847487)) (lf 105562176487478)) (node (node (lf 56628540153895) (lf 105558888153142) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 7453223270889304653832) (lf 130305886822541) (lf 130305886822541)) (lf 3211569) (lf 9060614230))) (node (node (node (lf 1155211) (lf 9150539909450900865052) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 1035940071327055948) (lf 16040452263) (lf 16040452263)) (node (lf 15772459235) (lf 6125039689778361270292) (lf 15772459235) (lf 15772459235)) (lf 3342703)) (node (node (lf 3557007381) (lf 6040502312) (lf 3557007381) (lf 3557007381)) (node (lf 34638576050203) (lf 1103483073171226636) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407411994799) (lf 6272640667264605274138) (lf 131407411994799) (lf 131407411994799)) (lf 126452897726504)) (node (node (lf 990879889489084564) (lf 102262098051124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 5460866824533992112136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3211529) (lf 136348770959414)) (node (node (lf 31339370061861) (lf 125351037157430) (lf 31339370061861) (lf 31339370061861)) (node (lf 1513271052884099088) (lf 7969849198544423469064) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3473723) (lf 125351842578443))))))
set_option maxRecDepth 524288 in
private def p23272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388233fc0531b5d16561f785948cfb01dc724467b80a6073a038c05b00e1055603c815483c3017c0f0408f80ee023a109c07b04250e260308388870f01841c3408b80ee022a1dbc07d076d0e160308384871b01841c6438b80c20e2a0f2c05f03c9079e02f81e683c7017c0f1411f80ba047a046c077011919de0328e148cbb1a6434446458d3219122fac6990be9195e34c865c8b231a842c8456d8d4215b2305c6a10ced180e30586028bdf182c2f745db8c16176a2e6c60b0b9916d630585b48b53182c2d446518cae1942323c6570c8d18f632b863c8c4f195c31345b38cae16ca338c6830ce119a634186688c4b1a0c312465f8d06197a2b8c6a70ae119ae353866a8ccb1a9c33246098c1219fa319c6090c65195632a867c8b7719542dd45b78cf616da008c6a30021183e351860e8b731a8c2dc451b8d1e146a345c68d0a351a16345851a8ae31a1428d40118ae200422b6c56d002137ee02f8dfa9b87020c6e14dbb810636ea051c07f0145027e03f809e877f02141df41ed80ce07b20f5c06703d507be03381ee8453020c114422181060882111c0830445363e0418d8e844f020c113442b8a6e10aa092c0650249027603f809c813701fc04d40a180fe0282250c535094110be29b842e885314dc214442d8a6e10b22a9c5330aa536060408d8082b702040ad4159810205620f8c06703e139960bb8e648b9f173c1094ba99752059c5c845c180ca1702735c4e30ab539a611d8e678bd6175e34185d69ccb034c03f809d1b12026a731c4eb04a1385e12f80cb065a0a422e8ce170ba1398627583e09cbf050c679439180d20e42303c6550c0d395603b80c1046600f40454e2580ce395210ace25042936460418d909c0b01140318e049cbb01246d24e5b809236ca6fac0e3017101ce00f801900e5048e0328123002e37d272cc275053d395e28583fc9cab12c40f54e5380f63842728c6130af915ce02d807d0ae6391a6fdc2631bf5187e351861e9c9f020c13780b8877b02141de4e4d80ce09c405c4e4b831e01e407382c11c213926019808e9c8f0fb402d8347070d165602d8386815b16540564dff8c560ff2352cdff015916562ca858100e116662cc80ac8b2316440564225844a078a343c6a50d0e146a703c053021516ae2c085e0853308ac14c459d8b3a16aa348c011015a381c2b846118d221842722c1ad04a51876304861c9c870cc414f4e419bde389a121c04f048638fe0d681ce8b27164c0564e3d8a960bda71dc5810b15084603d82108bf71a942fd4e3980c6011c6fa4dab80c636aa71bc55105f538d606f829e9c6718cc304858e9c6309c414f4e2f8bd6172e34185ca8af315e431e464b8d4a192a34bc6990d2d165e2cb80ac8c6f1a9431b4e2d854e0aca715c2a7060936ae06d8e148b9f173c6d582909c53067419e4e27854e0ac26fcc0d31bf115d606885749c37054c70d412180ca048270dc2a71c3538960568e070ba1388e35085ce9c4306a425381e68b7f1a442df45818d221602708c05d015a384408f4e1b856237b418245f98d4e17e22c4c6a30b11380628d8e010cb1383e35185d08b87067419f45bd80be386a2bac07f008a026a2b9c61d015a15d42cc456f8b7a170c2b785730afa186c7074e1f8b2a02b2707ce0f00e1185e34886169c3b170c32a861a9c3706a40f14e1981160a442c48e178d46177a70ac04700e5384e04280b88b3b1a442ce4e118b3a1a442ca45e38ae6178a707c005070d37e603f81771bf1383613e81e980ce07a2705c3330341380e70185bc9c131a842de46138d42184a703c6a30b2537fe6ff859682bb02040ae4e0581a201ca2e0c0e90241167e2cf867b0b81380e350857c9c031a9c34241d78106075a1e0c085078137fe0f08dfd8ae6170a336c6a50cd908962e180ad0ae6165a0ebc279044907460e8801903ad37ee0d481e08bbb0a4405685dd0d4216426fcc04d01351a06033827d035607a22bbc5770d0137de00d802d039d37d606c807282bf02040af45f78a6e0dbc22e84288af715ec2fb4ded9bda17e26e0c4611b8115e62bc869c9be7024c1f54df182a605aa6f7c6950bcf1a942f345f18d4e17c26f6c6a70bc937ae206841c9bd3047416246898d12146a6f3c5af0c731a6431c46498c921a9c2d64de58a8e15926f1c2750679169e2bc85a69bc315442374ddf889e0c146eec6510cae18026edc6351bb31a9c3244dd7833a11ba6eac44f0a36193434c86889ba718d4320c6a70c81374607f82b29b9f0c4418982ab044537361598dcb8b5e17a634c85e89b93103c2274dc7805200ac2454dc588c2024c0cd81809b8706ec13d82229b83066404981809b7f047421a4dbd8a3e364a6ddc279044136e622e84e706f60f826dbc40b083536d619183109b67018c06d80729b630d4c1dd4daf821600a40ea4dad8b7a36ae35085dc8c33186433d859e9b5306bc0d885309b4f11641f34da581b2368e03180729b4303a40864d9f88b20faa6cec4eb0ab5366e29985470aa5366606f8337053d0eee04283ba9b2f11942ad43d3810a0d341e983ba9b2b13ac2908d9388c2156a6c8c27b0449363e0d982209b1b0ed4264465b8d4a196a6c5c5211b1313ac6c3c4590ab536161da84529b07101c05c4d8181f2056a6bfc411082600ba6bec2a906320c0a0f8c1b304ee07c26bdc40f0899) (q (ReplayFast.packedGroup 6 0x1afc0a987ae829b053417b46b98ace1b5a34ec63d0d3a15320a6c14d0d6706740be46ad876a13122d3c475041e131a162c3b50899053605a802503d23a440a682c50b4e1ab407f87308d5b03fc39986e50e8a054c356811d0e811ab60408cbb03be12ec3a545a78046005408580b5004a07a435c86b30d5a1124363811d08ae1fa425d86cd03aa1b3c0e181df198d0b16011801502160b2474880830102169c35c86bb0d660aa415985e50be21b1c15482c48b4f1bac0a68023002a042c0578da305923a4403f808301021d7439886c5054e0acc2f685b30b4e1cf409784471755169e099873c829b0b242d3814d0eba1cc43b182a7056617b431e8f350ecd1cf60b581530ed51b166368c65066631ca2d3c5a7020203fc39e45a78d66040c362414d829a008c00a810b0f0a1f5436242c58a8a047463682c4829b008c00a810b016a00940f480af1b460b24748808301021bac35d86b30d5a0aa415985e50bda17c431e814d0b4e32045cb811d0d8d3206154812f029231b416285110839169e63f8b9b18ce0b040fd8c85066232020a6c2a905921acc15985ed0b4e008c00a810b015e368c041808103260ccc0a6844b1e6e3ce2375c023002a042c05a802503d202bc6d182c91d223cec39986eb054a0acc2f685a71e7a064c19b8333029a112c79b8c6b03f631ba79bcf37026e0b0464f414d829a2e9c1608b9e9e7b01fc0408c65023a1e1a79dc023002a042c3ea4c6598ca30340b28c668fab3a4416480b5004a07a43ea4f3998da31ca79bcba7026e32b23eac2a90106020479c82b30bca3cdc636811d05821f540a98c7a98db31b417f8c649e7302043a2874102a604746324f37855217c42fc830502a61f546f4c5451bd13cd6205843f0839374e2a2811d087e040421a8dd308393cce23a820f076a132a798c41d1e5f0acc70cc5ef0c7d05f603f8023002a020470c817c9e5b15640c04f2b881e3612794c07f002a020c012855b1d5e0952793c65f09213c960e08ee49e4711d42494f21816a02bc14e478b85b21ab20ddc5670f1506e60dc81bb0a610fd61fa8347094e0e3278fc4a707153c760fb81a5038d3c6e06a8241013d3c6606f80b89e2f09bc14e4f1584de08fc789c1ad04413c46139833506510c0618086869e1f0f1c1e28c1e9e1b15a4785c56b15c13c262b58ad09e0f0bc42a94f058ad6279a781cc27026e3032780c4df09c60eea5dac12d17693bfe5db8ba3025a2fe277ec0e101a63092759c3ef1d660e2a77dc053022105560c680e702a93be671d808a9def020c13c80b89deb138c26c4ef381ee057a04ac29709d6025412945d184b60a442e882109de3096c0d3822d04253bbe07881209ddb0c3413c83289dd70c346dd42a18496035404f429b854202cc14d4ee988c202640c24ee7867e3a0c2374ee588e6124a771c6650cb13b8632d84929dbf115c2ad411588ae10a2087c115002e043a40ac4910cae19ba407c0d7013d202e2f782b08ff718dc32d84910a2a106a3f4c375085d1f1e1bd84a08f6737b4716479f88fe135a3b8c19d06751c7e326863908391c061b883ea8c1f183c31643098e02203c2b583090f3d1c0640787e90c9e19c4312807d00ee13bc76e880b1dbe1ecc1e8870108ae1f1c1b087fb097a1dc2380c7e90c9e19c42778edd1016203c40a870109ca1c7a76fc80f08b2138c40a47018fd2193c2eb807700f608e414487009dbb01f403d84c89db7066c05c47e99daa1fa240ac5671cea205276cc10502dd3b5e2ed823a9dab01e403e84509da7087426c4ed1843a0c3a767c6250c9d3b3615383068fb706b4111478980fa01ec76443098612151c3b8c56710290c2603c807d00f6159418b83230fd21f6c3b88789081e0aa41848ecb9bba1152764c47509953b1e20684529d8b017c30d86171bfa387c00481e29d8701fc06980b89d830abc75fc017039d37062308dc1017201fc0c04ebd80a2027275dc3bd07820d346cf4eb980a6075275bc5890c293ad61c38eb39ca201c2758c0e101713abe29a81d49d5b121426b4eab84be0cb42cb860706393aa622d8184808b011404e4ea784ea1412752c081017200740ad4ea3818600fc1e5808e9cfb138473e46a580f2017c134818f0d493a86071829c9d3f117472fc5370ab531d663a81291cbd31d663a8137196d3a7603f818286af117c2ad435586ae0d54298421580f6099417f82149c07380c0f143db84960f6a74dc65d0c9a113274cc40d08993a5e13a85649d2b038c14f4e9384e60a72748c02302413a3e014810a9d1b138c26e4e8b84ea0a72744c3351d0b037c7424e4384e6390a743c335053d3a16139829e9d0709cc6fa4e81890a137273fc343070939f623f84dc9cf70a9c1814e798796023273bc5910b3215f430e8071000a0e1273ac5330ab537fe2c88dfe9ce700dc0384e718ae21792737c343070d0f6e1ed809e8af715ec28d4e6d81ae0f6404f4e6589ca094a2e7c07b045a069c2e743518b0201c20bcc1790ab50d3e1a8834f0a61395e1ef855a9c9717c42f24e49849a156a710c0471b45387612e81f31c293866088845f03013856060803d04661a626d7c0491b451a9e6fe858300e11a8e0268e648d4338741c345cf84b6173a34cc0771c31089602f82248d1f033c72b457387e615ca2b7c0610add1a3606483fa8d1309a4725468380c2) (ReplayFast.packedGroup 6 0x1dc03d83d1079e0d8428587471b1a13843a747138e6e139c27187470f121d3a371c2c9067d08de3aa86e30ace1d647c0874f09ca138411b87130e8e17540e086571dca12ec1844f819f0219d42ed8f871f0a0c227c3cf810ce6194433786570ace1d6403c807d00ee01ec23b82390e2613a427587470e6e12441ae83610e76112c08a840908a61d0a7c2c56709761d627c0c5671f021d6211bc07700f6139427087130e8e070411b4f83864615927c0c07d0ece1e2418484b70e8d3dfe13881ee9efb0704104c2091dca3dee32d85c89ef300a400b81d49eef06ac0f64f019e0213627bac0c70add0e261a183889d6b035c050456f9d6a15ba43cc1a910f13dce02981129ee3115c2154145828a2e5a7b7c0db053d3d660d2826903c1011606880449a3b011c6d0485182e63602243cd1d03f63d621dcc4e3090e0ee426b48479ede214442181c3108d21460df81c110a13dbe4148839038a20aa7b6c21d04a13dae120805101353da65d5813518ed183e1e580c307de0d0c3078e7f0c2e18bc1fd460f879600fc061843f06ca183c1fd4f6780f2039c0c6869098b3129c62c4f65827633127b1c13f175d3d862308184998f08046634f5f881a106a7a6c1a51e993d766fe81e29eb710542984f5983ee34aa05fc169017e02327abc52b0859023e119808e9caf04bc60843dd87ba395a7aac63f0bde0ae27a9c7d50a993d460d482249e9f1bac24b45bd84c616f22efc5b90bbd3d360f98c809e872ec47a18be09e9704cc5d94f4989fa1592603c0b701620a7a5c9cc0707922e4a5dfc53509ce364a5ccc54d0ae21a4a5c2c4eb01320faa5c1c6bf17362dfc0b28b988d7f1afc5c28167177d1afe0b481631705107e2a2840b0d7e107a75ac00f00063ad2641c47309211f16032806319051bce3e286f29e8f13a42ad4f4580ce019409b814919813d0e0998bca9a771ddc0ef880c9a7310c46634d218f2e0a3c3ef4d1d9a3a080469c4beb80ce018c5f58d21040234ea7a0ce7105613cfe0e186ba981707cc0fb8bf88d771aec7724c0580d2018c60584a718093cf66678be1025e343279dcb9d025a2ec279cc1fb0286323279bcbb7025a2e8a748c06700ca018c5f68e8199b604bc6894e0380ce01940318e031766050c6354e0380ce018c09b812d173d374e033806500c6374a6eac2a5038611cc77285431c01374e5ea8dd1826e331a3e2c7c503be1d82681c4bd03a91d963ec876503be1bda641c1471906340c5d2813182622e5a681c06500c604f4661c1271771320e032814700c62ebc5cd812b17a1051e6418147025e04ec6384c839986320c09a8c66998704a40a08cc299ff079c2cf811e99d70c8c19e4cbd820638b42f6863d1e6932ee70c8e2c992307ec0fb8d28990b321416782d70dc1321637382e30e5d320612e82248adf15bc0f14c6d834a316613581e298af117c21440ab870e02ac0f1435187f60d443174c45890a137a621c34d077530e60c680e7023d30d61ad8530985702c4057834d00aa00ba43cc26303cd0ba617482df118120860c08ea9102b03ac0af48119b1a202e338864e8fe319ac2f247d58a7a14fc2b38a048e7317bc34f854c8d831b0407f810310f11b064288101133d1abe39c86af02061b0239cc10101fe1ce23e6cc91192610c463447b980ce07ac01280b88f5f0aa40a98dd48f2319240b6478b889217da3c3c5170569144e23a84908a2314442898f308f0b15643bcc18102fe013404f476b88ea2054262476789e211dc262476380a2028a3aec08501063a0216cc14d0d7202d401281e9029a021404184bf1cfa14143ae87790e162044413881b05b2077c69a8d450986352a3aec0b5004a07a42b388170efe1c44410875b03be13c41668d4a8e7b11d424986bb9016198a26dc4db0d7606ee0dd87908e5b380c03846bb89b61aea35fc6350c8210d235dc75d0d661aec3c386bf088e1e1436ec40b1ba51afe0a68d9a89b71afc26d46c582023cd226dc6b30d8a136c0a68e910e5a1b7439e87f70e5a1acc36e80b50106009404081530e8a20841078d03197a0af40f48cfe8e8b021403f84e30802369a39ece91016a021403f8083004a02043df80890e7a083c41087f702a61d140f5874b890a13f426f473d80fe020c0408c4102a61fda393c3170ac91be607e841c8de31bc461c83c518691bc61e383c919d51b5e01281e88d8b136c3bf86bf829a1ae62a3844b0aa5136e26d85670ef1136e0a6872709b61acc35c85371dbe159c03f80810fe2054c35f820f1036138c3dc80890dae310a35fc5670106020437844db8e4e1acc35f86b9029a3a4426d85670106020436287f11036054c10786f19a061b5e16c870a89b7159c05a808500fe009c041802501021ee43f8808902a631043a2820f03d6206c27e84851e02136a365c40108dd1b16042807f09c61cf235fc14d0e4e1acc042808308b21b5c10786c50d961afc1da878b1ab11b16107808301021be43628d0305b21bc237cc08500fe020c0448c5918ae0ed416c86f88daf1c9c35984590dad1d166218c2b057a30fa36bc08500fe009c00a80830102159c36b881b0f9a1fc43dc8e7d02a602241bf880106c231121f3c46107cd1c9e2b387268e7b10041f34733888a10a2398c4930dd7197c2f546e5854a3742367c2a505651b3663e816518251b1e221854c8d8b))) (q (ReplayFast.packedGroup 6 0x947d84fd599ca2ff40948caa9d670b9c16f8eb29fa711dc27884c69fa314fc29e896c9f9f020404183129f9b0474679415782ae3ec27e5c2ab055a00ba74ec0811d39373e1898311010614a46e74fc986460cea759ceb313d53f1e1e083e89f8b09bc1114dcf8646373c1898fc384f6159222ac30f08aa14c27e0c19906793efe0df82b09f7b10242144fbb8bce190a322c6450c993ee6026809a9f6f02246e64fb592ae29ac7c08a0c9f6700ac00d810a9f630c54188827904450b9616882e511993ebe0e288a29f5b14b41874dcd854a03fc1678dcd02dd3eae07e86ce9f531cc415c4fa780ae014c2164f7b9ef6081a7d2c1c511ef06fc47b4f2f9e5e3c8a7d1c40b156137ce2308df29f43040c20e4f9f859a0ac27cec3610ff53e6e1b08f6d9eda18ec20d4f998052088a7cbc0d301353cbe3758f849d93083476444239e5e108a76aced50cc13e561b085129f270d842484f918bd6197c7724f8f854a39c43c44f8d854a150c2b84f8b854a0ac27c4c4750e613e1e79787469f0b0a9416582b09f030a9416581c505613db632f85129ed70a9416882b0986b0d6461a4f35809e027278fc2c31c961b3a78ec51908413b5e06b809c9dab18f42114eb3859a238a73cc65709211d3e082874e9bdb0d846db46498c923b1a6edcddd060d370e4e485691315363e015801b022135f600d81d49a5b386420d4c918ad229ca623c4030171008601083c086b70d6c1e04c4188b239d25fbcded1cf52f7e2108b858c7a198240cc27b103121462a484b4903308a401683c08ffb1a542f3863705661fae28c841c8e4b150c39247e788ea1cea3dec40d1d8e376c20d47b7819e37fa3dac5e90c9919263248ed88f6314742ad47a1803e02dc114479f852e095a3cdcecd1bda389a265c65d0cde132a3c9c37109411e2616586ce8f030b44367474f8bde1b3a39bc1cd09411cce44c810515551c9632e866e8e4317ec6be471d9eaa108a38dc2f706751c661cc84b5097d1c5e0d681d486a303241a8471588b6208210ac18f04291a6606086988e270324759470987e21a3a2b9c0c90ae5023e2728f6c807b00f404742ed83fa3242174c2ed05d11bf601b8f1c8da30fdc78f4683818639e233ec2670d0519ae22b8732836b06d40f640bf81aa3daa01dc03b017d18a62308b848ba709d46cc43db81ae0f6a268c0bd0cf91326270879e88ab13446e143d184ee363a11dc5270ac908de26483d109c21ffc11b807700fa01ec2728725038a08ec2e98dd900f21152313c4a70add188e03c807b1d9913261e88819046e0f44264450d84f602e2266c4cd17be07ec69644cd83e607dc5fb44c9899201e403e8725099a193c22a44cd80ee01ec2eb823b037e1c22264c07900fa13a43ff87890ce6194422ac4510fdd0f4611b83d108aa01e403e86fd099211443f544c988aa19ac2ac807900fa01dc32786530c4a16d41e783f9099211bc0c9819d0da10f4627084e5046e1bf4335855900f201f403b807b0c52114432785d70c4a0f441e784cd0c4e0fe4286819d047211bc31187188c531384272823700ee01ec38986290bb61f9c377871a8e27138411b86fd0cd6156403e807707a20f3c1fc84cd0c4e067423786230f85189e2ac82370cd61bf4270807700fa0f441e783f9099a13941e1810f0e2611bc0cf80a10c4e1b041b080ff0d851c4e311844b0ace1f42266c07d00ee19ac1e783f907a20d74272855900f201ec222846f085e04546fc8851188e133462046fd8ad6115403c807d0f42139427086fd0ba6376422887988dfb01dc03d87150dde1e6a264c4550991188e1b086228da305b436846ef838a08ea313c07d00ee01ec60b84cd1845132622584c88c47112c2b388048993159c40f44b7888a11ba22ac66b08aa01e403e807700f6189c3c484c90ece132c1848515096e141c1e786230fce376422944b789d212dc3a746df835607a2313c66b00fa01dc3398627079e0fe41e8835d0ad6159c33a85b508aa156403c86df0dde20143d583610fa21114217846f01fa06740b786da8ddf01f403b86730c4e0f3c1fc856b0ca219d42da8079089611bc0c9816d08a21b240ce87988dbf13a425e872a88ab01f403b807b0dbe132433a86730bb6189c22a82388dbf01dc03d86df0a1208e236fc07d00ee17643138507079d19ae03c807d00ee01ec33584e109d2139c3da87b70e2e1b7c2648767099613bc18485170a92159428482390ba617e4183856b0e6e1e4a36fc07700f619d42ed823905121bba335c6df00ee01ec3d884eb09c61c743ff87fd0cd608e414486fc8cd701e403e807b0ba6376433584cb0a2a114c3f346df80ee01ec36f87130f6e138c40c87250f12071476b86748e2713ac3db46df8e261b7c27287208e2701dc03d81c50476174c33587890e2611cc184856709761e02389c07b00ee071411d87130ba91e0640f84e30f791b7e38b84e30dbd1d3e2b3872a8e8f040c79a473b8386124a390c4eb0f6a1e2423a866f0cae124c0e186ee8dbf1c843c484750cde195c24981c30dbd1cde19187808e27195c24944558a1a0f3a11bc4550e6e01f403b87130c9e18941e782370a1a1d52389ced50e8511563a187130e76111403c807d09ce138c2fb87470e9e10243c486730ca21152389c07900fa3b1c32786710e2601e403e8ec70c9e19c43128755046e) (q (ReplayFast.packedGroup 6 0x2cc3ba87731bca404c81389e69bcf115c22d89f910c210fc0ca8de6943328648038a19204a12ec7828ea70a0a0a042b5833d13cd3c163ba87731432408c6f2840720263c12819c5490a061592818c40f02a6113a817c1051c59409650c9007141211a481281930eea1dcc2a982c9204e279c0cf819d066602e4430897101fe40b44ea8dcb9be2372c716502d8aca09ec7e18313205703dc0ad5029833e404a813c56b143140962a390239436159c50c4de7881a040420e8de71be14086809901f8aca0cec19c901584ea3c62809c3250171402e1928565201309d471450078ace286a7eac1411fa91e7e048879ea00b13641e884b49fff3ffc14e500180fe02141f44ea9833a3aa27ebc185030203ac77d48b180aa0442174c2e91161355645c83b51165330e107823497a3051c5e88cc3174934a617d8d289a4f0dec1f5436d86da10442164c5d82be060262dc0851fad31466288d5518ba08c46984c5198a208b41198c5a98a331441178d269fff09bc13a84d89fd7083c1814683807e1a0a7f3c1ad044d3da616b82e312e905067b4814102562ef275fc0291d7d3f5e1a6802e9f6b3d946438bab025e31da7b2cbd31eca2ef25e9c12702522f4a7d1c27904513e8626182129cdb0d641dd4bff84fa07aa458c2e705de22c25edd0171f462a72528cbff19590bb65288bdb05da346a6bac1bf040d35c60df8e2681eb03d42984bf380a239b2528ca5117e535ae13f81ea9a0f35dc6ba8d491ad635c45fe8d791a0e09ac253818f0ae5294610081f317cd1b2e3658a5097ff339c0948bfe97e734dc1768bf29f030abc2984f5f88b639d2076c0ed01de14c27a7c4e50ab51c0623087008e2b3b6c05c80910e293d06175900a9e3714d478342eb85ce0baa190c32101713c1e2728eb388b6156a528cf0714b51b2e2218a5082af055c759845b087606743654a518882294275dcebb1b4d3c2e555843f15893c1e21f8a629d67055c783843b1d663c22696c0231a593c2622184410ad22942783c1571e1210ec7598f069e13055c21d8fea9e0f406421f8ac50ad6298a345cf4f0561055e0ab853708b63fb434581571d67116c1b784010bee10bc208845b08de05dc1e083e29923159c6484e9d8ace271a6e2c95d038a27126e1c1c5038622aa6dfcedb08dd1a2e222815782ae1a2c2a5871b833a0c8c38d4ce5881a102c5574a85881623fa539c11d19c9252e34a854c8d17055c34585690faa263452c8a6914e624fc0e2840d08ea401c4f4468b8ace055a323c5690ace24fa21ac5670ad229620abc157150a0a8c6e186470d16067422d8dcf06460cec164894b158610d4567494b82a211d44a59017089e193431c8fa09297255c5588a0d038a102c2a28f408d170a8c54c894b155227f40e284750a8a06741918a9d0676405c8024647934e27244d8897508ea102c2a2868b0c8e36fa6e1c2a30c8a40746e184751b8a405c7598fe71d6617942b881030a213716558840b1f69370e54c894b155227f452d8a9d081e4022542c45b1cea2a142764d2d802a044474e4a858a522a140ce832306760cf422d8de504ea0a742028de0950b112c78346f992c607144e546459e1629d2321c7a90ad6208a21aca1b083f102c2a2811d0c8a10d40a8864302fe18dc37c431588961b2a0abc1571fae116c18a819d1b9e0c8c19e830f04de088c00c801f005a10546e2841f1e3604440c2441f82a2067405c83c10126404c7b0835d01fa107c80b844f0c9a18e47af8a990c8a27f220fca9d1562107c506441b8a8e106c3dec56b131d106e2a389ca862b0c54784841b202e2a146e187bd12c229d45478a1b06c234b47c047bd88ea1ef4527894515023ffc4f94dc39532252c5548a5b08ea3ffc4fe4a85862a3c2420d901913361ef46e1441b959e2a744ab8ab1150a11d42058361083618ec32f84950382244a784c45b09da39d218ad0151e12405c80e83150ad64002804c4751ffd40065708963158a402450e847520013ffe2a28fff1f010c567849017203a29d45318475062a05444f58ffd0c9a113a80ec98f203715ac4e5501994b615ac5554f099e1229aa7daca0d20023ed280ac44b1fd53716299854720290c561888fb1062a371400f8ef6a02f10342078a98a02b11542b24fc3864e3f0c187501388b6311c1f180930171202e4058d8485cb0b9416d896ea02313144058450a01f0bdc19c4fbd86ba3ef2806c519089d402e75982e9131d40264e58f811439401e15282d11e8140161648f40898f083427784c68c8b151432250039c3210827f0cfe10bc9191608e86449f833f0405c4f2f854a0b3c7c34ecf83863cba1e6cecf07993eee1598fbb0869055e0148156a00315147ffc2a51ce1107e08e841e9f5f070c7d74ffd854a151432e4ffb82a205fa7fcc12919c13fde0e2873c9efb077c7be45a58bce16927fac4770a8613c47f9c1df095119166e4864508693fc640584c49fdf00b420a4b8588422e142894fed89da156a764c1c51f151ef61da83611ebe1ef431d81510ce23b2418a4feb8a8e3c1a7f4cb85092d3cc6152840d1e613f9e08182b29fcb03d40904fe38a9215927f0cdd9089d3e7e15281bf1f3d3e1e0818f869b9f0c8c6e74fdf835a3f12306c56d0c1a0d9a7eec1bf1249259e2068d8485d70b6c45682eb12cd3f6e14482349fb33f2c1874fd78102) (ReplayFast.packedGroup 6 0xea460f83f71ea20ebc6138e7f0c3637f472d8c13070209c46cc813918350e061c08c150d4209ac25381a503ea079c60d82c1066e3a1460e43fd81b2368c06c83a9183e3d441fb8063003601246098c6d182a0eb473f8c250c2a185c28580cf1c1e18bc1fe83c3196a0efc80384c11de2305a636c1f30b3a129c30d8dfd18d93d461d78c27086237fe0918c0c98cf03240384679845a07cc1494631801630540d586790c2e13dc25181ec89ef391c27b8c228c1701ec7a843ff83e607ec6098b7f068f002c1d68c24801709ac25383f7019e142c3968b7f1cba30441ff862f0c62185c32a838709ea0d041a3800b0982308c30583be8e5b033c13581fb0c4d1a3e32a863080030004004872c8c17064c0c48187181a303c7b080f089ef0fbc27b86790c16185c31583870d1e0d0c1e18c43183d13de130850b07de13e2005c00b04c2142c06783ef00c216646ff860909ee0f0c1a38c23068213041df47b39dde303a2cec4a706860fdc1c641c7834e08b40e382110f6638aa0aacc390b3a0552619c09103092ed609b81430292319a5d0cbb5174108c68508231045a30ca850cc2d045e332a422ca5b10de04144c74843a14221140818842a14303fc080892aa13f103c6b84cb19e1e32c265ad09f196a0f24612509f87960f14611509d95da0f5c578509b8a6a06ac0ea43ff87de0ffa84cc05706fd40de29982fb1e822bfa1ebc0510a6a14dc1eb4e33878a38cc261861f8c5a187c1db411380aa044a1ebc34d07ad38ce1e2903697a314cc1798f4116cd21ee29982fb1e822c32429ce3307f91c7e29982fb1e822baa35fc87b0206214a0a3c40d0e3e1132098c1430d7d04ae0a38bd102622e6c0958bae8d5b11dc3565097881610f420e4ff189ce11741bd90008fd3115c22287e89ccf005401281d48f4f15a42b387a69ae30ed47f8844c99f308c41178c8c8ebb13943ae4c7989d6364a622c08501063112625c0330d3131262078f8c97af01fc0418bd704a51b363668c7882cf312467c816718f92f5e03f80150106009427481d5049d2e366b88e6719852e2e0b38c4a970f2e2c5eb8b87045a2e325ebc22f04622f62413c0b509b60ca23d6c7ad0ad6209a5c5cb8b17ae08cc5f742af805a00ac1575095881e0ed47fe866f09893d5e22e837b1eae1f1a3d0c25504ae1e8472747378106021473e437d89d20df439b408f843a023c849c2552123035404e508f8906072c3e3508d8a6a3d1a844d089134d422e2b3898ca1130d844cd50878192031c5ac41e5834a07dc0f250858a2e0ac27d2cfa50a6a14dc842889e9f4b14d429b8fa4a10b070c4a3508396ca183c5b050818a660bdc5754fc193ce3f0283fc4731c0338042484f5d8c36069412e8f5ca0fb296c2b38a5896bb09ac12e8b5ca0f7069483cc25d03c50f5e1eb837ea0ef11cc7c642f58a660bd47a08b5e883321fc08188588083010420c5011876a404283ac2a7041e0c1a839c4e5090a13627f9c5431fe538be7178d74a0e319942f243578a6e0d5a837c1c3059a0a9439e435986b20f02836c0ed005d41ae19183388e4f13bc3935069809a028a833c45d06f610a2832c1df05520b0a2efc0c704b6069c01b822d04020a442ef81c6a0c7116c0ad50618ab2094a82fc05508510b1620782c4a0bb0874189902ba0560c3a61fc16902c630fa82dcabf087e2a92313c3f70c4d416605e8070a0af09ec114505588ba10ba63dcc1518f6059463f46a1983e305461083f7034a0d0c3505053923623040e288aaa0a306fc0e089be926b159c48c4929925225bc0df89349253070c0e089288daf1b5c05c442783f6336a1d3c19308ae0e9c21384b6a09f413c0a4812f19c1413e8288bb69e0b413c0a48f04a0a304cc5fc504f97c204cc5d844b7874211ba1d3c3a70326115c25b813f088a414c23744b788ae064c25b83a720a204bc233904f029231da828c467209e4142829d04f1f6941465d58b9782662e5a827c45708ce10ac20981209c4b06cc71245ab8b560a4272fc4571cbd41361a383f3070d0c162228f70827b0aa41824131827a064c0a3813117a117460d3822d0ba1412e431856710c9412603d825b045a17721d3c19308ae0e9a823c3a308dd0e9e1d183a708dd41160d9827703d1410e0238110a0830d4c1c8503f8016003c1124f3989c23ce281ec27f03dd260e4c189db05c225a24c1c2d505a2260a81dc1050d9d40e615282d11f0d40de1f683fca06b138c73a4c5b80ae316a6eecddd089d3dd612e8f74a04f13ac14d40ad80b602b2812c391005a07b2811c3ef086239fa803c08304ee02e27d6c3f3068e0e12078c0f102b510661a1841906c93ce623f84d89e0b04bc6674ed3818e01c2755c48513f1379e26983be9a2f02dc272850494330a9c2b84a098d2a18dc6db4a0393f208747d649f989ca3b4a351c5550d450c5622c83149033134c40c47c789ce1f1a01ec0c100790aae155830e93df062c75543e583ee3ce21f1c3e50ab20f8a350c4a70d4231624f3c297052a02e23bac7391c591dce8118de70896286481287750ee611bc22b845b08b228244fc886113de280c05c840f087e040420e86350c7e37642da844f089a05440a989d51e0a279c0ca8d17078e05c2782c323067a0a5c6e74de78a8e28648128a0914063c142b18275089611bc22d902d13aa0cf46f389e69e0b)))) (q (q (ReplayFast.packedGroup 6 0xf4c60f40db8022033c60a800d1842049460680e5014a30e467f8c25183242b413a826f023e30a460b85a1094e36b2036c011019e30540928c0d0c3e0394140827b183a305c0c882c11ca500460068c21024a30342188c2709f600346108125181a10c46138011031242ca008c0cf182a00346108011183a01b413982790502306460b8c2900f606a425383ff190101b6036838d03d230a2036c125181a033c60a806d057a306c0088c1d001a30842188c27001e303c02e861f0b26383c0ee81e703b6036c60c83311dda0ca460b82fd042208ac14d40db83f6036a0f3c0cf182a003c6078125181a017430f80290c16089460b81a5061a3bac7768c131e2a08ac19585dd183107762538e8480db004460e831f1d0900460068c21024a30342188c27019e305402e861f05820c7c614838d1c3e164c2c085bf03ce0e0c008839d01b500460678c15024a303402e80e503ba004403680da83cf0494606861f00ba387c2df8617019e305400681e718410c7e0678c15001a30840928c0d00ba187c25381e91c3e185c2df81e683d3003461080cf182a129c277802b00f601f41848c1718460f0426a8850819f00346108125181a0c7c60880cf086211a461340cf9c22049460681e904e2306467f827d183a0644067431f83d2384413b8c1700f6187c1388c1919fe0494606805d04fa30740c885970c0e0cb40678191023a0c7a1c6c02b00f601f460b8c2309a60f021a3cec5207e0e32007c00f068d036e1d78b7e801f003c6148125181a0074011827501b50d1e0928c0d095a30541a382c10b3d0d1e60c83470b3f30740078e84868f0d1c67f84ad182a0494606818d00f20034610805d0c3e167c2cb86890c0e10c46138469063e0cb4608459f801a30840928c0d003a008c1f780b9184a037477e90aa868f33fc0078c29095a30540928c0d001a3084015828104f6307460b82c113de0fcc61185010781003e2568c15024a30340c68079001a308430f84a707ee003c2cf8c1919fe0d1c7a68b7f058242c460e459f801e003461084ad182a129c0928c0d04de09cc60b8c1d0b3e0b042188f4d184e13ee61c84671849003e6fd800d18420fdc2568c15094e0494606818d00f2017430f85970b3237f430e8f4d09f630641ff8c59001e04741c644fb824a30342568c151e9a0af460d82c1183a003461083f7031a187c03c805d0b3218742cb8655094e00ac19884fb09823dbc5bf8e95184a0f047238c229e9b003461083f7024a30340c6861f00f201742cc861d0b2e37f42568c15094e079e0f3800f070d12b62568e11805207b2256c4a3096212b47a649ef801a30840928c0d00f20634072861f1c2210c4613805d05fe27bc859c46918213d360068c2118520fdc0928c0d031a01e402e861f00563d3460c8cff208a165c60b86551e020f041338c22a16309cc13c8c19182e33fc0fd860aa15f0fc42578c28a15b0494606801d00463a0c0718c1d1c9a0b0460a439d873a01c27b3c1fb21420e7600181e0801b0494606800d16fe0e6c781400d80e60e7400640db8172036c7b350ab9cae2dfa7a6c27103d10d1e67f84a71e9a0d1c6095007873230827d6c5631839133e267855d0a6137ee00e8023017602e230fc61f04b207a601481e88c33047c30c8fac8c3f30541348c1d04d63a121a2c3f107f2308c65a900709860d1430f46a5805a0e4215dc3f104da387a02fc05f035230e40fe82bb0d4a37ec60785bf04ca06447778c0ca1533074853c191214b049460650a382923042850c1fb1da5401e61c83f9184632d41f683fa9f4309d405c4f0f887637fe0928f0284cf130c27d421584ce3e820c3c4a3030e3dfc60a4187830e2dfc25183ef187201842538c2904ea14142b184c1183a174c72780b9182e02040d48215181d174e0328c0d026a306c2e98e56830f01cc60881871c9a036c60a8275094e30a26d6cdfd10f130e606480cd187133fe06580c7187330440398b7e8f6712cc0f5467982661eca1dbc1e918290e5e1cb8c248717411403d8c16870308fc14e412387da0d141db4073873e30841c08c2900e630642e98c1b075e309c0918139181901ce0398dfe819f128c13b8c1700ba099430b84b307163082006cf0f1821001e0c8805d0582001c70f8e110b7e00340f34007800e002467f400b8a16033c12c827d04f2305460b800b07fe304c2de8dad0cf1167e12c827104e6305460e81a90582079c2cf8c388f6f142c3db40f581e603d27b3cb7f1ea3037c72b468f825e071a27ac68f09e93c3e0998c26830f021461183ad184a0e7c0c38c2081b7018c06d80b89d0f062c12f859084cb01ec1328e1e9b330fbc1f683f11842308c61484af2081061e6cc818718313a162b18c289b330ea47878c1f01b603341f683af1b46309c00b83fb0c5e185c81181c68f670ebc61341879b3206240c387b29b333894030807d07da03342c8862b019a0fb46cc83fa9c4b096412d825d04c2305c60a8e25185136661d48f0e8f671ecc6064c6d81b23bf45bf82010d4300dc63343fd81be3a1a0e3c121181901ce0398c1504ba01841d783a9184e307c1a18139183639746d28c1300620eb40d281f3184a0fbc06790231ece185430d8c0f1c1e16e46fe81e1058230740e383331dda305a039c3811852036413f84b100e607aa1c0c123181a0e041fe8c188703) (q (ReplayFast.packedGroup 6 0x3c5a000c1db181a01cc5bf8e570006000406f8e251831000e0018d9903b9000e0ed8c0d00e62dfc0978c11000604d460d83331c6e3c0a001c1db181a00040398b7f0006000405d807316fe016c0ed8c0d183a06440048e1f0b7e16442be8007182a0b047b3400783b6303460e819100e62dfc02d8001017600242c8857d0166001c3478c110dbe00346094009983a076c6068001016602c4003807b00fa002460b8c2300ba304c0d68c5b183e017c008857d1c1202a436f8c1481530b040f0405f800202cc0398b7f03f60eda008c00100e62dfc003806d1dfa004202ec1db181a30740398b7f04020e2c60a82c10dd10036636800080073d4460c4001800201cc5bf81db181a062460884691e05000602e8c250002000c610806900be003460a825d00e62dfc0fd8cff000e02a460b80cf183e00e403680ad0afa002470481e11dee09aa067c003072a3082054c00100be003460a825d00e62dfc67f805b00f6387c0398b7f00be003460a81fb00ba30942c0806d183e000c61083931bfd01b601c8c6680bb000c803400180e62dfc0ed8f03000630841c98c1f072e01cc5bf80390152000c610805f001a30540fd83ed18ce308c2be80012081000e0ee805f001a305412e807316fe07ec67f872d07de30a402e8c17010609ec05c8065181a036c354805b1c3e02b473b85bf000604740f0405d801a30540398b7f00be1cb46148fad001a30540d4807b07de01cc5bf805f04ba07ec67f805b000e429c70f85bf038e0782006c07316fe017c67f806d04b209fc6148277182e09f460e8187182606ac0068c2500ba30840f380ce80bb01cc5bf84b300b9033e60f807316fe017c67f806d04b209fc6148277182e09f460e81871826003461283431eee01cc5bf805b000e128c2ca81210c2e033c606418780f6016c01b8201045a069c038857d0b06388c2f18ef10422061c148831b09e616420f3c057093e0752036c06d03bb0034612406d80be01cc5bf806d18420fbc3dc84a3096230a4130850b03ba079c1008c130c6213e20f3ccff00e62dfc6338031000a00e401b8595183e304c30d849f0356178c0e9822b052507760398b7f0afa184c27b418784b6077202fcc19030e017c60a827100db12cc036405f83ce309460c818700d2017c1f883ed1852308c13a8e1280bf01cc5bf826503fa306c60c818700d2017c61482751cb202e40a683311f9d017e60c805f042a305c13181e7184a30e40398b7f00b609a403d8e1f0b7e21e40c38069000e099c6118085017209cc135c1c71839099e60c805f042a305c13181e7184a30e40398b7f00b609a403d85990c12099a134c07316fe09940fe8c1b1832390c854421580e62dfc13281f7042a304a132cc19030e01a472781e7184a30640c3806900be305c2de85bf04d202e460b80850e0609946114269982e01ec61c807316fe016c13a82731852307485482ba84cb12ac25784df1852130c3824215844a30620f3cc190732061e0068c2100be30940f38c23042a305c0418e4f1c9a305415e8065181a01cc5bf81870ae609a460e8331066a1f120c3c1890322061a10acc2100be309410a8265182a09ac852426580ce09c436b421583ce308c6108c25042a38c460a421580be01cc5bf8e470c2a383c0d482630ae6396461490a9042a09cc14c41e7984230941f7807316fe30e402d8007010a393460a81e7057a305c14f8e5904e630a460e90a904ca16fc33e81c78582071a0f3c0851c9a3054610807316fe079c61482750ba602e2135c3ef00e62dfc61c805b04c615bc0fe8c1b0662307485482c104ca16fc43c41e780e62dfc003826b03ce07f460d833700210896137838083cf01cc5bf8c390c4d061e0f38c1c80bf089460a805f1cb230a4253818718410af6137829e830f017c72c8c2907320e5460f80691c9e305c2519041068a309202fc225182a061c745829d185209cc13784a71842305c60e807316fe0e641cd8c25184e0fc402f814918360cdc608418789460a540c38c2100d202e40138390830f00340c38c24839307dc0d2803718ce07242dd8582844b128c7bf41e583ca07a601b86a683cf0cd460841dd845a0a4a039c0731822076c33c8c0c83b7001c09040f787de39ba036c6a50f650176036827100ba1ee2036cc1900da0e42067cc3904fa09dc13f8c1d182e30a40c8807b057501b661c802d06820d2c1a98c1f18460fb40f88d6b182e30a42858e3280bb001c06f80118d1e3042000c1fb04ba33fc02d84a3000242bc2c8400f88fe1282006c00d0756309a006c3ad16fe428c1d58c2700e63c3c5bf400b81c63e82003caf900560034610800f181e03dc07c800707ee0fcc6148c23099e0f02003c00700da3042003c00d1842001c61480cf00e62dfc0928c0d0c3e0174008800b1bf60e3473b80db83223eb2067c0071852033c60a801d004601b46088073202a2dfc0fd8c1880db0494606812f0cf22dfa003c125181a005c0368c19000e30440978db316fd001e005806d183200440928c0d019e30546fd861f001a3084253800707fa3072036c00d1842033c60a84a7001637ec0088125181a187c00e802307fe0d1c0c48c1100e63ac45bf872d1849002e00880cf182a00346108125181a187c06d806d1852129c0038c1d04e609e460c8c1707fe002c2de8c250b8a18741fa859d1846) (ReplayFast.packedGroup 6 0x1a4033806300b200845f28be917822e246e9828d050a01e40c68e550b0e16441f7846b17d5008605b860d0e0e27044e48e35016206840bb817302c2190c03480630e4607cc5fa8bc3086200840ef82f909761f62010c0e7031a018c0348bf50e0e047c0aa86190b36168c17e84cd1c1e18743688bfb004220642608b8704262fba391c0b70c1a1c1c4e08e350c8602c40d086ed00c62f64147828705f2018c0348bdd09763d7c391880d1a2e129c5f149c98e0e02dc03280631c0627bc71a89c903e63cea4f7c143026e07dc63449c18c1a190c05b8065003e271c71a89c11392273e0a1813718dd272603280631e6d270600f86430e0e271c70186ed051e270441184bb1a75270638384411a41262e4e086428c1b190c0328063003e27244e3860d13152726603870700ce019403181898312413c0a481331e0a07cc5d949c79d72270625e82fa884f019c032842719c126ee3838067136604dc69881f71a7926ce0338065199626b60fb8cd093472e1c62881370461263e704857d21411c3625d870c80bf017c3f9498b80ca018c5da8baf025a2e6a4bec06700c630145f6497180ce018c10081f317d91ea678e82b28f471bb43cec5691045036e04c80da8f2f019c0318013003e2fe469e81f71a0634c2383c6ed0ad61c1a3afc1030f11190e37685690d72190a0fcc1f917b10b861b082e08ddb1e8c376875f0ace1ea23afc797089612f425d879d016e02c414f806700ca018c00f875f023a077c66d8cd11c063ae46638bb292cb01a40338851890a13f4428447b81fa10ba23cc47908f522ae21e8db68d9b08045f6438186463f3c1c045218202425a0b3ce4b058d058e0b186cc81f7148429180fa82c7059c0b48163187921e62ed8cc28f5b022400047a78f4e1eb242dca6f0ad62b6227cc3f104c2142c27c4855850e0a3c4b1480b8ace29b23edcf230cbe1a6c7a947c7888a1f1622b842e8f7335fc21647b7896215923d9c56711c11e1e015815a8de335e42858d628633287453b831914910a663788299186e0f2c678475189d601ca145c92711560a2c471474d88ee13c46b841139ee6044c25044c7898e1592109c1a904c6084a396c4e50912086c26c4705826e344a381c0710b3e00d40004701843a3992374c5a11d6e3a8a286c0830a190d4601b81f706a11b5e720854c8d7f0c8c18746a980c6011c83646a78d4e10fc2218a068d4f27d422089fc8d4b0fc43db469199f20002347c29b1ac11a2e0e286ba8d130d8476a8f92871b103c0a9838c8cfb140426c46798826042a31dd0670a561f1a197c1531c5a17942f685f90b6638ac1978df08c6313f4756462786e2003a30fcba7026e31ca306cbb5027e2e5a305c20d20e518266ee813c8c0f259442d8105139d17760b585af0b5a17a46ec900d0565174e2b58a488b7732ec6f54419a116263a1cac419020203fc4d34139854e04e213fc395094107ae0f881eb04fe3ce2079c0f302411696273870082af12340ab44d588ae13520e3c459038d16861f78e7e8b3f00cc82c421582ee08522cec1730481107e21f841e8b330c9c8164597825a2f4a2c9c1d103aa06b4830457381a63af22b7c45908dd154e13d84d30fb5146e22c84e708020dc41f044fb84fa07ba170c473087a0b82169c2d3063213da23dc47308f61832279c54320c90b861708db68987175c11e43d3935a25c474e89c90a36112c2a982f1097627042a084bd137611cc1e988551366103c3d7897d064640b42828de487a7271c1e989b3135a3a744e4854709f6116c3a68751201602e42618323067a25c4071846f0876111c27944c38e9a1d4474e89c90a8e116c80580b90986049427d815f01d63aa470280d71bc204aa28dce9d0a8e272227dc9c7033a0f4a27bc2a91bd1130e22d819d04d6060474e89c90e9a1d442a389ad1366130c8058dc1101e11bc21d844712e213ce20f89a289ab111c21544cf88b63b9c3b844c393ce067419e81810122404a256c45b1bad12ae2068deb089e0ffe07e8ffa8233046c08c869087fb11cc7f943f5888229ca1e9c56b13150b86793863a85ab124c37583b685970b2c4c689cb05aa25ca165c2cb13d20b8450e42cb85960b4453b4293837e07044de4231852608c461843cd83de09f418743b7854e0ada1cec1c3072f3e4415c43939a22334c0978be6871b0ed440584c4871711cc7c9438389c6364a1c0c323203d003e270800e86a7071432d85e7210a124a1a5c36106590d1e097813317290d167d9848b1b8e0064085434188e6150428d432d854e1a2a18fc4b120790c6e80a85648577300c1e38c0085331bc46744293810e08c4664823319b909ce05981a084e31afc08080ff1341028606980a084d70604026817e84d3083c7e9426789ca39d2132c04d1dad0906075815a842b034c108c04d0139078607f82cf029e169436741dd83863ea20edc27504de3c020e3c51d1b3906260c481c7179e07dc68741c7840207cc5e641899a162f2c0fd8d08828b139410e82548283196c2f38787092504e60e1873c81b713ac12b40cf869a0f02056c0ad0202040c42b40ad90fa03fc4d240a9913203fc4e540738802367a003cfd5000e01cc6388143177101ce09b812d1749017e1da83cd058901761b79054802313a4250400d887a37b2004c4410a99001e0a0813902960512001c0d50482))) (q (ReplayFast.packedGroup 6 0x110454a47cf802e027a3e4c26d04c2359a3e0c2510eee094a3ddd05f08551bee28986fb01711ee62b48a608f4715a44c6479d8ad221b23b1c7631c591e5e2b3856914d9140e28180b88f2303542e146f18de235da3c6c40f1bbd1e1620690031c5905ae1d3816a850b070414244cf833a1acc26744ff89fe02e23bdc1531b991bfe10786fe8eef013c0ea476f8c9a3612265c20f0995098e0a9840f1b0a11d4131864c8edb0a9435d46ff876a103c0a98ddb08a519b63c884528b370c8c7e785470646166405c819f08de0cf4071859b0cda1bfc2cc476b9c5a1d96207876382a63f823b0c5050ac91d5e2a483808ea7138c74f4749881e41da286c50d0ac90f1681980b8866b3d0c6868137197d0c6e19f8e9306750a6619a831a80cf1514167806680c70a6403181350e921d4c1e383c518bd1d4e6b683cb18c1018e0318b93078a0f2c5c8474998c635cc1e48d6e8e7f209c369472f9bc61592394c6b301261b4c391c2f70ee11c5617b833e8d5f0c94357470d85ee170a383d04f1a291bfe29486be8df7067c23744559b02056c1568454889f166c22d844e8027004c3dc450d8026143237bc01320410e0600983808637004c18d44cf8026133a379c013203d1bb60098e128017004c00546e780263f02370c0131fb11b6600989e68da7004c80946d1802640a235ac01320290c8600983208d5f004c38a46ab8026311a34ec0131f9519b60098e4e8c87004c77b462980263b0a30cc0131db518360098dc08b77004c75845a380263a0a2cdc0131be902e600980b88a27004c6c1402f802600ba247c0131afd11ee336866685bf1d1c16f8f54889f004c6df44279b3a0e0c0ab441f8c7a425a1b2cf9d12950d8e2758e7484f31bac79242298452415c13c856486bf1214802430d862e04c215ec46120690aee08182cf0b750a161428f22851f1b5c34a848f0ff50a36275809904a90a1643c866284c70aa429f865c843f0ed43b5421380523fba0d4c153011205ba098c5491e91028e0518763009e003a08fc4fd1d5503d62808564816f004c1918fcf070241ac7e485291e32087c35f40b189ce367a037c30d02b901a606f82bc80cb03d4090406385762e3a02fc34306c901660f98ae68043139426c401f992a2e8c0fb8c8c80273214009401d811208f2009c01f00b2159c3ef805f088211140108065003a004c3a98063033a1b4c08580ff18ee04743bb4063803e01642b387530fbe017c22084450faa01940318f650fda103c3bb8067823a0a947dd405f803e01642b387df0f9210f43ea802100ce067402f86d280cf007c02c85670fbe1f243f6806700d21b4c20f877680d31b743bb40678f9202c4032801d0026418c22d84590da6043404e877702020474632405f8d3a148200fc6b9003e112c25d806900ce1cfc3a486e10e5e077c02f40698de61f0402f876080cf007c01084bb0896004c00e811100ca018c08180670eca3e1c21f82a51f6a2eac373833703f61e5a033c0671c06327a00fc457097a112425d80b7016201940318013003e075403487d90ede1bfc3fc874900be41bc0e1811d10122ec413381fb053a26ca034c457097a1124034806f0df61bdc37386e108e615041528f8d1c0217941ae847b056501be0108457097a1124034806f0eda1cbc23981dd01fa03fc3e386b50742375a037c1df00be1f5c6ea873e80bf00840338065003a004c08e8cdb1c06017c033806500c604747a28bb280d311242048021003a004c22b866b09aa0e84237805f833a042a02cc059088a1f8c3e7805f0c7e17bc3ab810305660a943bd405f8e8e1d5a02cc7e300b200843f9806900be116c0ce806e823313842ad406f8f9e107c3bd4069902601a422b85370fe6103c01080b1033a156c237882308021eec3a6881d09c21394401878508e6054422787570c9a3ff43bd40698ef602dc0588ea50db21fcc207854100ca018c009811d00d21004235809d00de31940988fb480df0074009810a80d30084034806307620d741ba880308e638043d782a31b6a1e3202fc6d90ef61f3c21f8065003a004c08e8101021a31da02cc965103a01643f1805f0972200c031806907620d7428986591bb21f8c3f9840f058a1eec1b787cf087e3db202fc965103a12e4401847507421c3420087bb07f2017c1b087cf0f8e03f408f40598756208c22287cf0fc6102c21d8965103a1aac05b80b100d2019c032806300b2004c00f870d09720e9440184751eda3e6c1af83630f76084c14e87290446074c0e082891a5e2f646958d191996349403783ef04c606a408c4213888a18a4357811f83ba1d5a010c6ed0ad6190c01085510f45008638386430dda02dc058806500c6004c00f8021023e271c7da81a11c6a084c147898b03a60a1414684bb1ebe203468b897c851b008400f86430e0e047c4e3806300ca3ed437680b71c6a084c147879c850b008400f86430e0e047c4e380b700ca018c7da8e350426019c21381fb0252327a109c06500c62fe40aacff91949047e010870700c6047c5f08971180e2fe208fc11f0e0e07ec60389ba823f008438380b700ce3a446918e3512e234f2010c707016e18344e08e35004226ec0fd82011ba5008605b860d0e0e270471a806700ca018c0108bb701cf2ecc0f98bb0804302dc30687071382272471a80b1034205dc0b981610dda) (q (ReplayFast.packedGroup 6 0x108c04789d70f0a282a211c56706f2003c008897313f6218c08288d306ba24dc0df871d087a28121bcc5670a7e003c1bc835d09c2004439c8423011e2fac106878119ca22ac444843d14121532455c105200640ea3c0c87d14562a6c0a98a9718da103c6ee44238e72159c00784b906ba2ebc00880a30f02108c41f884913820512211c2a50886108a3c0caa311f629e44a4887d03be06fc0448c4e8e73159c007837906ba13840088857134a1ce40478beb12fe08344da815318da26bc2fe863911551ce64cc8857014624bc0448c2c8b4723ec81d883e8987130c2f541458a7e1ce47cf4011828a159c1ba87e9088a003c33587d501fa1024293852b082612e40088781123e3c8422b854b05ee168a48fc54b13ea0bdc0858019008e27a23c0c8d3117e247c49182a50f0211dc7384c73854e275a3f5c6cf05661fac4fd4c2d821e02b40004bfd9bde3d4a409c64b136a26bc3f68d7a828b05146398f08828b0b6c409854b17f9023e047805102892ff6115800f091a0e941d083a905e63d045d78d331a9235dc0e48bfc9027152c7a082db0a960bcc5d78c2d102531ce60b82da98db3b3418382a912e5319e7e28331061d31962b184c8985b003c1d4829b05d921560448c2c851721541454c638d560faa630ce05075a0f8a07ac0f5044d009e01280270915008e011802708291e4e273879298bf1cdc6264c5b9c0a396c1294c59875a11ba628c0a11d6a11ba025c04b1b4a411a365c6cb0ad61c1a5fac131097d2fa62438be903e62fd2618c549097d215642a8a7710aa30c2626c5010171311e8228cda987f3dfc19e40038a4a158471480030542006c7804c39864a40ca61bc3b508f530c614489409027159c4094bcf860e3b1c440c20d10ef0ecc73e4875910221d42078876882311142084b93888a0f161e28b92871f0e3c5e74c2988ea11dc48a447b8ece11ec7fa4c278ae218d43624a85881a2a1256fc56711f51c863908ade984b0a5419b8c238a2611ba440c40d08162202610c56713f5307e2b38a3e983b30745038541142d30762a18545157d306e2b38aa09833254c0448a80982f0dd40074c15954e0ed453c432989fa41cc7f18219065115ee2bd82d2982711d42b84c118d56369a2e9c5d31441303e6ec8d7a97a72f4c5484a7189ba135c2808f12869b1fec1a68e7c8e4315ac53842218e4217ca0ebcd9103ae159207ac2211b7603d2132c26517b130363488c8a98170d3c7ad4c078aba0eec26b4c05875210a23f0c4410fc1300e5448abd001a2a8a254c473095130061b0907e9007159c4014bdf8ace15a42208a60970f138c6c349c986c22f7c7c9405580aa01345f1470793923c2a118c23102522e1a1a3c3471e7a08cc3834bfb88ba39aa5fcc56913b52fbe771849297d7424c1284be38802138c6cf44d9896213625f0c4971dca0d845444bd987220ec25e9c36115552f3e2428f009797159c41f4bc38ace22a22bcc5791ea52e0e41f85671081058e0b18b8297833cf40fb8e80977332d46588cae973b2e740f98b9e868f30ec1a38c4c82c7058c0fb89648297138c0a54bafa08a0c7c79c43e98ace27d20a5c45d07d104d609a8d49026e334a09ac14b026a336a5d3c4fd06bd2e9606f8ffe93e313f479c46cd8d9a302c5f081fb1a611b3669e86cd1a4505564f881fb02a927c664f812919b5168e14c85a2847f159c4f84205847e3f7a0fec205040607f468c4ba389ce3a7a5cac8f1076a244a4d9c8c7023a23ca142c28905090f164d9846f06660f125c9c54913661bcc368846e8d1304041b6c4730d11004e7ab8ff106f61174273836d1f8e013c009908f0136035c1e08db8931b223c0a98ac6927f1454210486d887a0d9212ac08300fe0952405c01b07811d3e3a786628d4711d42488fbd0ae1148623a8e008823115c02e85f706de100474f841108de1a8c1e083e285b715a416d84410ace298216dc2db19210fd60e18f8a85b71cfc2b38569101614fc16d854d0d2a18dc43683f514b2148453043f58a960be422289ef07e9202e2b4853f05b6153434a85e71016159c470893f1f3e2632405c80b172314d45c7c4e91d6501a606d80690519202e2b4880b0a7e0b6c2a686950cb63c8c3d981c3211527a60f682ec8e7f15a42b389e8884f0c8c39f43fb88c2109a066c0cd07f51b9616786e4830f096c0c346a584c21a925c5c0cb1d0d07960fb81e4811f139404747d78fae416a1fdc3ef07f52dfe0fd8f748dc33f3c37047a38ace1e8a57cc56713912b661a78a9380aa0dfa539c3230ec129be0ce845b1d5203ac0c04a6d888a287e17b84ce87eb0fd453049f585b60bbc46943f585b60fd24f7c1210b82104c7b849e7888627ea1e2c19f078927262208443152d271e0829096938310f444449bb888226ba4d9c4070da640cc289498b954210f455b497d854a275a4b8c37700a610ba4b2cc7b187e2e2c67d44cb88ee0ed4265494b85ce0b6c45644cb8552132a211c105084521e618b8722904713ac74f44558a920c8c6e784550ac9207629a881989ce361a409c56911c120360878000901312b45f98ea8883f40bc082841f0bd9200e2b48a1e8f3b159c3ce47fb877639f23fcc6d9033e0cf23f9c04f00a606123f6c99907a60ed44da47e39c7211bc2038e208b470cec2d1846e8fbf02cc04e47d98882110c54947d78886) (ReplayFast.packedGroup 6 0xa942b3873d15190b660a2800905b20b9c1fa81bd0ace21c4098831706462a0c70d8a2685b3051400482d905cf0b4411f42d987ea06f411f82a50d76159c54441458d8e002600483f50a96074416d8329097d00261f4800905ce0fd40de85670a960b6429b845703a224dc2ad8249028a0d9439e82b115822b343b28a4486cb0a9c4be42d987ea06f42b381d10faa0d9429d8379054a3e2c39e85eb0bde197c34f84970a9a0d8455384fd023e0b621bcc37913f514ee5518a150e9e2f821b2c5670d763b9415286610cc627ec31e85ef06c21ea2173c3f5037a159c17381d106ca24dc1e989c30c0e1f6a1b2c5670faa0d92173c3f5037a159c29d8ee50cbe1a6c4dd854c80131b5c17386d70ede0fd40de80090e3a0a9429f8f8b0e7a17bc34f88870a9900260de885f0a7a1c6c4308f230cbe1a6c004476f85ce0fd40de876f1f16159c2f5865f092e0d8443e476f90ba0d8424b86610c7a003442f475d8c7a003238ec3f50e3724dc0e846d78ace215a26bc52b09ad0fd600883f50dae1e5a379c3b3041a1372210c36108411b5e1fa82eb0ad21b5a194c11f06511b5e379853f0dae0fd438d82630bde1a7c5ef854c8e370fd484546f387ea1cfa36bc56907ea1eca305c0891875181e21d845718721f8437d444f864604c21fac3e900050d2e3f58caa85bf040c16f4263859a0fd203fc1fb00fd02be05787f8830f1acc227407f87de3dd2015c0c7030d000e1318323000600ac1a586071e22204c30583230da6020403f8f2d0f41182e3ae86d88c0f00ac001826306460d2c5eb86d2869706643cf80910ab23cb440a818484c700ac2a587228007000c13185630a96403c7908ea70a920bdc3794263802224bc001c54b002200ac00184ed04c60a4e2b2851d1d65000e015854b0006098e19188270e720bdc3c887788007159428e871b0e72000c759402b80560044131893505261b5c2b388d311ae20fc477834b126e248c483891108ea103c0a98ffd0edd0d2e41f88fb0b460d842f588ab0cbe145424842638f1a252c13181c30ace181c1a584570c161a547a9843b0e3a1dcc40d82a50d760f1456d471d838641bc639873c8c17070c32d85e71e461c721a5c1c302821a547a989e720de2a9c546834b1489181e008802b0f1a252c13185670386152c49b81410d2a3d4c40082d9926e152c16c831712860a9c71386bb0bca17b42fc863d1cf6182c60141418386179c0a08e2707ea181a38ec3f50ee50d964d2844306c9098e4a5878d00563f442b389af12e6266442b897f10da269449b83d304c626d216ccfe305b21c724a5c6d7005524ee3fc80b8925f152c400c4fd097d1e36008802b12961b5c2a58567183e200455b82a70e3a0c5c4c6878d158d1c7636c900e8daf152c05bc14506463f3c36c402b816e00ac26d88130e3a1b5c497845702ba2f0c1a981c50d2a159c7a988d7107e23bc488843b0112054c6288c3c925f2f0c0e2856711f6235c1a588ee8daf30e405b81c30ace1f5449784570dae0d4c34a8f5308761bea36bc93b12a2110436b492f816e152c2b381c3125e0d4c34a87071ea5250e518843d145524be4a1893b0696252238ec2930056152c05b892f03821c740ae856712fe215c0a982f719f924be2b3892e92ab0a9415388c28527159c45f402b8a960c8c0088bf5005502de008894b016e152c0158935183e159c4ac8ad5150e223c50882931f3e083c0448e6880570c8c6e7814502b600a400b802b1f8a1b82368c43d08162e620a2c2f720d502de00889350022252c05b814508ae136c4098c3902621b443c240b78a960bdc05b41458ace28444ac898b0289252e2b389bc926f14dc49b48878882221a49bc4e51dbd247e0e1892e8f031b944238f8a8edb070c3b647798ef20c843c042af855e30d2448c01903d9204e00887fd8a9612fa3f5c56701591f3e0e288a689af39b426b47a9820a1ea23c2c44518451e060af87cf0e711de60ce845b0ef11dd607681128e730674288c45b096f29bc62e44ab874a12da008c3e90956004428887ea8957004429a845b1e8e12ac008851105b6152c38d85670ee60b6c2a589730faa275c49b89e70dae1dd47a981bf01fa1ce434a44ab89560044288843b05b638f426744ab802214d45c785670022144416d853f0a9a1a542f384ab0a9622fc4918fab0e7306742fd845b02fe054445490750e36235a255c0110e720b6c3c284aa8e73305c255c0111722004428882db0956152c39c878102891ce60ce845b0e72159c4a4843d12a11ce629f854d0d2a18dc325856712be250c4a4873912a90bbe27082ee8957144425580110fd70b6c3c2c54b14d912ae28883d300220b6c29f854b09561e0621d8a1e895700440ce845b0a9a1a5431b864b0f02264425589948f031c74349873992ce0ffc6f5471d8ace26d2363c56713311a4e2b389a48a23138400882ef8a6a3aca008c01112960bbc008408f820a14443fe854c802300442b3808f13f625cc4318379820a1f544f3854d0d2a179c31b87ea811f00442b3808f06f2269454d8c150d2612e45514693854a2a9c29f8477152e108e2078e9a86f3159c1bc808f0a7e110c2a688130d290de6047856706f214fc81d85ef0d3e1b1a1bcc89510ae223420684b9112211dc7c6869313823d4a047c3e9001e0d7400883790ace25cc43189fb020a))))) (q (q (q (ReplayFast.packedGroup 6 0x22437f8a4303a6373c0c981510cd9074e7e48dcf0646056c19e8029055a319a0cdcfb7151506667978abe813f27144ae8817013e207456981990bd617942eb85f903a6066c2718ea91b7a021c04986ef041a313477a41d392ba2b7413581d31485027e04f8abf15a6285c152895d059e3b242f285f110f237a204fca8b142e0a940ce895d05de2b7416787650c9a1dc407e82b30bca17c455f8a17059e0a946f483170ede027a3b8c45b02fe2afc3b7c1511e562b2a3b2ca170bd23e7c490475186e2224c00781bd1596389c0a9840f0bca1e6c6ec84d3841a21dc229419992423e7c0cc41d3854e083c83a830302a20c5c04f419b833a134c40e8ad30ea6116c735819d1b8a01542e08111005229bc0e98e05033509ae5df815715a5027e7148771033a116c0bf80fd03020354043826b05920a0c3a8895d013e207456981c509860ae23a8c45b211a12fa3a7c865020a27f2243c4870d9908c62a88cee83f308c40fc8c0c8e7b0064747473b943a0a4c50847298a6a12fa38ec71d20a5073e3f981ce8e3b1c6c8288dc312611c6e48d905112b51c36107870197ee38b237bcf89056d059e15281df02ce3e7a379c3230de213a42b28ea71b2e0cf2378cf1b20b91b5e14481df1c5e3e7a143c2870d8d1b4614486c68a2f070c7ed85d50bd2195c7df85170e751b1e0df8b8c8d5f115c29b869b9cd61042069c0d31e691a4e1e583e78b16184430b834301ee0d9c25183e685db06140c080eb208507d60fa82ec87a30f444284679928e23dc4cf446185260b6a202cacb141a077c48941998332138c3948678833310143bf846105ee0662230c4610f621dfc33c80930da6159480480b88cf3101439c881d02ae284a202c19d08c21dfc27584048cd711d46c28e790c9919860828153076e1ed476346378382235230fc44500b9181e7fa90710d9d13fe1098da8890f13fc243860703e62fa42188bb28c0f2f742188bb0890f121c10081fb1a710f960a183e50bf704dc63545979f6a2ed42fd85971ec517ee5da8b9717350d561aa839089ff13fc2188ccb135a2eda2e1c40b139106260c486cc8b4731346f2454d99462fc40948cde8a7f294430f8143025a2eea29ed0451efe093a29dcc35077513fe5f48d2a89eb13ec81e8de489b3077c08e8c6a89430ebc60244838876133a1bec1cb06fa19aa0ffc1ff124d0fae1f588f0884f2ffc6b58de4839713a424181cb09410df6295837d091d100e22b878487ff0dd433543eb85c6266a1e8c48507a213621f3c48d097d0b9e55281051125080e08288fc83ff0b8c4e541fd83fa247c45441fd8382071445f41f980021a441198ca083eb07d40fe81f917a907d60ff81f504062f9214fc153136d0a360328dc7024108662018bd8812f025c1b9875083372b9458e812f162902662fb867900b901ce2f385fb05cd01a620080690876066c14982db09c60504039809883372be4034409980d210ec2b74069852605040cd806917a231e2034c14105260b6c0cd806908d2026423084451fad01ce1b7805d02ee01ca0cdc54b05260be414d82db028212343a2821908020a340cd84bf1aee358c1e184c10946121427f8ef51af21bc432187c907e213d4384428d81b60866234814105260b6c2a582f908c20ebc0928e6b0e3e2c840978b1a81b710042b740698132138c2308069051a036c77481810432086c74a80eb053e0f9c61583ea833306641ff429387d20a4a0ccc19909c611843d886f687ff109c19d4293852614dc1ff81410a960fec394873889a711842758f29080b1ec46ce8523088602642028ee888870c8c7e186e6884f0c8c2218093084d110e23084051ec1107636c8700880b20540c0429382820ffc149809909d6061c2338ebb012a1ce2149c1410a960a4c0ab87390126109c39142938d66138c1498093080a37cc7548a6f11610a4e2138c4d05250ffe24682d9000605042a583ff06ae092438643ff8282123416c80030a9610720c3c3ff052a061a20fc02d1af910760ce845b05ee3f5c12385c287ff067435983e19c5233ac35742e79c5a0ffc71542d983a2000a0a0c3e905b200240a082db0f3a1d4c2b4856714b23c2404742d982821e8a11fc40108b20dbc222866b0f8e11bc1ac8df907c505060048141047e1304208423f847e00241918fcf05ce071c2cc893a847f050416c83e1083a41bc11f8ade883b3084047856713cd0f8616c814107c241bc5e543e18ace218a16cc14108ea0f84349853f0ace25fc16c89ae87c3159c4b942d985521b420a0c00907c213ac74f83e1028200242758459038e156c29183231f8636d40578ea482830f8416c81410ace2a9c44a8a45083e2b020a0c41d02810a3e20687628283159c3ea8365051e2be47a9808f0d2a27ec2f381410b450a3e43e8869111210f4368828f1ea5025627584590e8a156c2918094883b0c8c82e43e180120b9c208853717f600221bcc4710de502fe22c8e6b0a3a148c27183231b6a1afc7e185651d4a134c355819f18220f8405f833c85cf0b641738af90ace2524047884885cf0d4c34a87d515f2153216ccaf90ace02b67a989a5136a1a542068637015a107211fc443011d05166c5866a812b08747688095064100262468009047e260c16d814507ea06f45fc82a50ad21aec525832903a108fe0a2800905b20b9c1fa81bd047e) (q (ReplayFast.packedGroup 6 0x2b600480ac81a31304064853510321fb400489a5136a103422689af0c9a10f407040c9937a0a4c3d14009937626d406480d1135e103c22b8537001226f406c864d01c31a5c4fa8f5281b304643f6844c81a31e8c0688293137903464d780c913320bbc1e989f51ea61a5432582c48193034406484e306ad03465d18461137903265d1814113790156222805500b9030e23e84e113e20d7c789827e817709cc71a40a785ae0012052c7051799023608e816680c322dc0e0892c80bf017c3cb805f0c8e017c3d1805f1e820d4c34a80611ea5020622c83f480c32f7c02fc29b0516074438e8f411a51011614e86d31d2d01064aa82b2807b0fbc1e5805e807712ec1c84005808200141d68d46802f043c08580ef0851001601d80051c0a2f9a002c017010200ec0688d11000a11b422c8d490422125200bc081007603446888b3b008a2f9c00b80050102034468881a1007a0294053832b167600ec022822b0ab639241258d3703ea16ac261403d810200ec0688d11167601145f3803d002f37e47cb8c97002e04a40908cd2807b2cec01d8081008a2f9c064832b007a350c1f780611c92156c68d8245049602ea022c0451b3a15d2040c03b01a234440bb8c97011a020205dcd3703ea412469a408d9c0a00ea01ec03b1c0a00ec0688d110102325c6fc804d02ee08545f3803d011a05146d0408d81d62f9a040c16517cd00f601d80d11a222cec01e8165192d00f61ee8214807700f46a083a917ce0e9401d405f8186214c046403d98a60f2c1ae83f901a2344409f803d01023a2402f408181a234445f3805b1d1202040688d1104563a8c2c38d3f01c202ec13680d8817734fc0618077017502060688d111d1234fc0708be700b6030c03b8005010205843418587053a096405dc0bb0b2102060688d111d1234fc0708be700b60f2c0618077000a1a34315829d04b216440c8818f19a603c4680405f9a7e020404180851f9e340469a83e305fe1e0a01ec13f17ce314c69b803d0c2204fc5f38d3718a6017c01ec3cb0b16188431784d1007a1c24115822f1a36352c69a81ad0aa609ec1118d450982048a02fcd3717ce016c1e5803f00ee185c2c0859f03ea08040b28c9700a603a402f8d430b8203ae1cd813480bf325c0688d1106860fbc1c3805f0b420d9c2a0841708e604342e08ee102e6334c3338d01031a1a9425440e9992e016c07280e901d6334c09a8d01031a1a941cd8d4306860fbc1c385a106ce150423c8bef09510596094812519a504fe62983af073e35243078d4281c30fc406cc6b51a95034600280d117ce036466981271c42325a06cc0d117ce036464b813f075e352206cc0d117ce001433b40d180d60e4a066ce3b1d4502ee0c781911a023bbc6694005800a01065f384c70077352409a814306f10016002839f1a8500160688c53098e35240708d470082350400283c3078e310c6a2400581c2351c1f780d91a22034462984c71a920334317862d0c2e162401d8c97017600141c28431084502ee0688c5301b20594688404181b234440688c5301c2351c05d83cb007e0334317862d0c2e18442c4902300be01040468cd3082e325c0b08d1c898f0ebc1c984691a210e4e0c9839282cb02ec01d81650119130e5f381f50d42346a24ac143192d059664b816102ca090468044238b82334a070c0dd01c20e4e6888be7072604ec1bcc5c1192d0b9e14982e485ab0a240e082d703be3dec79242bb906603fc45a41d38ad62b120e3c6430a19066639989ca829740bc2f28dd90bf23b1c4408ecc813f10340828f8e812b1c840e981990296290c04f8459038e0aec40e8d9d0bd62b4c04a85230ce22b741878475098d074e0e981990296290c04f8a8b20ba2b7415d85e51bb22b2c1628abe8577074c44989c50dca285a0e9c199013e074c14a8e2883a7066404f88170dcd06660a583231485052e04f814b09d214d476f8aa5138a066450b414b938a074c565809f0296139450b8357154a0aec21d818683a7224c0e989c505ce2b2c552809f0296139450b8ad302a6248416681c305aa19841bc879a83a7027c49b814b95a62b740a58aa5138a108c60e81d28847103456541d388ea286432c87e71241052e5698add08ea285c154809f10462a2c56583b5157e3074211411385123e7c0df84c2813f027c50b89c5054a044c5698dc502962b740e982e70ded074e0a5823f08ae14dc0898fed02972b2c04f895d1126271450b814b151602240e9877b1485052e0e98a4302262b4c6e28a17138a0a9404f8893092a2b2c0a9866d0296103c55f466d81fe224a0a5c2b70bca17b46ec85b308a605bc0b583b3010e052a24ac11315a6371450b89c5054a027c55282e7056e17b431e8acb0fae37aa0e9c11315a6371450b89c503a62a2c22c8e6b12420744166826b85ee2caa0e9c9c5013e224c07f809f12ba224c4e28a17054a044c5698dc501120adc2f585ed0bae16cc377816f041a054419183128337125431e893e8227271404f889312ba14d40e9826b15ba11fc0cd855b103a115c54580a305ce02240008113055a03ac6da419b9596027c4498a17138a257452181530336027c1358add157e285c4e282cf0ea109ae4ae8abf1596271450b881d151624847cf85e51bb20b120e9cacb157e103c50b89c5054a257404f889309c2139c56e8a8b076a) (ReplayFast.packedGroup 6 0x3bbc2e0878b02c6213c42f8885110621d46ea41b19b36013407382c9035e208c1ef40e79b36039c0c4c3370629039e0928d9b0592026c16a804d035e1b34073853307be0f740c489a308ba17dc199859d1cd614bc188822681cf00a439e812101cd06be0f881ed1eee07bc7bf837d003200a405981211b46268c04dc94f06aa24b2026c2d5097a01340f881ed1eee07bc7bf80190166026a026ce0505aa013433f8f79083e013c0ea8121035e06c413280d30b2d09966cd853300ba10542a78530809b381416a8265024a0f7c02e804d01310f7e16a8d9b021e0f761ef859684cb049470282d504ca15cc0289091031109966cd8e0505aa09941ee83df866e0f921eec59704cb3ecc13243cd993e31ac09b8b9e803f007c0f881ed03de0df473180190fbd06d60f881b5079905560a1815481d303a442e81031099026e04d8e6301390f6e63e8c93026631a21eac459211904b65f6812d024a2eca1b9c96d01fe217a15ac267211a2ad47fa8ab68337070c1b082b50bd617b432f819a86d304dc0a18c6883f307e428c827286b7067418a42d585aa0d6c25d89aa86b7061c16a8d9b059212f425d8ab3016a1f74500894f054a3e7c7fb85eb1576197c15e849714fe0d840838a94816b070c05a435989f630fa16ac2d5097a366c0c382c904b30d541ac8a0504b22ada1acc2dd13fe145c79f820d05460a9c35f89d086ab24cc3b6894c86a332740008c9b0dd232621a7cd4d1aa231543748d4e829b3f3c0a642eb84ae01242c942d5897a26a44d7896d05aa061c49642999ef23bea146c1df059a0012136c135072d084e144801c83f30d847f4842083eb077c1668393000906e64838dd5156d06de6aa83d2830731d45d48bc682e7002c2a580f99ea61a542f382b9019f159c14740b5837e2532005c00b08c2159c2208ab680172be4208845708760f744b88017211a2f7c0058172804f11b484640238046151c25f40238802009c2b784bf0d72008c0cf82f08047008c2008459004e15bc25f86b90a5a071c07c80cf016a0f8c73083b10c520e4400d8f9720160bc205ac0230a5a116420081c7004e15bc07c80cf1d1a12fc35c81b50c3e0da41b9818309d60f7c0db80b51a5a382c3b041b783a2148c29680650d3a3bcc17883db03f1060e2918d86819f410437683b107aa19f406740f99c0a0ea41758da317c6202a013c44b097d008e25f861f08b2100429986b908960c546208355170e13ac14680230a62009c1ad82eb07620d3c1ef837307e206dc0dc82f103a220240fc4023988213ac0e8853308b210042258b87051a1ae41648355062a187c295802304260d6421382eb07620f7c60580f903063ec411481f503f30a641f283fc83eb0bac27581d10786409c0fc8843003e09b4450843f03e90bfe1a883ed05fe07ec0a185fa85ff2e8417f8bc508622eb21f6c54d02aa0bfc5e443519dfe273c0aa426d84da327c6498cb717560fb41a843e58d9a039e00f83e507f204b4073401f803e2e7410081fb19110ff60fa89a3113a228436e882887f30f9479b40a5814a33021f8c533097a39d4298837f09c6122a18dc24b06350fbe1528f1e84c711cc13181c30e610f7631d801085770aec0808103105509b66048cf5025209b21edc4ad033a2fcc0c043c7888e115c35143b781fe20b216ec2cd0dad0a1e16e828686fb3ddc29e437586ea0df2175c3a918c10b5e40185d2859f0b9c175428f8012272a117c06b178105ae8008c6282bf14946034109820a0a3a01ec03f007903460af80d111c21ae4084415f81a20bc2084c569124d03460b58109124e27d445f83b711f614dc759829312322e8c0684109889605ac38584cf059222fc1db88fb020f12b409284cf0a66116c0ce854f075a165c0838109059e057c0c0822f01ae1b4a167c4ad033a061c8058ea119d505ae45f82d702d603f441f810f11a6241c22384571222103c167859b11ad0b3e1678762876f234c1528f87120d0b5e49389f5120e110416b80fd117e234c5fe86ce85af20fc483892711a604744fa88bf05ee03fc0928c7082d7234c41f88bf120e0b3c15286e501fe17942f685f10b6618f46f486c5062e23ec22384d50f8a14bc488816b02a2054c18888d6843b0b5c2794175843a0c8c20e905d02ea0c4a1c9cf7f09f60ce2061c4fd0a923e0c0614385876a054c71685e51bb211421bccf9f124d0dc616686c686cf0bdc3ab435f90220b12156c5a70e4e3faa13cc567001109ce0e184970dd60ad2053c1df014d09b665485511971096613c8262845f12b475983db1c51088e0a48b80842b306444540bd817a3be438142118ad2406a0fac1f9113d06861ca81410d8102c61b880b083230edc4ec418f87362e9a08cc119127106361da8e9a82ef2ae46ea890882e712b4407873880170c8c0ce833d1f9e12b40058de514d9059e1fe8ee31905005e1ba84570fd21114029801682cb24941e982cd1435052e3a78974828b0c3c18982ad20c504fe0a9814a826b24a4456889d038a2332091c4cd1a3d046631b8a12821b067c61c80b881e30e5440640ef87d23da41f488c1059e2352075c9ef187503a608080ff12d503863c383ba81b319342fe8bce818713f461c85490185034624e801081930c8c3784009819203441e984e10a6a3acc4fa8008815b189c008400980122694056843d135d))) (q (ReplayFast.packedGroup 6 0x22c0008089113a151c19186bf015e071a045c0871c0a05c40c9859680e70aec08789b3024a31da037cd9b00660aec00f82c9087e26cc46388b509761b3c2a282a511f217942f882c7118e26cc47a840f0c82151421c84a51f1900ce6cd801f006610fc03786f508b61bec2a7900a80df06740be810680c33bbc0798310809b15042a288ce806712f40378d9b06b600cc00f819d02fa0b2408388b3054a3e1c472403f8f9e2452019c12500de01840ce81611b36007c164832b198a022c18b833119c2032c04d8033199e02d47028597177a02940bd824519be17442ef84f700e617ca019c32b1b3601841988ce1006608ac0b086811b5e336c5de80a504ba09340264033845633840b080b3012230ec05a8ccf0dbe336c12e8699007e00cc67683a9177902d661d8ce1037a3874623824e813701846cd808b066233840b0832b03a212b4667809b01ae30ec70a8e1d04b6336c8228cde8137022c0308d9b03a2333c0ce8cc506623384065835b0a660cac759864309da337c26085ce8117067419e84ad01c6022c22d8e051c420612045c19d067a022c0be84ad06b6038c05285a309d9022e0ce833d052e022c7028e211d51022e030819d067a0a5c04d822b198a339c0c5816106562ef406280a5049630ec045858d0b6e065a052c19d0b2e01841ad83571cea363c549817b19da30ec1e483bb19e5026e0188da3177a00dc0198ccf048e30ea037c061030e074409a8125199d0186030818703a1018600f819d00de061c030406f895a007c08e811701c6035c06e8347030e2272030c11d022e04d479e8d0d1c42049c023404d989630ea023c1d118ee324c08e8134803f007c1ad801f009a043c023805d8976008a023c01f08b2011a00fc01f00ba12f4480405d803e239c02688f3116e017425d890280bb040c2398a851391013600f8d9b116e232415282c9009a117c06884bb097a240c480854300ba239c030890504ce1a2c450406188e613c40308c5706ba087c47f40618812197447f866f0d5901766cd801f097a240402688b711920a9416482bd0bee24146ca8ff7114101366cd82c9003e22dc41a80ff11921b3c2f5865f0bca0a9425d84bd120624042a1868b078e228449b8904808f139c73a401f8976011c6cd82c905aa12f400f81bd00c2077c026805d1ef204847bb867f00de165c096833702a901be0238d9b05920b5425e801f037a01840ef804d00ba3de40908f770cfe0f3202ec1d1037a01ac0248e5b0b26099c02e806192da0dcc1cb89fe80bb077c10489a911062adc55a80ff0c0d011e6cd84bd003e0b5433f805d009a0b2444289ab140229fc55980ff054a066c54a80470092396c2c9842f06ba09ca023cd9b05aa12f400f867f059226ac44280ff156628045568f79024207442cb81930666372c517905d20de2aea00fcd9b0592011c50089ab003e03f416a88850d9e17b42d985eb0cbe12f455981c300ba29fc3ee873d03da3ecc0928497092611c40308f0507760cd40b883370792048a030c5330a9e1aa2023c01f01fa12f46cd82c9008e01841ce89fe80c3011c6cd801f01fa0b242a181df00c238e46d5833d062e0fba030c1df008e366c16a801f0e7a07b416484bd024a01bc052833700c20962037cf0501363d2c5f64061809a366c16a801f008e043c07e82c9097a14cc12b855909ca153c1a280ed02161eec2048dd50372181c55a40479b360b5400f873d03da0b24026805d097a04944b689931352077c030822b135e01bc04d80b5008e2ecc5c48133014a0cdc12b84e507a613c423d83c902cd011e6cd804d059212f416a8125003e1cf40f6896d03be01843a0810f008e36ac24782570ab2128205acbed07520eb41cf834e813701ac100809b0d9a0cdc117409b826e0524660833719a101be037820880c326a4030818900df3744691401f9b360b2416a804d00ba12f4092806f06660cdc04d80b512da213c4c989a903be007c080899d01ce01840c483690252333a073cd9b06fa095c1ee8559075210ba00fc84f00020224496837d003e0ea41d6839f06a102d66cd82d5009a017425e8125059201bc199809b066e02d444189ff14fa03fc37280010bd60224334894d04ae156415a40b5816a1db442f40b588e603fc0ee409b910a26ac5008a7f156603fc0e1800118d2323c04482c1129e0df4644406f85aa12f4092806f110a26ac55980ff03860f6a037cd9b05920b54026805d097a04942cb806b016a25b44278993135206240ef837d00de26740808689013631fa037cd9b05aa02d4427804d12da077c16484bd024a165c035818906fa25944d789a901ce082c141824f00de0cf2073c47312da1d0416a85c90b8e196c33284911fea0d741e9842f02ea057205acd9b05920b5402684bd024a02d41b980ff0eda220a05ac3db016a070c1be89ff03be31fc64f809b826631aa02ec4bd05aa017433f81d11ef213ac090809b0b2e012438b8c5a8137366c02e81d109d6013419b8253035a025c0ea405d809a0b546cd82c901ce01ac0b18189036201740d783370136096455e8ab304e21a4428b41af85aa039c0d781b1821e011c04c41af82c6366c16480e700d6062405a812505aa017412c827107b506264b689ab125a3df44d441639b360134275818904ad039e6cd82c9009a06bc16a80e709d6095c19b81b11fca) (q (ReplayFast.packedGroup 6 0x14dc29a87590fa2201403985d90ddd01be03589370fa21b6c03c807d00ee1fd476386530b6a01ba03ac07900f60c1c154877c80e701ac36d807900ee16cc037ced90eb101ae3ac807900fa1fd43f2840f00d61e3c765862280d71df4412845b00ea01dc3878113046e1cac3d88eb30a46110a030cb111616142c589405da0d62762012c0ef05921ae200ac0150049015637087870625014614f8980809b391412b4045805a0132012c0250e6e0112026c4e50912086c020404b8db20cfa023c2b1051d01162ac81d504a901061dd84dc80772c342ad40338d263a8a00fc1ab0eed006e14a876080030174019801f1b360b2425d800108b6115c087801b00d63814092803b097a13d41cf83ad0752010402286c1008e151c29984d912de27b44fb8bb90a760a8c7c34047953e283c79789b8808b043c0e18045008e265c4d0843f06c232ca023c47309b225a42e1896a808b03a413881df023a336c66b8cd5185e183c66c4041821e014201dc01b00021564020804c8037000402e801b1b36049425d84f50002115c22d810f07ba00ca00dc45708c612f420f909900760ec2000c00108de12f400d8e67080e074473a82490da60cf200dc0470036000400f8d9b024a12ec019854f06b2121c198814d0089011e0008c58808b000423784071b363094022401b80020e642374001897a00040ce8d9b066e007c09284bb00661f8c7d9873d0cfe07b401d84868003049425d8001204a00ec0198d9b0036107c6d283dc8003067c0ce8d9b066e007c09284bb00ba00cc0008e051e6a02744488486800314cc0008f4f1b360ccc0ce8337003e049425d805d00660df402a842b0f8a011c204852f1b020d74621804b03ce0c4429f81ad05fe01840378a251482219c51b83b5030501be2a0807300de28fc1b2852080df13c40378a2302ce2732039c9d51baa28f2037c74d13a641bc51a406187a625dc4bf897b0e9a25e202ac4bb1b3600041be85331e9e067419b801f024a00cc02a824f090e369400c85470b3608a202ac05d083e397484c846b076101463e680e904e21b040ef8208800306746cd8337003e049425d805d00660b2462881d1008e000402887cd108603a413885450119011e6cd8125097600cc3e2804b09ea0f72000c1d100021f3407482710d8204740ef82090286333a000c929023a0154000804718de10fc119892a80bb207402e845906b6043c299869a80ab210c0e086c080a3070c42389290dba19e2026c4bd03a101067028e5b097a0baa01fc10f1c0a38e417640338066010401f845d01320d8c02a823e807f010400f803f08ae12ec45e84bd117611cc45680331056013445c840f0f5e166c457403f9b36007c020803f0976013425e80330592014415289ef08ae018449b806f01fe1b3c2f585e50cbe01cc48a890d123a103c60940738082007c25e84bb126e01cc485891718523122039c041003e12ec026893708ae0a942398c490d46243a037c2a5107220ec4188837107a11cc207818c80c307443c08c510bca018441c883b0e9220da030c5ed0b66179408e80ff00de01cc04488ed00c223aa039c8a500c2229a037c00102e21f8c111406188e631247d788a310aa23a2028c0411b3612ec25e80330592233c1db8051119a24dc13640519b36232c0208457006620b446283b70592022a01fc0410066366c00f82c90a66018401f805101fa17047d9882300de10242128f4f077e01cc03388cb118a022e46883850b36230a039c8ad036e3f32037cd9b0066014402084bd097600fc7d9873d0a66115c49b87bb0916042c2a780ec80a3049400f8d9b00820184028811d18ee03fc45c840f007e208c039833319ce151401984bd097622ec45e84730f8a0d742b9837d19b60afc700405180c2010400f88ad01fe31dc08d84bb00a2321c1d387c480a3366c4678061115a03fc25e88cd11960b24195819306660cdc6e58cad194a230c12f81b5063a327c30285bf1eb20e5a01fc061003e00fc0928051115a03fc25e804680a3366c00f80330082018401f8125023a01bc63b80ff00e60cdc670808b187602847cb805120a9022e04482331166333c5d181d080e731dc662859702d23814075406f823a226c07f89ef18ed00fe03080410066366c00f806f0e7a19ec2e0811d199e12f425d8073007e22f2039c5c1023a1cf425d81ed19b612f407e82c900e6226c45286cf03c211cc2f2819308ae3e342558409022901ce39e867b023a333c03981e1038a064c22b831511d6314430540739f6612ec39e867b199e0e4411884a719ee01cc059850501163814834836f0431022e61d808911660dbc22e84e302d501ce7dc8e8b187608cc670406f9b3612f407e82c9115a233409a82b90bd6197c25d8ee5119d0186019801f105a018407e882b106e103c03340619b3600cc415882d054a007c2a28041059220dc20789ef08ae13543e2852f08260d740258597066639d40ad849b062220e44178521065a20f42728846808300cc00f806f00e6010445686dd105501066cd801f006601bc03982bb0592010422c83631e5e20b4362863f0bde0ae440e81348083366c00f803300de01cc15d810f05921d1c65e86350be20104416882f023a0a946f48c77062e0182020c01f1b3600cc03780730e8e18fc2f785b50576043c16486cf1f0e010446282a3024a) (ReplayFast.packedGroup 6 0x13e01180ad0046013c29a807d09fe1d4c075404f81d6008c39b80f501f211741bd848f00a6013c82a83ab022903e6011847f00fa14d404b40f5804611fc03e85351d8214c2075c07d004614d4008808f01d6138423f8a711cda0abc6d480f50ff503ae0058023011e0044023c1bd07d2011a04bcebf09fe045c7c0408f82c201f603e808e808338fc020407d812e008c03e80110a6a116c75980eb0fe6208415085611c51023e011807d002237dc011807d002206f42948527011e115c7d380f901f61fec24f842d01fa0fa40b940fb804601f40088fe709c2057a07cce3f0d7d023e04b802300fa00442a582f7067e3f2478a80ef011d025e011807d00221274011807d00220674294854b1bee3afc077815b1b6a005c047815f1fcd023e00881bd0a961fec00587eb01f101f640e8022805f0cdc050402380461acc0ce802f0db20f82017c0230d660b3c16c802f064a0c8c39c8093017100be2a5872300470a4c047807d05ce008c2808155005e136c04b84590df5025e149854b0ace002439d888f147e26344ac8fb7150d00be03e829305ce023c01181550a0224dc01787d9029900be22c87450df5008e1738293011e01f4011893709ca1cb408787d9029a0ee43a280971b0e057409280fb005d008e03e84db0045055604c854b087611140d08c1b0af237aa011c2e7011e01f40e882d90102138c0118549031e0f12011c0230d5e043a047c07d0526002c0aa841105ce023a03ec32302b2058c2a48c390aca13f403e8dce82c705640b18dcf02ce0b2416c82410045059e191816682c70c8c0b1816781420e020b1c2c902b20c8c7e780bf05b1058671e838082b3052c3fe408f8ace223c004808f1541055600582e5029b0fd40de8046829730e41918fcf1275011e2a58f530d2a159c2f38046826b30e43554047808e0022099c97503be2302096c40f01e1048e0918a5f0ad62af2093c1051e61048e03980950ace2af208dc43514b612f483e811b0976295a08dca55004a27744c2876d11b5045e6fb8ebf082904562738d2680fb056c7cc807c821714d43ba406b80d62e2a083c06b0ad904061b081c3004a07e2078c5f91bb2054c2698ecc81db072c0078fa281d306fc10940cb888e000204cc09901962b44073c44b0d72000417840cb819626d407480e70526282c563881d002206f455780eb111a3dac2f685ef0c7a1a7c4e38a9b1cbe3d4c270800a81d70c8c5c880ec81cf26d40748293158e039c04d40e985a2282a073caaf147226d40de8e270bde1a7c2208f52819715a4534409b815a026c00884810782146a04cc567019603a407380eb141a0a940808a9d013203c2080c0990fee0dd422b844515920f1404a8f3f122501e6191807920b903ce17b800481d7039c07540cb8196039c2b380eb8ad629aa065c0e901ce032c07540f19f0e2ac2065c567019503b61778e29033a116c10282ab039d032e489895705122834065809501862b3c1b88367147503ae2b389571226026456482890a2e08341a985c91aea0764506840520de2b3c27e838f10a103a60738567136d039e073856b00e62622073c56b01ce009425d844b000212f453388df14a62994081839c81cf112400080eb089200040748449000212ec07384491b360b2400084bd01da15ac53240ed9e7e0a942b589e081d715ac4c440e98ad6237a073c56b14cd038e15783ba81bf3d3c14b80150da503762a484fb016900b61e981c315ad00a65678897148e40c456140218a92151c04a85390a4a14a406882e3143a2b140ef82a501ba0bcc14684fb208a40f40f6830f004200a4016831914922b840ac812107220b0c6828d5708ee338c6b485f308660c0206ec547143a152404a80d103be0b8c29c80b5062e02a41f740d790ca210442582dd1131032e5688a0d12260b744ab40c5927a276416e88d8816b151c17b80a081673e2c0a58190814f080c460404786ca011a050c5490a8e12fc19c8549067606740128393000a037c0c985470a52149c0508095080a0274052897510ca009c07f829d1b9609bc18789d8814b029c46082a51f0e0ffc47e40a1903a0ce42a4833b033a037c1c980250006089472e807d0142119484640a181be15242928025053a37dc13a81db077a0e44005846b08d2341a013c19d004e423422b86a7021e03a4655409d940e26c4146890881371e4c00840999226283416689b6811b27644c082cd11b101f6815815c80f7028c0784079864610745018091189901de17b828c80eb389c3f88f3280df266c42c8089126101ae035856900ee01ac03a806f05261ffa037c53500ee1fbc3aa82371cbe3acc3e5806f0da901de2b3806a80eb01ac2b387a480df01e403e80770c9101ae11b806b00f614cc76f406b80f201f403a85af0b5a17a46ec845100de01ac36487990e861f0c08287890ed101d6037807900ee023403a86c90e863b643e1408d80de01ac03c80770d7a1cd476c879480eb01bc03c807700ea06540b640758d621b0c03a86b6811718e4362406f80de01ee03587ab0ad6209203ac07900fa3b1c3da875e80d701ac039c44b000101be11b8f5e80d701e403e87f500d61944228406b904a01ac40f807b0c0219cc03a8edd1fa61e3c277830906463f8a035c759046e01bc395807300d61b6c03c807d00ee156c22b87f50c921f42039c07700f6)))) (q (q (ReplayFast.packedGroup 6 0x52458f80ab1639000e13e83a100d21554128805b0afa01ac0a480690aae14d4299855501562c7c01286290e3a000c02f40ab84023b4a02dc0690aaa09441d08613014a016c5a68b4f06860e1c1fb856316a102965978b2d06860e1c1fb85631669016e309805b00d2069c0528b5716aa0d0c1c48107086203940908b18814b14d42998201018e096c11680710b06178c148832b00bd023e2518076810b14cc29a8085094612fa042c39915de0134572806915d200ac29a851f0a3a14cc0428ae70e320a0404781f31eb9023e8268af1080e1bb2042c04d15ca01a429a85330aaa10040128aeb208a094417982d90e39020e0348b5720f62cfa015c3ab009a00ac035c533004a09aa015c07700d214740158ae900d607cc3db8ae680d700ac03b839915de01a457484a30a3e147403584b515ce41ec2e2861d209a2bc404284070a0501ae28e87b680570e6403b84a300d214d4299803700d62d5c5b58201018e01c42be85831c12178c83d8b3f09622ddc0158b4f010609dc2dd833d011e2c92035c3a1006e016c03b83990142128c03480a516d22d5410080c700e215f4704907b167a12c45b883f700d611ac59140a580d202940a4846b163d02961a180370946147410080c700e215f43098e09209a101c04e87b70a3e147425a8b41010a140a050c4a300d22bd45ad8b75074200dc10080c716de01c41a1857d0c2638241c383f716fa12c45a2809d834a02aa047ce170456017a021c08f15da010c572409b80d214d42aa81ab208a1f040e8404d8a660bdc012809b16be015c03485350a6e15540e8841f1d5e0dfc1ec804c813701a429a851f0a3a14cc20f802516a62bac01c84bf07320eac2518b6116ce026c00284b503f642845bf857d07e638245b185bd169610046f3409b8aae155404581430075023e01c80371659022e029909a80d3155c29985370aaa0094034808b021e02ec19b80970075022e034819d011e1c7c29982fb004a11a45b385570aaa04dc0a1808b1635023e01283a9075e0e7c1d68e05011e0cdc2418b66811f009429982fb05ea40dc8418b6680d3155c29b808f00d2381417640698a660bdc0128068812f1fac1ca408f8a6e043c01285570a66155404782f70075023e29a85330a6e0682034cb210aae155457580690276022e2e0803a810314cc17b400382d6000a034c069163501f629b800880f7002438e40778a661ca2034caeb025e2c8202ac71d160d014625181f4808f03041198290808b047c25f4009808a0024017c45b00ba002c194908d0ff9003622d8d2c8013011c01785670016152c00482cb0f7201a42b486470e7e29347648e19001900be022805d05de00ba022c00b0a960ba413c800b1e1210d42b385690e7e1e740938a68805f002c3cb402180fa014403b802100aa15242a38539012a2f6c4cd808100260114017899b137e25d41c58c010cc60aa42e6898102ce33ac16482830266230438e8206805f151c2a48095137e25d429c802f13020aa4600404580a2151c03b8549012a008403d804503d604cc01280f280f7151c03b805100420bbc037807a810301dc20d405180ee008402a85470e8a01f45ed85470a92025402889bf08e626c44ba851d0a720a3c3de84e31d6602fc42c89810552309a028c547136e26c44ba901d05de02fc42c898100a20aa404580d880fb151c06780778042147403b838300f901de040807700aa15241fa81bd0ad2002c047809713b6277c17089e4812f15a416882a51ed61aec2f68a4b0eba048a047c00b13c640e452e4081804214742708eb300fb01dc00580550a8e1e742b385691e121cfc08282cb1e6229a203bc02100ee01f42708081001e0dac0af4081813215740108077037a13241d9851d004201dc2708eb300fa01542a385290ac2038474c8025062219342f480b280fb207403bc09900ee151c5ed8549012a008402a85390a3a00940818747087e18d45c3807d14260db44f9407d8c8217c41528c49023a0b1c252843680ef151c5ed8549012a05dc50340218a8e01740108c3080bb002c16d40218a8e152404a805d15c211dc2a3828f0a9202545ed8a1d1f1a1794010837912c500862a3828f1722008202ec81d0a8e017456180550ee63cbc1e9405d8a8e2f6c2a480950a7201744ba89b7133630dc460405d88ee017415286870d0a199c3388ff5172a1d9a02eca0d0e9a27ca02ac0470a92151c04a89a713fa015447e80dd00ed01562a39018809f15ac08d4047801610d2011c02319d500be29285291da2157c4fc402785e60a32011c3231f9e06740cf80230b3202e2011c023064600bc8074013802613f4622810c8027008c00984be804711a4000401388fe138429a819300163acc0cf8c5f09ae2ebc25e8099012a0bdc077809d000a02940998865004e03fc5d28dcb00b9002e0098023211a02040e68b91009e01f40058323067a0a5c11280548017013c005802300264234023808080fb008c009908d0a960bdc5c88457021e0fa4236800b0695013e0098023211a02045c883d50a961cdc03e819f01a6013c17b86d3014101f62a582f70046004c29a833b01be0cfa027c0230e6e004c06483d50a6a1b640718e65099209ec2b1893a8027008c04d804f004603ac5df8ebf00fa381c009407d811e008c03e85350932025a027c04f01d6008c39b8bbf017d) (q (ReplayFast.packedGroup 6 0x2aa2008c0091e1a29d4570801712c20f4c0088739010e286c0898924805f116c01d8821012613b200bc00900a21912008c0090c8a002404c83d300a206746e78fc912c2286c0a88ac305920a944928fbf0bca002e6ec8dc8801300242a5800b005e005c02e805f0e6e0042017c02f002f017402d80ad002e002202dc00b00b61e5a008c6af088a004202dc05b08c201340a0405b801612342a5805e80a301440ce80730e29014614a82970d6602e2025c85b009603bc5098ab9024a047417b871b03a23332025c9bf1426201c48d82f700a20254086804a80b313b401d405780122aaa02ac1c50571010646e898700ae010425d805480af12f4020ca610ace298a008c45f06ea0044270847f1bee25c4020405594ba070c01281230d760a944ef400380060aba029c0030de501360018f068093000c56c404780061152021c00300c900fe0018382807b000c0bc403b80063aca01cc0031e9d00de08c8a13072e25d201ac0030ab500ce4d880ff111500c60018c788057000c1fd401f85ee059a00cc2f30d1d00166c48003800614d42aa80050092074475781ad18b5001600c80fd00fa00142998537072a000c2998e051d520bea00cc0030aae14dc01f855500d2006412b807d0a6a14cc02a40199c0a000a002c025000a2d94001839f075e0ea45b08b6716be183c7028afe800b0eb4001c01f000601a403b84a3005600cc0028ae916922ce484385bd1c1215f403485350a6e39cc0388b29006200d47bc811116150016019802b00ee128c00f800300d214d42aa803903a23de411587c10032068c01b9087000a2d0c12e90790b7e38242f0857d05220cac01d400580d2421c2aa853503a21f040d1801904563de406884a30a6e0014195803d00e200d40888b0900c201fc2578b0e807b15f42c18e090bc641e4148825b166d0016299855500d214d40e887c1034600647bc84a31e8200ec2be8e0920f20bec002403b8a6e01c401a811110f500de015855500d214d401c81d10f82068c129803301a201dc251801f00062bcc573850b20f22bdc2e284af0c3a00f2019c01f004a00cc01b90810a6a3de429b81fb05322c240948121162d00de034802501022d4a015c00300d214d4299802b03a206b4121822b1d5e00c402b8053006e2d645748afd16aa2c2c75183cb07ce2d5c0a1839b16b500de01b802b035a3abc0298057006214d40e8822b048601dc00f80030a6600ec0fd8b4315f62cf45848ea30796163c1f38633167e050c38484af07362df201dc0030056090c0d68eaf00ae00c429a81d1045601dc2998af315c62bb475183cb0b1e0f9c3198aef0e1212bc57b40378056090c00181ad1d5e015c02980310a6a07441158077003e14cc068803700762bcc5718aed0a163a8c1e58af707ce12bc577403b8a6614dc01d8b03162202f400480a68077128c285803b167a2dc403f84af16d900ee251806d0afa15fc309858901ee3a8c58284af160100de0348b5915d22bf45aa80cd00d900ae03480391652007c59c81a515d200dc001908716b214cc01980d100ee128c29b802b045639cc0f281c90afa15fc3098e090b72078c37e8b5d0ace0a9425788fd16ae1c4c07b85950a8a102c1a48e008073007c01980d100ee128c00180690aaa00e401d8af315ce142c83d8af70b8a00ac257861d04ae00f6577904d01ee427201dc077003e00cc06880390946000c0348555210e00ec5a1850b168e00ac2578257167e39cc2be86131c8e03dc5a083d7167900ee03b801f0066034401c80370946263c83d40398946007c0018ae5164e2cc403f850b165e12bc59a4033806600e457281fb164d00e61008058806701a45748b2903ee2ce2015c077094614d4299802b003e01a406880331652159c38e40338946142c0268ae5164e2cd403f84af165d00ae00f800300d22bcc5a18b591662421c0fd81e920f5007e29a8533097e00cc00185350a6612cc00f81d100562bcc57284b115ee142c14780d103fa06fc4ac402b8966007c0198003005612c4299853500be0cac0e884a3074a00e401d850b166a2df410080370e3a00f45bb843d0e2500f629b8fa5116900ee29980d1004a0804135403996f62dcc5988261040200dc055857d0b06184c2f1904d008e2de41eb8b02805714d4259801f03a200cc00184b100d6010c251802b16ee2dc459a80f71ca202aa015c50b01a2080459780391659007e01984a3000601a42aa801f09622bdc0158af315de2bb401cc0f70c36195427c401f8066000c00f8b7309622ddc28580d10402026c597401f896208ac01984a3000614d402d806b00762dc401c80f70c2a18742c485851d4602ac582801f166900ee01985570a6a14cc2aa850b051e0344012820101022cac5af801f01162bfc01d80ff007901ae299802505ee2d9202dc0690aaa00ae015806a8067000c034855516b212cc5ab803300b601ae822825080b701a400184b316ae2d640198b29009b14d4299853700f500ce03485350a6600ac84d801f03a22d540188afd045600ca015c0572135000e1d5804d0a6a14cc0018b330732028425f4003810a00ac026808f07320e84021800308d6016c2be86131c120294034806b16ae2ce45aa834303ee0272035c20120f6020c59e8343070e0fdc2b18b46800701340158085011e0e641d08043000606cc706405b80d2) (ReplayFast.packedGroup 6 0xb2c1478099081a01ec455809106c20022048c027002212e404a8477013d018e02980270012116c2b5805701f6049a029c0270012116c05e845701ee046c080805a804f115c029805900c6156423f845b0042042c03b80f7017a036401380a30f5a022a013c47f13f2047c18f809d012a009c02d406380b2014c23f806305ae15ac4fc811f00f60c7c04a802701a1018e02c855908fe116c22b80210216028c2b580bb015a04143d6808e80a7014c02cc2110831014e7a0809908ae116c02980590ad601da02cc09908ae04fc0944053815a04fc02b4049819202ec03580c702b60212022c03b0086003402c805f089e12fa020c1230081010e00684e3002d00de2b5808a801b00c40218561064e0c8c5c880370982116c1de8053008a003405c8091186606042e0830b009202bc23382f905da018c02540af88b6308a029c7a70c310116021832702fa100a021c01f0062010c10b8fcf008a032c30c8402808b2e44004803709de053404c8475008a012c2b5909f01c1011604e80bd212a0102021c30f0a520c4c04c81511722002401b8475029a00ec275856509de404406680bd1d9e01aa01bcb91008a004200dc4bf09d2010c01b8251211a09541ba8021038e119400d4037897e13a402182550db1006e25f84e900860a5c128801b015e03b41b583d507760a5c19f82c9015e12fc274804304aa0dd41ea8051019e01fc01b85630992004200dc4bf09d2010c12a8375006a006c0cf83210172085c0a24043897e13a472f8021211a026403f81bd00a20f5404a800100a6009423282b901fa03d406785e50e9a376400887370085033e03f809900a203cc05980cf024a006c0848084819700842b240338066060203fc051007100de000809900460ed406a80cb0bca064c6ec803708a2050c01640378002026467582c50f6a0352003c09900120094000840f000e412c01b8763012a011c03f40078132103c15286cf0a8a17942f890770ae237a404a8475000d02fe05f8dce81fb02b4040876b01c1035609b82b2819717942f68dd90b6635ec06f8df1005901ce01086d30e5e02e2003c30d002100060398001000e025a021c099089a1b641d98c650679006e010814b19d60c8c03c801a8067067422d82f70065000607e819d08b605fc75480011dde381417b812a80030674754845b00661544267800105ed00ce19f803501aa0c6a003c0fd08ae1f1c25580cb01fa1fa40048007027a24dc00884750f8e11140ac803901321abc08184ef006603fc84f80b2800f03f4182852b0a4e1f1c22283770242067c0218da3000d04861828413088a1f1c22b846f07460484095413d81fa0c1420984450f8e115c09e846f02420e8c2cb413d8d5e03f43f48457006a004c276410381fa0ccc11d830480730a3c0a48099000a031c0a680a700c2054c01c855908ae0284010810307a6057404a80eb014a053405380130db20cf418b813d0bfa17d410e805c82bb18c4001c0030775040e147814d014e03ac1da89670c9e194c33886030ece025408686d9067a0c5c09e80a4807305340538153018e0a3c0758039211a0f4c0048475020603741c684f117260252081c0c70142040c206866a8273009409c415b804a1b42023c14b008d0566028880882af00941034155804a3efa023c44f008d0536002814d012a0a3c0a58148829b031c147814d002213c423b80dd213e02620a6c0eb051e01e40a4c56b0831050e0a980de82830324042813b018d027e2a1809e8277071471385eb0bca19c42fc82a7055904de15382a500fd04ce2a2857a805700ac077812f997a0b5a094c11b0ad6015a093c099081a0a3c16580ad115601ea025c0bb0ad602f2004c009009500de00480368067002401940c580120312037c00900dd0236004808c824b00241f541238012074a06bc00901ad046600481fe822f002408c411580120852089c0090e9d04460048198812b002404a410f80121c72083c0090df1041600487328207002484440fb80122f4a07cc009051502a600480a881ef002442240f58012405a079c0090f7d03ae004875a81cb00243e940e380122a62070c0091589037e0048a3281bb00244d840d980122882069c00914ed033e0048a7a819b00244f940c980122512063c009133503060048a80817b002452740bb80122a42059c00910e502b600488988157002442540a780122602052c00912e9028600489a6813b00244f5409b801227f2049c0090e21023e0048962811700244a04085801228a2041c009127902060048a4880ff00244ec407d801228b203dc009143901de004886e80e30024435406d80122362035c00911e101a6004895280cb002449840618012216202ec0091181016e00488e2805b00244454029801221fa00bc00902ae2efc025401180120f4c0088897002e03bc07f82b90bca376401480091e1a29d4016805b08ae42344b08011112e0f4c6e7881d143605447db8a8e80b700241e98011112e03bc00b80ff057217b431e8aa90d8a2b0a00bc00907a6005c7ee8960802f002402d8a47005a423422b8165002d016e0048f0d14ea00441e98323124a06fc4b080b50b32052c539402d8012012c4928165005a00247868a7507a6004402d8a471436098c04a814b008d016e004801107a60bf471385e51bb200a200bc00901320f4c00888970212))) (q (ReplayFast.packedGroup 6 0x26407a800d00ce0044000881d013a026c08b82de80230014000400f81de04bc094400b807e005a001c193000200340778003012e002c3a3863f0b5216d42f7814f023a412c0b882b9010e028c20080b08017026407a80670135000e0008401033a000c004802b0016015a006c0ef000210ec383843f0132036c07281930016025c0148dcb0bba04a403e8151000a02fa005c19d009d000e273803d0b49000600580bb0132003414782a701c2103c009808f000602b400a808902a61bfc050800102de004427e85ad01e212fa001c00b01c2004c047828f001a000c00080d305960064008801b041a01ec16985f30bce3b247c28009037a0d34007401b8016034c006807b04420b4a00cc00101a60a1c068400380160384009808f01320a3c05d800d0006006405082ef09de0044107835e8033002c0708099001a0a3c05d82cb1c5a17946ec8019058a004200cc00300160384009800d05fa11fc27084b900324104538827e8033002c147800d059638b42f28099081e02542a08a19002617ac2e5808f01a206fc04a82cb01a20a6c07c8157094a0bec6ae400380160384009808f0132103c006828f054e02ec00480ef020e015403a85ef00220d0404a800300bd004e0058013002a01340088b91001211d40698099081e003414782a7026601ea00ac00b0596034c04c800d051e02b4054832e8027002c05d8099051e00340008051003604640568003070a0042005c013002a002c25c801a80170034009801500fe002c00880090272003404c800100a212fc0358b83012604341c286d90dc50056009800b001a004400a80090ad6106409c805a802b012c5c88099001a00447a080390ad601dc07f83848027002c0098037002200340a4815b0031004e012801300160034008809900020054107801d018e007c030806f035216c42eb8671047214246c6401f80220074006820f05fa116c0ce805d0512007c33a85db0472021c25b401f8132004400e80c7076a003410782fd04d2363404a84ef0a923f8c0eb83bd1ab20cc46a9401d801a083c000809905fa38b438085eb062e19c413480951fc613bc6c68048802b000404c800d00ca032404f8e2d076a17ac2f286711bb2131428a844c8027003417e800b0022002427680250132000425f803b0a9205040098065070a02aa009c13b0121002e077800b009a00e40058013002900662b5805a802b139403140138016003403f80030035002e00a800b001a000471685e50bda16cc0018095097e0bbc04c800d0032035c00980f1081e01a200cc0b3025a0302009c001013206a406b400380020bf42a484fd0262121418b8701041a000c26f400b8026003417e8099001612fc2a48131062e0374052815d081e18242ac815102a600cc030400b8002026400682ef00c201bc0a9816f01ba002c2d6401582920034153805f009615ac04f808b053603e402d8155037e17ac2eb8577047a08d4287820d079639f417d8c431ab5003600680150032007c02540198046009400c808f051e03440df8021015a00742ea85e901520ae2010c01f01320a6c0118025008a01b200cc56b0032007c20c40198ad6006400f808a803315ac0118019037e0082011c283004603e200cc56b0032008600f805a8033008404a8019003e0264012829b004e13f4036c011077a0ed41798d5e804f00941798d648033152401284ef0a0e3f8c7c183270f4e144c00c4021813215ac16e802109de027419180b51f05008616e856b004a00842f582b900020272010c65f0bae19c479280e90d5a002400882ef01ad00560068081010a029c00a80c50129005604180a700da06fc0408289011a06ec16b8001021a0ae42f585d701d208f403880870a21003600a800d05ae005400681bb0036043436c8714801b02dc0088021001a053402580410132397c20783b509d2002423a80270ad6027415285451d35009e03d80d30a8a3e3a006c00d004e15ac0544027829a003407f807680430264008802109d2002402583b500f2193432b8f9502510086006814d002200d401083b50252009c3658146804f0444013811280f303d422640218176009c066401589ca00840a6801500c724dc03180348043139416b8e5f0042057400d401589ca01e400a8034804f116401340a3800a043a050c0a101320004070807b081e151405180950996004417780ad02a6022407885ad02dd028e0008fe301860c5c00881190e1902861e182a70002026417e8009097e07142a48fe3056e0c5c2f585e50ce217e4799830300220834001874a813f026427780a10002027c04a8fe301860c5c00883b5004a0a9c38082b3041e17946078068814302641e182fd014200441da84f1012a15240eb83bd053603e42b58d53041e022a050c3c309de0bf426484e11b620f4404a809f89de13c40088f39041a13241d9809905de035c1e181530a0e3b342ff86010c4a19441e78453081e0452029c6af00a50246142805c80a7028424680eb0132084420c8001097e04d461c810d0ade037421d8deb0c6a37646e4815102a61834030404585de0112013c0590132008422d8559054a014c00480270122004405e80f702360ed4206809f012a11f408583bd1e820bcc653409f88ee1c943b3405380960264094840d08b60d842b5805301ee2e1400840918ad6116c05d80ad00ae) (q (ReplayFast.packedGroup 2 0x29c0038010801320740298008800f010c01d400580b2000e00280070022026400180ef01be038c084802c800b0004018800b000a001e0018040800b067400340038002000c00280310016003c003c031177e00fc359802f00e50016000800d103a000400280068023000422c8035008e139c25f400d812e) (ReplayFast.packedGroup 0 0x7380010d5e000c00280010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23272 : (runProg 6 (evenMask 217) (s23272,get4 s23272 0) p23272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h100 h111 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23272 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4684 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R (R Z5476 u91 91) u107 107),Z982,Z982⟩,⟨(R u112 (R u100 Z2067 100) 112),Z6857,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,Z3595⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5021 u107 107) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5723 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2541 121),Z7071,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3829⟩,⟨⟨(R u12 Z453 12),(R (R Z5159 u84 84) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1464,Z6074,Z1464,Z1464⟩,⟨(R u127 Z2866 127),Z7322,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4171 u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z5338 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,Z3353,Z4379⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5519,Z1070,Z1070⟩,⟨(R (R Z2161 u46 46) u58 58),Z6894,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3665⟩,⟨⟨Z297,(R (R Z5064 u84 84) u107 107),Z297,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5776 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2611,Z7107,Z2611,Z2611⟩,Z3866⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5185 u84 84),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1581,Z6310,Z1581,Z1581⟩,⟨(R u121 Z2952 121),Z7496,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4239⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5377 u90 90),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6736,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z3428,Z4455⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4919 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5577,Z1105,Z1105⟩,⟨(R u12 Z2252 12),Z6920,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3716⟩,⟨⟨(R u7 Z337 7),(R (R Z5086 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5811 u107 107) u120 120),Z1358,Z1358⟩,⟨Z2719,Z7189,Z2719,Z2719⟩,Z4082⟩,⟨⟨(R u12 Z560 12),Z5245,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1659,Z6426,Z1659,Z1659⟩,⟨(R u57 Z3032 57),Z7589,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z877,(R Z5408 u90 90),Z877,Z877⟩,⟨(R (R Z1923 u103 103) u109 109),Z6766,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3503,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4962 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5622 u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2394 126),Z6995,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3782⟩,⟨⟨(R u71 Z369 71),(R (R Z5124 u84 84) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1407,(R Z5869 u120 120),Z1407,Z1407⟩,⟨(R u126 Z2803 126),Z7244,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z652,Z5308,Z652,Z652⟩,⟨Z1729,Z6542,Z1729,Z1729⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7692,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩,(R Z4330 u91 91)⟩,⟨⟨Z938,(R (R Z5435 u91 91) u109 109),Z938,Z938⟩,⟨Z1971,Z6802,Z1971,Z1971⟩,Z3547,(R (R Z4612 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z994 u52 52),(R (R Z5484 u91 91) u109 109),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2083,Z6874,Z2083,Z2083⟩,Z3613⟩,⟨⟨Z267,(R (R Z5026 u107 107) u120 120),Z267,Z267⟩,⟨Z1195,(R Z5744 u120 120),Z1195,Z1195⟩,⟨(R u121 Z2551 121),Z7082,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3837⟩,⟨⟨Z484,(R (R Z5163 u84 84) u107 107),Z484,Z484⟩,⟨(R Z1473 u61 61),Z6118,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u64 Z2887 64),Z7398,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5344 u90 90) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u36 36),Z6718,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3373,Z4403⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4904 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,Z5540,Z1075,Z1075⟩,⟨Z2183,Z6900,Z2183,Z2183⟩,Z3679⟩,⟨⟨(R u7 Z315 7),(R (R Z5070 u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5784,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2635 u52 52),Z7132,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u12 Z548 12),(R (R Z5193 u90 90) u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1600 u79 79) u91 91),Z6358,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u121 Z2957 121),Z7512,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4246⟩,⟨⟨(R u1 Z823 1),(R (R Z5384 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6742,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3439,Z4462⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4934 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R Z5584 u120 120),Z1115,Z1115⟩,⟨(R u100 Z2282 100),Z6932,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3733⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1394,(R Z5826 u109 109),Z1394,Z1394⟩,⟨(R (R Z2743 u54 54) u61 61),Z7203,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4091 u109 109)⟩,⟨⟨(R u12 Z564 12),(R Z5274 u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1675 1),Z6450,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7593,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4294 u90 90)⟩,⟨⟨Z887,(R Z5413 u90 90),Z887,Z887⟩,⟨Z1931,Z6775,Z1931,Z1931⟩,Z3509,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4976 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5629 u109 109) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7039,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3789⟩,⟨⟨(R u65 Z415 65),(R (R Z5140 u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1411 12),Z5986,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u126 Z2816 126),Z7266,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨Z663,(R (R Z5316 u90 90) u91 91),Z663,Z663⟩,⟨(R u100 Z1739 100),Z6570,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7734,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4339 u91 91) u109 109)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5440 u91 91) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1975,Z6811,Z1975,Z1975⟩,Z3566,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4700 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5496 u91 91) u120 120),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3635⟩,⟨⟨Z287,(R Z5048 u120 120),Z287,Z287⟩,⟨Z1203,(R Z5750 u120 120),Z1203,Z1203⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7088,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5169 u84 84) u109 109) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6150,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2940 57),Z7413,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5363 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6725,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3382,Z4416⟩⟩,⟨⟨⟨Z35,(R Z4910 u84 84),Z35,Z35⟩,⟨Z1082,(R (R Z5556 u107 107) u120 120),Z1082,Z1082⟩,⟨Z2198,Z6905,Z2198,Z2198⟩,Z3694⟩,⟨⟨(R u71 Z319 71),(R (R Z5075 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5794 u107 107) u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u116 Z2646 116),Z7147,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u12 Z552 12),(R Z5206 u90 90),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1637,Z6382,Z1637,Z1637⟩,⟨(R (R u121 Z2964 121) u125 125),Z7518,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u65 Z847 65),(R (R Z5388 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1866 100),Z6750,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3455,Z4531⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4946 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5608 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6955,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3739⟩,⟨⟨(R u71 Z361 71),(R (R Z5098 u84 84) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1398,(R (R Z5835 u109 109) u120 120),Z1398,Z1398⟩,⟨Z2758,Z7216,Z2758,Z2758⟩,Z4107⟩,⟨⟨Z599,(R (R Z5282 u107 107) u120 120),Z599,Z599⟩,⟨(R u65 Z1695 65),Z6490,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z3117 116),Z7623,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4300 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5422 u91 91) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6783,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3519,Z4583⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5009 u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1161 71),Z5645,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2507,Z7043,Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u65 Z424 65),(R Z5146 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6006,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2826,Z7278,Z2826,Z2826⟩,(R Z4148 u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5323 u90 90) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1750 100),Z6626,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z3319,Z7750,Z3319,Z3319⟩,(R Z4351 u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R Z5461 u91 91) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),Z6825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3572,(R (R Z4640 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4711 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,(R (R Z5503 u91 91) u120 120),Z1053,Z1053⟩,⟨Z2151,Z6890,Z2151,Z2151⟩,Z3647⟩,⟨⟨Z293,(R Z5054 u120 120),Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5759 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u116 Z2590 116),Z7099,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3861⟩,⟨⟨(R u12 Z497 12),(R (R Z5180 u84 84) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1554,Z6190,Z1554,Z1554⟩,⟨(R u57 Z2947 57),Z7490,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4215⟩,⟨⟨Z798,(R (R Z5370 u90 90) u120 120),Z798,Z798⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6732,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3390,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4915 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5563 u109 109) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2215 u47 47),Z6912,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3710⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5805 u107 107),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7163,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u12 Z556 12),(R Z5220 u91 91),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6406,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z3018,Z7581,Z3018,Z3018⟩,(R Z4274 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5403 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z6754,Z1903,Z1903⟩,Z3489,(R Z4544 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4950 u90 90),Z88,Z88⟩,⟨Z1129,(R Z5614 u120 120),Z1129,Z1129⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6976,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3775⟩,⟨⟨(R u71 Z365 71),(R Z5113 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1403,(R Z5860 u120 120),Z1403,Z1403⟩,⟨(R Z2767 u125 125),Z7222,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4114⟩,⟨⟨(R Z646 u79 79),(R Z5300 u120 120),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1703 65),Z6514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z3207 126),Z7646,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4307 u90 90)⟩,⟨⟨Z917,(R Z5429 u91 91),Z917,Z917⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,Z3533,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5015,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5714 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2521 57),Z7054,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3821⟩,⟨⟨(R u65 Z431 65),(R Z5152 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6030,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2850 u63 63),Z7293,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z693,(R (R Z5332 u90 90) u109 109),Z693,Z693⟩,⟨(R u100 Z1754 100),Z6654,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z3337,Z7765,Z3337,Z3337⟩,(R (R Z4360 u91 91) u120 120)⟩,⟨⟨Z975,(R Z5469 u91 91),Z975,Z975⟩,⟨Z2030,Z6835,Z2030,Z2030⟩,Z3589,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4686,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,(R (R Z5477 u91 91) u107 107),Z984,Z984⟩,⟨(R u100 Z2069 100),Z6858,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3596⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5729 u109 109) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2542 121),Z7072,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R u12 Z456 12),(R (R Z5160 u84 84) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6082,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2869 127),Z7333,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z703 u94 94),(R Z5341 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1779,Z6715,Z1779,Z1779⟩,Z3357,Z4380⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4722 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z5536,Z1072,Z1072⟩,⟨(R (R Z2162 u46 46) u58 58),Z6895,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3671⟩,⟨⟨Z298,(R (R Z5065 u84 84) u109 109),Z298,Z298⟩,⟨Z1235,(R Z5780 u120 120),Z1235,Z1235⟩,⟨Z2613,Z7114,Z2613,Z2613⟩,Z3868⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5187 u84 84) u120 120),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u127 Z1583 127),Z6318,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2953 121),Z7497,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4242 u120 120)⟩,⟨⟨Z811,(R Z5378 u90 90),Z811,Z811⟩,⟨(R u100 Z1857 100),Z6737,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3430,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4921 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5579,Z1108,Z1108⟩,⟨(R u12 Z2258 12),Z6922,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3718⟩,⟨⟨(R u7 Z338 7),(R (R Z5088 u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1363,(R Z5812 u107 107),Z1363,Z1363⟩,⟨Z2735,Z7192,Z2735,Z2735⟩,Z4083⟩,⟨⟨(R u12 Z561 12),(R Z5265 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3033 57),Z7590,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z879,(R (R Z5409 u90 90) u120 120),Z879,Z879⟩,⟨Z1924,Z6768,Z1924,Z1924⟩,Z3505,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4963 u91 91) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5623 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6996,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3783⟩,⟨⟨(R u71 Z370 71),(R Z5125 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1408 12),Z5954,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u126 Z2806 126),Z7248,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z653,(R Z5310 u120 120),Z653,Z653⟩,⟨Z1732,Z6546,Z1732,Z1732⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7693,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩,(R Z4332 u91 91)⟩,⟨⟨Z940,(R Z5437 u91 91),Z940,Z940⟩,⟨Z1972,Z6805,Z1972,Z1972⟩,Z3550,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4695,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z995 u52 52),(R (R (R Z5485 u91 91) u109 109) u120 120),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u57 Z2086 57),Z6880,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3620⟩,⟨⟨Z268,(R Z5027 u107 107),Z268,Z268⟩,⟨Z1197,Z5745,Z1197,Z1197⟩,⟨Z2556,Z7083,Z2556,Z2556⟩,Z3839⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5166 u84 84) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨Z2888,Z7400,Z2888,Z2888⟩,(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z5348 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),Z6719,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z3375,(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4905 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5548 u120 120),Z1076,Z1076⟩,⟨Z2185,Z6901,Z2185,Z2185⟩,Z3689⟩,⟨⟨(R u7 Z316 7),(R Z5071 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R Z5786 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 Z2642 116),Z7133,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3967⟩,⟨⟨(R u12 Z549 12),(R Z5198 u90 90),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1606,Z6362,Z1606,Z1606⟩,⟨(R u121 Z2961 121),Z7515,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4247⟩,⟨⟨(R u65 Z840 65),(R (R Z5385 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6744,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z3445,Z4463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4935,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5603,Z1118,Z1118⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6933,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,Z3735⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1395,(R Z5830 u109 109),Z1395,Z1395⟩,⟨(R (R Z2744 u54 54) u61 61),Z7204,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u12 Z566 12),Z5275,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1689 65),Z6454,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3071,Z7596,Z3071,Z3071⟩,(R Z4296 u90 90)⟩,⟨⟨Z897,(R (R Z5415 u90 90) u120 120),Z897,Z897⟩,⟨Z1937,Z6779,Z1937,Z1937⟩,Z3512,(R Z4579 u120 120)⟩⟩,⟨⟨⟨Z141,Z4977,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5630 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7040,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3801⟩,⟨⟨(R u65 Z418 65),(R Z5142 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,⟨(R u126 Z2818 126),Z7267,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4136 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5317 u90 90) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1741 100),Z6574,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7737,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R Z966 u84 84),(R Z5441 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,Z6813,Z1976,Z1976⟩,Z3568,(R Z4635 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4702,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5497 u91 91),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3642⟩,⟨⟨Z288,Z5049,Z288,Z288⟩,⟨Z1205,(R Z5755 u107 107),Z1205,Z1205⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7091,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R Z491 u90 90),(R (R Z5170 u84 84) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6166,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2941 57),Z7419,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4191 u90 90)⟩,⟨⟨Z758,(R (R Z5364 u90 90) u107 107),Z758,Z758⟩,⟨(R u100 Z1846 100),Z6726,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3384,Z4427⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4911 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R Z5557 u107 107),Z1088,Z1088⟩,⟨Z2204,Z6906,Z2204,Z2204⟩,Z3696⟩,⟨⟨(R u71 Z321 71),(R (R Z5077 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5802 u107 107),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u116 Z2649 116),Z7148,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u12 Z553 12),(R (R Z5213 u91 91) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1638,Z6386,Z1638,Z1638⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7527,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5393 u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6751,Z1871,Z1871⟩,Z3456,Z4535⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4947 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R Z5609 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6961,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3741⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5099 u84 84) u91 91) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u12 Z1400 12),Z5855,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2761,Z7217,Z2761,Z2761⟩,(R Z4110 u120 120)⟩,⟨⟨Z609,(R Z5283 u107 107),Z609,Z609⟩,⟨(R u65 Z1698 65),Z6494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z3120 u128 128),Z7637,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4302 u90 90) u120 120)⟩,⟨⟨(R Z913 u84 84),(R (R Z5423 u91 91) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,Z6789,Z1951,Z1951⟩,Z3527,Z4584⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5010,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z5647 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3808⟩,⟨⟨(R u65 Z427 65),(R (R Z5148 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6010,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2828,Z7279,Z2828,Z2828⟩,(R Z4150 u84 84)⟩,⟨⟨Z679,(R (R (R Z5324 u90 90) u91 91) u120 120),Z679,Z679⟩,⟨(R u100 Z1751 100),Z6634,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z3326,Z7754,Z3326,Z3326⟩,(R Z4354 u91 91)⟩,⟨⟨Z971,(R Z5462 u91 91),Z971,Z971⟩,⟨(R u7 Z1990 7),Z6829,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3574,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4712 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,(R Z5504 u91 91),Z1056,Z1056⟩,⟨(R (R Z2157 u46 46) u58 58),Z6891,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3649⟩,⟨⟨Z294,(R (R Z5057 u84 84) u90 90),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5765 u109 109) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u116 Z2598 116),Z7100,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3862⟩,⟨⟨(R u12 Z500 12),(R Z5181 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1556,Z6194,Z1556,Z1556⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7491,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u112 Z799 112),(R Z5371 u90 90),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6733,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z3424,Z4447⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4916 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5564 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2242,Z6913,Z2242,Z2242⟩,Z3712⟩,⟨⟨Z334,(R (R Z5082 u84 84) u90 90),Z334,Z334⟩,⟨Z1346,(R Z5807 u107 107),Z1346,Z1346⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7175,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z4068⟩,⟨⟨(R u12 Z557 12),(R Z5232 u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6410,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z3020 57),Z7583,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5404 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6755,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3495,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4952 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5615,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6978,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3776⟩,⟨⟨(R u71 Z366 71),(R Z5117 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u12 Z1404 12),(R Z5863 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2769 u125 125),Z7223,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4115⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5301,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1704 65),Z6518,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7689,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R Z4308 u90 90)⟩,⟨⟨Z919,(R Z5432 u91 91),Z919,Z919⟩,⟨Z1966,Z6796,Z1966,Z1966⟩,Z3534,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5016,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2522 57),Z7055,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3823⟩,⟨⟨Z436,(R (R Z5154 u84 84) u120 120),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6050,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2851 u63 63),Z7294,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4166 u84 84)⟩,⟨⟨Z696,(R Z5335 u90 90),Z696,Z696⟩,⟨Z1755,Z6686,Z1755,Z1755⟩,Z3339,(R Z4362 u91 91)⟩,⟨⟨Z976,(R (R Z5470 u91 91) u120 120),Z976,Z976⟩,⟨(R (R Z2052 u36 36) u48 48),Z6838,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,Z3591,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4687,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z987,(R (R (R Z5478 u91 91) u107 107) u120 120),Z987,Z987⟩,⟨(R u112 Z2071 112),Z6865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3609⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R Z5730 u109 109),Z1187,Z1187⟩,⟨(R u121 Z2544 121),Z7073,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3833⟩,⟨⟨Z459,(R (R Z5161 u84 84) u107 107),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z6098,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2874 u103 103) u120 120),Z7353,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩,(R Z4176 u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z5342 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1787 u36 36),Z6716,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3359,Z4384⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4723 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,Z5537,Z1073,Z1073⟩,⟨Z2169,Z6896,Z2169,Z2169⟩,Z3675⟩,⟨⟨(R u7 Z304 7),(R Z5067 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),Z5781,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2629,Z7124,Z2629,Z2629⟩,Z3875⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R Z5188 u84 84),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R u127 Z1588 127),Z6322,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2955 121),Z7501,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4243 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z5379 u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6738,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z3433,(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,(R Z5581 u120 120),Z1112,Z1112⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6924,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3719⟩,⟨⟨(R u7 Z339 7),(R (R Z5091 u84 84) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1364,(R (R Z5814 u107 107) u120 120),Z1364,Z1364⟩,⟨(R (R Z2740 u54 54) u61 61),Z7198,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4084⟩,⟨⟨(R u12 Z562 12),Z5266,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u1 Z1666 1),Z6434,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3034 57),Z7591,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z882,(R Z5410 u90 90),Z882,Z882⟩,⟨Z1925,Z6772,Z1925,Z1925⟩,Z3506,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4964 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5626 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z7037,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3784⟩,⟨⟨Z387,(R Z5138 u84 84),Z387,Z387⟩,⟨Z1409,Z5974,Z1409,Z1409⟩,⟨(R u126 Z2807 126),Z7253,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z654,(R (R Z5313 u90 90) u91 91),Z654,Z654⟩,⟨(R Z1734 u36 36),Z6550,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7696,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z941,(R Z5438 u91 91),Z941,Z941⟩,⟨Z1973,Z6807,Z1973,Z1973⟩,Z3563,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4698 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5486 u91 91) u109 109),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3632⟩,⟨⟨Z269,(R (R Z5033 u109 109) u120 120),Z269,Z269⟩,⟨Z1199,(R Z5747 u120 120),Z1199,Z1199⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3840⟩,⟨⟨(R Z488 u76 76),(R (R Z5167 u84 84) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,Z6130,Z1487,Z1487⟩,⟨(R u64 Z2898 64),Z7407,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5349 u90 90) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z6720,Z1791,Z1791⟩,Z3376,Z4414⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4906 u84 84) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5549,Z1077,Z1077⟩,⟨Z2187,Z6903,Z2187,Z2187⟩,Z3690⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R (R Z5791 u107 107) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2643 116),Z7141,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u12 Z550 12),(R (R Z5199 u90 90) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1614,Z6370,Z1614,Z1614⟩,⟨(R u121 Z2962 121),Z7516,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4248⟩,⟨⟨(R u65 Z843 65),(R (R Z5386 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6748,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z3451,Z4464⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4937 u90 90) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5605 u120 120),Z1121,Z1121⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6942,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3737⟩,⟨⟨(R u7 Z343 7),(R (R Z5096 u84 84) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1396,(R (R Z5832 u109 109) u120 120),Z1396,Z1396⟩,⟨Z2755,Z7205,Z2755,Z2755⟩,Z4100⟩,⟨⟨(R u12 Z567 12),(R Z5279 u107 107),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u65 Z1692 65),Z6462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7608,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R Z4298 u90 90)⟩,⟨⟨Z909,(R Z5420 u91 91),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),Z6780,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3515,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4988 u120 120),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1149 7),(R Z5640 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2493 112),Z7041,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3803⟩,⟨⟨(R u65 Z421 65),(R Z5143 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1413 12),Z5998,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2821 u120 120),Z7268,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4138 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,Z6602,Z1746,Z1746⟩,⟨Z3317,Z7742,Z3317,Z3317⟩,(R Z4346 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5458 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),Z6814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3569,(R (R Z4638 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5500 u91 91) u120 120),Z1049,Z1049⟩,⟨(R (R Z2131 u107 107) u109 109),Z6888,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3644⟩,⟨⟨Z289,(R Z5051 u120 120),Z289,Z289⟩,⟨Z1210,(R Z5756 u107 107),Z1210,Z1210⟩,⟨(R (R Z2585 u54 54) u58 58),Z7096,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5178 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6178,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2945 57),Z7440,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4203⟩,⟨⟨(R u12 Z770 12),(R (R Z5365 u90 90) u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6727,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z3385,Z4431⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4912 u84 84) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5560 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2212 u47 47),Z6909,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3707⟩,⟨⟨(R u71 Z325 71),(R (R Z5078 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),(R Z5803 u107 107),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2665,Z7158,Z2665,Z2665⟩,(R Z4062 u91 91)⟩,⟨⟨(R u12 Z554 12),(R Z5216 u91 91),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1640,Z6398,Z1640,Z1640⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7568,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5394 u90 90) u109 109) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6752,Z1879,Z1879⟩,Z3458,Z4539⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4948 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z5611,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6967,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3756⟩,⟨⟨(R u71 Z363 71),(R (R Z5100 u84 84) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1401,(R Z5857 u120 120),Z1401,Z1401⟩,⟨Z2764,Z7219,Z2764,Z2764⟩,(R Z4111 u120 120)⟩,⟨⟨Z620,(R (R Z5289 u109 109) u120 120),Z620,Z620⟩,⟨(R u65 Z1700 65),Z6502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z3204 126),Z7639,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4303 u90 90) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5427 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1956,Z6793,Z1956,Z1956⟩,Z3530,(R (R Z4592 u107 107) u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5012 u107 107),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5648,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2512 57),Z7047,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩,⟨⟨(R u65 Z428 65),(R (R Z5149 u84 84) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6014,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2848,Z7283,Z2848,Z2848⟩,(R Z4152 u84 84)⟩,⟨⟨Z687,(R (R Z5325 u90 90) u91 91),Z687,Z687⟩,⟨(R u100 Z1752 100),Z6638,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z3328,Z7755,Z3328,Z3328⟩,(R Z4356 u91 91)⟩,⟨⟨Z972,(R (R Z5464 u91 91) u107 107),Z972,Z972⟩,⟨(R u7 Z1993 7),Z6832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3575,(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4714,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,(R (R Z5506 u91 91) u120 120),Z1058,Z1058⟩,⟨(R (R Z2159 u46 46) u58 58),Z6892,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3651⟩,⟨⟨Z295,(R (R Z5058 u84 84) u91 91),Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5766 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u116 Z2599 116),Z7102,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3863⟩,⟨⟨(R u12 Z503 12),(R Z5183 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1574,Z6294,Z1574,Z1574⟩,⟨(R u121 Z2949 121),Z7494,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4231⟩,⟨⟨(R u112 Z800 112),(R (R Z5373 u90 90) u107 107),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u100 Z1853 100),Z6734,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3425,Z4450⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4917 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5573,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2245,Z6918,Z2245,Z2245⟩,Z3713⟩,⟨⟨(R u7 Z335 7),(R (R Z5083 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1349,(R (R Z5808 u107 107) u120 120),Z1349,Z1349⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7176,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z4071⟩,⟨⟨(R u12 Z558 12),Z5233,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6418,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4276 u90 90)⟩,⟨⟨Z864,(R (R Z5405 u90 90) u120 120),Z864,Z864⟩,⟨(R (R Z1921 u103 103) u109 109),Z6760,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3498,Z4547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4956 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5619 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2391 126),Z6988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3778⟩,⟨⟨(R u71 Z367 71),(R (R Z5118 u84 84) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1405,Z5864,Z1405,Z1405⟩,⟨(R Z2770 u125 125),Z7227,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4116⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5305,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1712,Z6530,Z1712,Z1712⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7690,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩,(R Z4316 u91 91)⟩,⟨⟨Z921,(R Z5433 u91 91),Z921,Z921⟩,⟨Z1968,Z6799,Z1968,Z1968⟩,Z3545,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5018 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5719 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2535 121),Z7068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824⟩,⟨⟨Z440,(R Z5155 u84 84),Z440,Z440⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨(R u127 Z2862 127),Z7310,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4167 u84 84)⟩,⟨⟨(R Z699 u94 94),(R Z5336 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1758,Z6698,Z1758,Z1758⟩,Z3351,(R Z4363 u91 91)⟩,⟨⟨Z978,(R Z5471 u91 91),Z978,Z978⟩,⟨(R Z2053 u36 36),Z6844,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3593,Z4679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z992 u52 52),(R (R Z5479 u91 91) u107 107),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6869,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,Z3611⟩,⟨⟨Z247,(R Z5025 u107 107),Z247,Z247⟩,⟨Z1193,(R Z5740 u120 120),Z1193,Z1193⟩,⟨(R u121 Z2550 121),Z7078,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3835⟩,⟨⟨Z473,(R (R (R Z5162 u84 84) u107 107) u120 120),Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),Z6114,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2886 64),Z7358,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R u7 Z707 7),(R (R Z5343 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),Z6717,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3372,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4724 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R Z5539 u120 120),Z1074,Z1074⟩,⟨Z2177,Z6897,Z2177,Z2177⟩,Z3677⟩,⟨⟨(R u7 Z314 7),(R Z5068 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z5783 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2632,Z7131,Z2632,Z2632⟩,Z3881⟩,⟨⟨(R u12 Z547 12),(R (R Z5190 u84 84) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u127 Z1594 127),Z6350,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2956 121),Z7508,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4244 u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z5380 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),Z6739,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3437,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4931,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5582,Z1114,Z1114⟩,⟨(R u112 Z2280 112),Z6926,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3722⟩,⟨⟨(R u7 Z340 7),(R (R Z5092 u84 84) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1365,(R (R Z5825 u109 109) u120 120),Z1365,Z1365⟩,⟨(R (R Z2741 u54 54) u61 61),Z7202,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u12 Z563 12),Z5271,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u1 Z1672 1),Z6446,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7592,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4291 u90 90)⟩,⟨⟨Z885,(R (R Z5412 u90 90) u120 120),Z885,Z885⟩,⟨Z1928,Z6773,Z1928,Z1928⟩,Z3508,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4974,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5627 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7038,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3786⟩,⟨⟨(R u1 Z398 1),(R (R Z5139 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1410 12),Z5978,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2815 126),Z7261,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨Z657,(R (R Z5314 u90 90) u91 91),Z657,Z657⟩,⟨(R Z1735 u36 36),Z6554,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7701,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨Z943,(R Z5439 u91 91),Z943,Z943⟩,⟨Z1974,Z6808,Z1974,Z1974⟩,Z3564,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4699 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z5494 u91 91),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6885,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3633⟩,⟨⟨Z270,(R Z5044 u120 120),Z270,Z270⟩,⟨Z1200,Z5748,Z1200,Z1200⟩,⟨Z2570,Z7086,Z2570,Z2570⟩,Z3841⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5168 u84 84) u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6142,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7412,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5350 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1794 100),Z6723,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3380,Z4415⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4907 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5554 u107 107),Z1079,Z1079⟩,⟨Z2188,Z6904,Z2188,Z2188⟩,Z3691⟩,⟨⟨(R u71 Z318 71),(R (R Z5074 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5793 u107 107) u109 109) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u116 Z2645 116),Z7146,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u12 Z551 12),(R (R Z5205 u90 90) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u64 Z1616 64),Z6374,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2963 121),Z7517,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5387 u90 90) u107 107) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6749,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3454,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4943 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z5606,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6946,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3738⟩,⟨⟨(R u7 Z344 7),(R (R Z5097 u84 84) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u12 Z1397 12),(R Z5833 u109 109),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2757,Z7211,Z2757,Z2757⟩,Z4104⟩,⟨⟨(R u12 Z569 12),(R Z5280 u107 107),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u65 Z1694 65),Z6466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z3106 116),Z7614,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4299 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5421 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6782,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3517,Z4582⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4989,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1158 71),Z5641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7042,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3805⟩,⟨⟨(R u65 Z422 65),(R (R Z5145 u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u12 Z1414 12),Z6002,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2825,Z7274,Z2825,Z2825⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5321 u90 90) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1749 100),Z6614,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z3318,Z7743,Z3318,Z3318⟩,(R Z4350 u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5460 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z6818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3570,(R (R Z4639 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,(R Z5501 u91 91),Z1051,Z1051⟩,⟨Z2136,Z6889,Z2136,Z2136⟩,Z3645⟩,⟨⟨Z292,Z5052,Z292,Z292⟩,⟨Z1222,(R (R Z5758 u107 107) u120 120),Z1222,Z1222⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7097,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨Z493,(R Z5179 u84 84),Z493,Z493⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨(R u57 Z2946 57),Z7479,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4211⟩,⟨⟨(R Z782 u48 48),(R Z5368 u90 90),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u100 Z1849 100),Z6731,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z3388,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4913 u84 84) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1099 u54 54),(R Z5561 u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2213,Z6911,Z2213,Z2213⟩,Z3708⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5804 u107 107) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u116 Z2694 116),Z7159,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u12 Z555 12),(R (R Z5219 u91 91) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1649,Z6402,Z1649,Z1649⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7578,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5395 u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z6753,Z1894,Z1894⟩,Z3472,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4949 u90 90) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),Z5612,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6972,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3763⟩,⟨⟨(R u71 Z364 71),(R (R Z5112 u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u12 Z1402 12),Z5858,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2766 u125 125),Z7220,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4112 u120 120)⟩,⟨⟨Z631,(R Z5290 u109 109),Z631,Z631⟩,⟨(R u65 Z1701 65),Z6506,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z3205 126),Z7643,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4306 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5428 u91 91) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,Z6794,Z1957,Z1957⟩,Z3531,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5013 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5650 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),Z7049,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3818⟩,⟨⟨(R u65 Z430 65),(R Z5151 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6026,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2849 u63 63),Z7289,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z689,(R Z5329 u90 90),Z689,Z689⟩,⟨(R u100 Z1753 100),Z6650,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z3335,Z7759,Z3335,Z3335⟩,(R (R Z4358 u91 91) u120 120)⟩,⟨⟨Z973,(R Z5467 u91 91),Z973,Z973⟩,⟨(R u7 Z1996 7),Z6833,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3579,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,(R Z5518 u120 120),Z1064,Z1064⟩,⟨(R Z2160 u58 58),Z6893,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3663⟩,⟨⟨Z296,(R Z5063 u84 84),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),Z5774,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u116 Z2602 116),Z7103,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3864⟩,⟨⟨Z519,(R (R Z5184 u84 84) u120 120),Z519,Z519⟩,⟨(R Z1578 u63 63),Z6306,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2951 121),Z7495,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4235⟩,⟨⟨(R u112 Z804 112),(R Z5376 u90 90),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6735,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z3427,Z4451⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4918 u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R Z5574 u120 120),Z1103,Z1103⟩,⟨(R u12 Z2246 12),Z6919,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3715⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R Z5809 u107 107),Z1352,Z1352⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7188,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4080⟩,⟨⟨(R u12 Z559 12),(R Z5244 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6422,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z3022 57),Z7588,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z875,(R Z5406 u90 90),Z875,Z875⟩,⟨(R Z1922 u109 109),Z6764,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3501,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4957 u91 91) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5620 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2393 126),Z6993,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3780⟩,⟨⟨(R u71 Z368 71),(R (R Z5119 u84 84) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u12 Z1406 12),(R Z5866 u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2771 u125 125),Z7234,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5307 u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1720,Z6538,Z1720,Z1720⟩,⟨(R u127 Z3255 127),Z7691,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4318 u91 91)⟩,⟨⟨Z926,(R (R Z5434 u91 91) u107 107),Z926,Z926⟩,⟨Z1969,Z6800,Z1969,Z1969⟩,Z3546,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5019,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5720 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2538 121),Z7069,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3825⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1461,Z6062,Z1461,Z1461⟩,⟨Z2864,Z7320,Z2864,Z2864⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z701 u94 94),(R (R Z5337 u90 90) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,Z6713,Z1763,Z1763⟩,Z3352,(R Z4364 u91 91)⟩,⟨⟨Z981,(R (R Z5475 u91 91) u107 107),Z981,Z981⟩,⟨(R (R Z2055 u36 36) u48 48),Z6852,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,Z3594,(R Z4683 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23272 ok23272)
