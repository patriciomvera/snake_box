import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 5903651732698609958920) (lf 90117)) (node (lf 7084274890716363292816) (lf 1026938371845161046) (lf 7305766425083811184672) (lf 7084274890716363292816)) (node (lf 55531042021443) (lf 8855446047466539712540) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 7527172404258653405242) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 918817895927611416) (lf 7674521151578461880332) (lf 352267)) (node (lf 129204361715875) (lf 900803493189976088) (lf 7453340383171314171946) (lf 129204361715875)) (node (lf 8560226109437932765320) (lf 1053952271081603112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411962027) (lf 8043735284817523802176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 128652189450280) (lf 10334978068) (lf 1543675923)) (node (lf 132504104607919) (lf 8855355973274968883224) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 7896071249239915102252) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 8855464086054305038408) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073868947) (lf 963875882433953856) (lf 7231916392896497319958) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 8043600157037493141532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6107521051) (lf 7822284278442500816950) (lf 6107521051) (lf 6107521051)) (node (lf 3211559) (lf 8634058128869695373398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3285391) (lf 6272640657369000624136) (lf 1335435)) (node (lf 12013854883) (lf 1053962168901124186) (lf 6494019616045590200356) (lf 12013854883)) (node (lf 117111478853765) (lf 981879282806915112) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8043735281518988918842) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 85771235426332) (lf 7231844329804901122060) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 8043555118842196099096) (lf 111062486171696) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 1053958868151468072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 8486484164185122619456) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981044251920580612) (lf 1008900883591462956) (lf 11140382740) (lf 10182981044251920580612)) (node (lf 1466531) (lf 8412724187497681911832) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 8043699245025388494892) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195139) (lf 8855401037858544992332) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575436) (lf 954873081225707592) (lf 111060741341206) (lf 87971467575436)) (node (lf 96111964126363120197550110) (lf 7379562406379015110684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794709) (lf 7822338321638029361206) (lf 794709) (lf 794709)) (node (lf 3522861) (lf 8855446081551400173658) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 104462731952136) (lf 4630814725)) (node (lf 15369281669) (lf 1053967666459263076) (lf 114360215797796) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 1053942375476805672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 8486511182484352008250) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 7010555458514021908492) (lf 1433739)) (node (lf 3154468903) (lf 7527109335172172431384) (lf 127556906319946) (lf 3154468903)) (node (lf 112713566560397) (lf 1053967664244621352) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 8855491103254022799424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6715326495144419672198) (lf 981884783653765174) (lf 13556596756) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 819740897712603164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698602707) (lf 8265105209906579554348) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 8634112166567665778764) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1117002668079775816) (lf 1044923084815204378) (lf 10671579287)) (node (lf 1441187619047604256) (lf 8486403079600620503068) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025162911) (lf 8265105215404137693238) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 9150621011627589025888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 702645113813434392) (lf 675616911396077580) (lf 1630343)) (node (lf 26940786663461) (lf 6862891440528599253016) (lf 107763280150566) (lf 26940786663461)) (node (lf 44535120453701) (lf 954868679756480552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465828) (lf 7896107289032050409536) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5435957257) (lf 109960491499560) (lf 693636807732150292) (lf 5435957257)) (node (lf 1450033) (lf 8855301930079440338968) (lf 1044949475913236548) (lf 1450033)) (node (lf 14027448519) (lf 8486322023603420708908) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 8043744296414825070664) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 101715631349897) (lf 981886982677020730) (lf 87970996813846) (lf 101715631349897)) (node (lf 12953526455) (lf 7379472334386467536924) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 8634103141776224976940) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 8486511196778003169364) (lf 3277079) (lf 3277079))) (node (node (lf 88521357631641) (lf 963886877550231636) (lf 6272631663363885400096) (lf 88521357631641)) (node (lf 4765294659) (lf 8634031075386093895708) (lf 4765294659) (lf 4765294659)) (node (lf 15101313232) (lf 8634103147273783115830) (lf 15101313232) (lf 15101313232)) (node (lf 3195211) (lf 6493884492663606050824) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 84671522357256) (lf 286739)) (node (lf 8265006124671624741008) (lf 1053959969877868630) (lf 7674737335355692335136) (lf 8265006124671624741008)) (node (lf 55531042086981) (lf 9150611967044938924060) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 8855337977568157040698) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 981868290710913048) (lf 6272586616372495335436) (lf 1400971)) (node (lf 8633859947400709554314) (lf 981868287690604568) (lf 108863060230186) (lf 8633859947400709554314)) (node (lf 1663051) (lf 963882476215304232) (lf 1663051) (lf 1663051)) (node (lf 1974507) (lf 8634031095177303195712) (lf 1974507) (lf 1974507))) (node (node (lf 5570256915) (lf 136348770959400) (lf 101165807435796) (lf 5570256915)) (node (lf 132504104607889) (lf 8412670144302153367576) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 8486367059599694495788) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040040) (lf 9150639012831959007304) (lf 2040040) (lf 2040040))) (node (node (lf 8043618171440365453450) (lf 1026926277217255488) (lf 12349259798) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8855256896282189807644) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8412580088802280210486) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 8634085150467459645526) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3441009) (lf 91268592222216) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1117012563684425818) (lf 93469494558756) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1053936877918584872) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 8634031091878768312378) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6346382602072256233604) (lf 837755296490422279) (lf 87970325725196) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 8855211858086892765208) (lf 122057602613296) (lf 95119232770189)) (node (lf 1679437) (lf 1053959967663112232) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 8412724209487914467392) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 47830433718291) (lf 1080958477897957420) (lf 11408850964) (lf 47830433718291)) (node (lf 12282388627) (lf 9150593950447406153752) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966672) (lf 8633995055385167888428) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3449251) (lf 8486484170782192386124) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 981894679258415176) (lf 122055857782806) (lf 2214846487)) (node (lf 12953575611) (lf 8265006121918684200988) (lf 12953575611) (lf 12953575611)) (node (lf 696349) (lf 8486421108292781178934) (lf 696349) (lf 696349)) (node (lf 3309873) (lf 8855464095949909688410) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1044942874816839688) (lf 11074117765)) (node (lf 30239724216359) (lf 1053968765970890854) (lf 7010528451209908797478) (lf 30239724216359)) (node (lf 118211393167559) (lf 918836583665713192) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166769830) (lf 8486529196882861523002) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695879) (lf 1053928084040663068) (lf 909828289194442764) (lf 1695879)) (node (lf 7449600047) (lf 8264979098121896673304) (lf 1900728) (lf 7449600047)) (node (lf 14027432077) (lf 1080990361923141672) (lf 14027432077) (lf 14027432077)) (node (lf 202317723713584) (lf 8043699260418551283784) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7896026205551422750854) (lf 1053942377423388726) (lf 15972810772) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 918820090991149084) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 8265123224305089069100) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 8265105231896812109908) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 981896878281670732) (lf 7305649328194964455450) (lf 14966579351)) (node (lf 1441187619047604256) (lf 7822338307344378200092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070935) (lf 8855401025763917086774) (lf 14967070935) (lf 14967070935)) (node (lf 3473729) (lf 8855473108646722584676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605864921497911300) (lf 83565568262155) (lf 855760899175251980) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 7822122132363240767512) (lf 114360350015526) (lf 1333091880732508196)) (node (lf 1477224663142154308) (lf 1026926274868150312) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1117024664621449416) (lf 8855337980866691924032) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731940489) (lf 116557561364520) (lf 101165136265236) (lf 9731940489)) (node (lf 62125695672361) (lf 8043681219631762702360) (lf 1044946177512521798) (lf 62125695672361)) (node (lf 14966972619) (lf 7084387488397454164012) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 9150548940839411433544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101165338640520) (lf 1008908580441292858) (lf 6493992586751244533782) (lf 101165338640520)) (node (lf 136902151184567) (lf 8043555121041219354652) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631447) (lf 9150620983040286703660) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490073) (lf 8634103163766457532500) (lf 3490073) (lf 3490073))) (node (node (lf 123705863954585) (lf 1008922873824018516) (lf 6494001599448057430048) (lf 123705863954585)) (node (lf 13356277955) (lf 8412679153700431380508) (lf 13356277955) (lf 13356277955)) (node (lf 15101198496) (lf 9150620988537844842550) (lf 15101198496) (lf 15101198496)) (node (lf 3342673) (lf 76974940848136) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 828750301493461000) (lf 1138821)) (node (lf 2885984291) (lf 1117010364661170262) (lf 122056528871456) (lf 2885984291)) (node (lf 117111478853827) (lf 9150666010240467468316) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 8043699252721969889338) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42334217674757) (lf 1026904286984699928) (lf 7231817308207136849932) (lf 42334217674757)) (node (lf 1417261) (lf 1080947480969150488) (lf 855785096081817648) (lf 1417261)) (node (lf 58829979623499) (lf 1035940071326973992) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974501) (lf 8265105220901695832128) (lf 1974501) (lf 1974501))) (node (node (lf 12013756563) (lf 864785695515344940) (lf 909815090625380372) (lf 12013756563)) (node (lf 1080969475564880016) (lf 8265105198911463276568) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709085556937) (lf 7822320301741961707564) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040845503) (lf 8412670172889455689804) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236557) (lf 1035933476740448320) (lf 1044939577221431318) (lf 18143888236557)) (node (lf 104466155389082) (lf 7527109337371195686940) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244826) (lf 7527172402059630149686) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195179) (lf 9150611998930776129622) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 93467615510536) (lf 1409359877)) (node (lf 55528088969221) (lf 1035951066443415563) (lf 96768029491236) (lf 55528088969221)) (node (lf 8412670170696942895236) (lf 864791188308672552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608643271) (lf 8265105217603160948794) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046286980775231620) (lf 900805692213133323) (lf 90169349013516) (lf 7527046286980775231620)) (node (lf 11879686309) (lf 7527091320773662916632) (lf 909834889216999492) (lf 11879686309)) (node (lf 5167996997) (lf 1026940568519524392) (lf 5167996997) (lf 5167996997)) (node (lf 132507192058063) (lf 9150593972437638709312) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47832446984211) (lf 864791193341919286) (lf 1507348) (lf 47832446984211)) (node (lf 12349489316) (lf 9150611964845915668504) (lf 12349489316) (lf 12349489316)) (node (lf 5839167571) (lf 8043735273822407524396) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 8412724216084984234060) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1008916277022687304) (lf 6125039693076896153626) (lf 6375596059)) (node (lf 12819325111) (lf 8855301932278463594524) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 8043735279319965663286) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 9150621008329054142554) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 83571943604235) (lf 111059801817096) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1117019160485757030) (lf 7305703377987562766374) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 1008908577555300392) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659657) (lf 8634112156672061128762) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 107761535320076) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 8855274908481676066840) (lf 108864402407486) (lf 16040468655)) (node (lf 5436465227) (lf 1117024657037197352) (lf 5436465227) (lf 5436465227)) (node (lf 16175194289) (lf 9150503904843137646664) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143619768329) (lf 1080963975456096310) (lf 6272586621870053474326) (lf 18143619768329)) (node (lf 105015642841255) (lf 1008892084880736284) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531270608053633044) (lf 8855419034664868462636) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 9150548947436481200212) (lf 3326223) (lf 3326223))) (node (node (lf 35736342732825) (lf 1026932874555457612) (lf 7010528444612839030810) (lf 35736342732825)) (node (lf 106115691323553) (lf 8486421093999130017820) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967038159) (lf 8634058111277509328950) (lf 14967038159) (lf 14967038159)) (node (lf 3162439) (lf 9150666049822886068324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 684626317392527492) (lf 819738704125280280) (lf 936825693675880460) (lf 684626317392527492)) (node (lf 32438613270563) (lf 8486204919017992585240) (lf 1071984265803972646) (lf 32438613270563)) (node (lf 128107132035271) (lf 1116998268757737512) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630363545429098570) (lf 8043699256020504772672) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 119856096297000) (lf 720660604922314772) (lf 10805715081)) (node (lf 62125695639569) (lf 8633977029991542095896) (lf 15570878534) (lf 62125695639569)) (node (lf 16040845519) (lf 8264979109117012951084) (lf 16040845519) (lf 16040845519)) (node (lf 15168323762) (lf 8855419050058031251528) (lf 15168323762) (lf 15168323762))) (node (node (lf 50031738724379) (lf 1080966174210916410) (lf 828753600967917590) (lf 50031738724379)) (node (lf 16711622809) (lf 8633850931400998748188) (lf 16711622809) (lf 16711622809)) (node (lf 122060220809366) (lf 7822257256844736544822) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293467) (lf 8855473099850629562452) (lf 3293467) (lf 3293467))) (node (node (lf 123705863938201) (lf 1035944469373550603) (lf 6494019613846566944800) (lf 123705863938201)) (node (lf 13624729795) (lf 8412697168098940895260) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 7527136375461634375738) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 101164196724744) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 6493992579054663139336) (lf 1204359)) (node (lf 11476967587) (lf 1035947770123173978) (lf 828753601907441700) (lf 11476967587)) (node (lf 117111747322053) (lf 900814488306286632) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 8633995063081749282874) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 1080947482513244184) (lf 6051252709085342334988) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 107763951239216) (lf 26941055082509)) (node (lf 129207314784459) (lf 963886874261880872) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876141) (lf 8855401031261475225664) (lf 1876141) (lf 1876141))) (node (node (lf 46731190542357) (lf 954857688062918700) (lf 765702099425329172) (lf 46731190542357)) (node (lf 3691405347) (lf 8486484142194890063896) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556881) (lf 8855337969871575646252) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973728446) (lf 9150539935839179931724) (lf 15973728446) (lf 15973728446))) (node (node (lf 2214830101) (lf 1080969473014235200) (lf 1044942875756363798) (lf 2214830101)) (node (lf 35738356244535) (lf 8412553052910864777244) (lf 35738356244535) (lf 35738356244535)) (node (lf 794715) (lf 8265042165009354391606) (lf 794715) (lf 794715)) (node (lf 3375405) (lf 9150666042126304673878) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1044931879700398088) (lf 2483134469)) (node (lf 11611185315) (lf 1117015861950873696) (lf 7305766427282834440228) (lf 11611185315)) (node (lf 56630687899719) (lf 981884780365135912) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 8265123232001670463546) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 954848892238331932) (lf 7010528436916257636364) (lf 1302673)) (node (lf 1433647) (lf 8855256894083166552088) (lf 13289062470) (lf 1433647)) (node (lf 114912724082885) (lf 1026943867054456872) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 9150611986836148224064) (lf 16040943823) (lf 16040943823))) (node (node (lf 118207768879251) (lf 954863185621057590) (lf 936856480001851412) (lf 118207768879251)) (node (lf 1499191) (lf 8855491081263790243864) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 8634031084182186917932) (lf 14430150867) (lf 14430150867)) (node (lf 3260681) (lf 9150593979034708475980) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1053952273028038728) (lf 7231844337501482516506) (lf 10805829787)) (node (lf 12819292319) (lf 7896107269240841109532) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 8634031089679745056822) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 8486529217773582450784) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 109960223064075) (lf 122054918258696) (lf 581639)) (node (lf 819750800901554310) (lf 1117024658312331376) (lf 8781442903887011250214) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 1080966172666970152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 9150639005135377612858) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473613) (lf 100064886702120) (lf 114358605185036) (lf 3288473613)) (node (lf 12819226791) (lf 8043645190834743672856) (lf 108864805060676) (lf 12819226791)) (node (lf 5302214727) (lf 7822239236948668891180) (lf 5302214727) (lf 5302214727)) (node (lf 16175145169) (lf 8412670170690432434248) (lf 16175145169) (lf 16175145169))) (node (node (lf 1261025489527685128) (lf 900822189115768890) (lf 8191048005539336503318) (lf 1261025489527685128)) (node (lf 855785096552530070) (lf 1116978477548240924) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14295908548) (lf 8634085127377715462188) (lf 14295908548) (lf 14295908548)) (node (lf 3277077) (lf 8634058127770183745620) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293657) (lf 1080976069815566412) (lf 8191210137324945391642) (lf 53330676293657)) (node (lf 106115624272032) (lf 8043735265026314502172) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 8634085132875273601078) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 5682227753418909384712) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900803498022609030) (lf 837753102903230488) (lf 6272568601973985820684) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 774702701744554008) (lf 1044931881982099498) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 981894675969933352) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943843) (lf 8633995066380284166208) (lf 16040943843) (lf 16040943843))) (node (node (lf 14027071633) (lf 126452897726504) (lf 855768595756695572) (lf 14027071633)) (node (lf 91882494649641645491191824) (lf 8043699234030272217112) (lf 15570960464) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 9150422824656682041388) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 8634085142770878251080) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194837147) (lf 918839886160166976) (lf 7453250300183650320406) (lf 120407194837147)) (node (lf 34638576050203) (lf 7379517370382741323804) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 8855274924974350483510) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 9150666041026793046100) (lf 3277089) (lf 3277089))) (node (node (lf 106113677861009) (lf 1117009265149542484) (lf 96767761055776) (lf 106113677861009)) (node (lf 15235375299) (lf 9150566931048665137180) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 8412580091001303466042) (lf 15772459235) (lf 15772459235)) (node (lf 3342687) (lf 6124994647185017716744) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 6051225685288554807304) (lf 155653)) (node (lf 8264866511433774596240) (lf 1035945571099918422) (lf 104464342564896) (lf 8264866511433774596240)) (node (lf 46734412161093) (lf 9150593952646429409308) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 7822320309438543102010) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 954846692946640920) (lf 82472767504396) (lf 614411)) (node (lf 129205167055019) (lf 918817891967893528) (lf 8781505956480817807402) (lf 129205167055019)) (node (lf 1044945627757707400) (lf 1080973869248479272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411765419) (lf 8265096213702441074752) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 131950455947304) (lf 738678302235164692) (lf 1812111379)) (node (lf 106114751766673) (lf 9150503878454858579992) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 8043645201829859950636) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 9150611991234194735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 6862900449933387776138) (lf 981890280943468608) (lf 96767089967126) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 8264961085922410414108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 7896071254737473241142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 8855419057754612645974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3309935) (lf 6494001586253917896712) (lf 1597579)) (node (lf 15235080355) (lf 1080983766396960858) (lf 7010528450110397169700) (lf 15235080355)) (node (lf 125907571875973) (lf 1008900880973791272) (lf 125907571875973) (lf 125907571875973)) (node (lf 1044961022799544484) (lf 8265096210403906191418) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 95118293049477) (lf 774704907143184412) (lf 7305631306099873546252) (lf 95118293049477)) (node (lf 97318390292645) (lf 8264916047727113371672) (lf 1044946176036126768) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1080980466318344232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929871) (lf 8634058116775067467840) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182981046451145187332) (lf 1026915282100977708) (lf 127554489204756) (lf 10182981046451145187332)) (node (lf 1466515) (lf 8486511163792654336024) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 8265060173910305767468) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227907) (lf 9150548943038434689100) (lf 3227907) (lf 3227907))) (node (node (lf 10537353356) (lf 954873081494143048) (lf 1044946174291296278) (lf 10537353356)) (node (lf 11732417495893667069982) (lf 7527136358968959959068) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794701) (lf 8043699250522946633782) (lf 794701) (lf 794701)) (node (lf 3178801) (lf 9150593986731289870426) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 7453367386077380771848) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1080989263955099748) (lf 1044949473765752868) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 1080963973643681832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999238) (lf 8634085135074296856634) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 96766418878476) (lf 1695883)) (node (lf 4228243499) (lf 7822257240352062128152) (lf 13960151120) (lf 4228243499)) (node (lf 13758980237) (lf 1080989262411497512) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 9150639008433912496192) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 1008906381149601846) (lf 13959299092) (lf 7895918115861830975622)) (node (lf 11437512784544503578646) (lf 837755296490520604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134467) (lf 8412679162496524402732) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 9150621000632472748108) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 954875280248963148) (lf 6272631660065350516762) (lf 12819095707)) (node (lf 175926223028272) (lf 8633977032190565351452) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 8412679167994082541622) (lf 15101321423) (lf 15101321423)) (node (lf 3375425) (lf 8855491120846208843872) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 702645114081869848) (lf 738667307118788620) (lf 40134926082057)) (node (lf 22542605918217) (lf 7084252369413516525592) (lf 108862791794726) (lf 22542605918217)) (node (lf 40136939708425) (lf 963875879145439272) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 8043681241621995257920) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288604689) (lf 112159246352424) (lf 720658405899026452) (lf 3288604689)) (node (lf 35737416622121) (lf 9150449835259330035736) (lf 122058944790596) (lf 35737416622121)) (node (lf 14966989007) (lf 8633895976193365557292) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 8265105225299742343240) (lf 974947) (lf 974947))) (node (node (lf 828750302635278472) (lf 1008908577555300359) (lf 1044923084546768918) (lf 828750302635278472)) (node (lf 12416639129) (lf 7527046286976412385308) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248672326) (lf 8855464070661142249516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293463) (lf 8634085149367948017748) (lf 3293463) (lf 3293463))) (node (node (lf 106113677910173) (lf 963886877818667092) (lf 6493992592248802672672) (lf 106113677910173)) (node (lf 5033730115) (lf 8855392004271011168284) (lf 5033730115) (lf 5033730115)) (node (lf 15101313184) (lf 8855464076158700388406) (lf 15101313184) (lf 15101313184)) (node (lf 3342667) (lf 7231754255613330292744) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 6051252706886319079432) (lf 548899)) (node (lf 8265006124671490523280) (lf 1080981567373705302) (lf 108862389141536) (lf 8265006124671490523280)) (node (lf 55531042021381) (lf 9150620974244193681436) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 9150485882748046737466) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 981868290979348504) (lf 6493947545257412608012) (lf 1663115)) (node (lf 8633913991695816810634) (lf 1008889885857480728) (lf 1044943976610185258) (lf 8633913991695816810634)) (node (lf 50033081294923) (lf 981896874993221672) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925349) (lf 8855392024062220468288) (lf 1925349) (lf 1925349))) (node (node (lf 10403111059) (lf 819749699241558060) (lf 855771894291628052) (lf 10403111059)) (node (lf 864788446912544912) (lf 8634031073187070640152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 8633941012189639344172) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712007864) (lf 9150666034429723279432) (lf 16712007864) (lf 16712007864))) (node (node (lf 8043618172539877081226) (lf 1026926277485690944) (lf 127555698081814) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 9150404801462079504412) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 8633941017687197483062) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 9150593984532266614870) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 1044926382142177288) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1026943869403299936) (lf 1044928583044513828) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1080958476085461032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219110) (lf 8855392020763685584954) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 6272631652368769122316) (lf 7526974222789667537028)) (node (lf 11611234469) (lf 9150359763266782461976) (lf 15570698288) (lf 11611234469)) (node (lf 44535388921925) (lf 1080981565829988392) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 8486511185782886891584) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 30238650343447) (lf 1116987274916986924) (lf 101166881308692) (lf 30238650343447)) (node (lf 12550824099) (lf 8486529178191163850776) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 8855355984270085161004) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3482023) (lf 8634058123372137234508) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 1008916274136809479) (lf 15570485270) (lf 4228128799)) (node (lf 12953575607) (lf 8412580074508629049372) (lf 12953575607) (lf 12953575607)) (node (lf 630813) (lf 8633995060882726027318) (lf 630813) (lf 630813)) (node (lf 3359031) (lf 9150612001129799385178) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 108860778528776) (lf 13221601413)) (node (lf 56628540153895) (lf 1080990363466727526) (lf 7453250308979743342630) (lf 56628540153895)) (node (lf 127007486189767) (lf 954865381221548072) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 8634103149472806371386) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 1080949681536499740) (lf 936849886958714892) (lf 1433759)) (node (lf 11879702699) (lf 8412553050711841521688) (lf 15973417070) (lf 11879702699)) (node (lf 13758931085) (lf 1117019159478976552) (lf 13758931085) (lf 13758931085)) (node (lf 202317723467824) (lf 8265060189303468556360) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1253401) (lf 1053942375476805643) (lf 5903651740395191353366) (lf 1253401)) (node (lf 105015777091751) (lf 954848888546983964) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 8412697176895033917484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 8412679184486756958292) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 1008918475777507404) (lf 6272640667264605274138) (lf 14966841503)) (node (lf 175926222913568) (lf 8043699236229295472668) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245099679) (lf 8265123229802647207990) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522881) (lf 9150621013826612281444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432581) (lf 83572212170776) (lf 882782497342128140) (lf 84122371432581)) (node (lf 1333091880732491784) (lf 8043483061248158040088) (lf 1044949473899970598) (lf 1333091880732491784)) (node (lf 1477224663142137864) (lf 1035933474257109032) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1925227) (lf 9150485886046581620800) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 117656804573224) (lf 855766396733407252) (lf 10805715085)) (node (lf 62126769446957) (lf 8265042148516679974936) (lf 114362497499206) (lf 62126769446957)) (node (lf 16040714443) (lf 7527109346167288709164) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 8265123239698251857992) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 1026922978950807610) (lf 7305649325995941199894) (lf 828750302635278472)) (node (lf 136901614297241) (lf 8264916049926136627228) (lf 136901614297241) (lf 136901614297241)) (node (lf 118211661586583) (lf 8855491092258906521644) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162395) (lf 8855464092651374805076) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454623) (lf 1008922874092453972) (lf 7305658338692754096160) (lf 123708011454623)) (node (lf 13624713411) (lf 8855401011470265925660) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8855491097756464660534) (lf 1859683) (lf 1859683)) (node (lf 3342675) (lf 1044912088490803208) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 87970057289736) (lf 1204357)) (node (lf 2886000675) (lf 1008926172627337306) (lf 15570567200) (lf 2886000675)) (node (lf 125907571876035) (lf 819749693805658152) (lf 125907571876035) (lf 125907571876035)) (node (lf 195719848296484) (lf 8265060181606887161914) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 42334217805837) (lf 1035911486239457304) (lf 7305604284502109274124) (lf 42334217805837)) (node (lf 26941055131685) (lf 1116976278524985368) (lf 891813893100847152) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1053954470104891432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974477) (lf 8412679173491640680512) (lf 1974477) (lf 1974477))) (node (node (lf 14161240211) (lf 864785695783780396) (lf 936836688792256532) (lf 14161240211)) (node (lf 1080969475564863632) (lf 9150548914451132366872) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579145) (lf 8043681230626878980140) (lf 132505178579145) (lf 132505178579145)) (node (lf 1949918) (lf 8486457149184428113996) (lf 1949918) (lf 1949918))) (node (node (lf 2214830107) (lf 1053947874981527616) (lf 7453367393773962166294) (lf 2214830107)) (node (lf 102816283967642) (lf 7822257242551085383708) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489179290) (lf 7822320307239519846454) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 8634112172065223917654) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 828759097586614280) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 1053965467167572064) (lf 1044931881579446308) (lf 10773096719422698307588)) (node (lf 8412670172895966150788) (lf 900819985864507432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608643239) (lf 8412679170193105797178) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 900805696709787676) (lf 1044925282898968588) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 8264961083723387158552) (lf 936856486981271620) (lf 11879686285)) (node (lf 42336231399437) (lf 1053962166686400552) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 8486529200181396406336) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447049751) (lf 900819990092513334) (lf 15570763796) (lf 47832447049751)) (node (lf 1507506) (lf 8634112137980363456536) (lf 1507506) (lf 1507506)) (node (lf 6107603027) (lf 8265096202707324796972) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 8486511192379956658252) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1026930675263766600) (lf 6272613645666841002010) (lf 4228112407)) (node (lf 12819325103) (lf 9150449837458353291292) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 8265096208204882935862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 8855491117547673960538) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 85771235328007) (lf 114358336749576) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1080992562489983082) (lf 7674638259462424887334) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1026922976333217832) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 8855473085556978401338) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 94567060045864) (lf 1044942875085275148) (lf 1187857)) (node (lf 11745452199) (lf 9150422813661565763608) (lf 1044943977952362558) (lf 11745452199)) (node (lf 5436465223) (lf 7084369473998944649260) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 7896161336625625464904) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619751945) (lf 1116992772206690358) (lf 6493947550754970746902) (lf 18143619751945)) (node (lf 105015642841239) (lf 1026906483658653724) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295908548) (lf 9150566939844758159404) (lf 14295908548) (lf 14295908548)) (node (lf 3178773) (lf 8265123246295321624660) (lf 3178773) (lf 3178773))) (node (node (lf 53328528777241) (lf 1035940073541779532) (lf 855785094605422618) (lf 53328528777241)) (node (lf 106115288670369) (lf 8633995046589074866204) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967038111) (lf 8855419040162426601526) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 9150639029324633423974) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379382255801213173892) (lf 819738698689216523) (lf 9395404812) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 8633778871607937433624) (lf 828759099868315690) (lf 58827831877675)) (node (lf 128106595147913) (lf 918844280247222312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545429098538) (lf 8265060184905422045248) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 123154362794024) (lf 738675003700232212) (lf 11879456905)) (node (lf 62126769446929) (lf 8855337958876459368472) (lf 130855172161606) (lf 62126769446929)) (node (lf 8781650092566125297862) (lf 8412553061706957799468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 9150566955237920948296) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1080966174479351866) (lf 91269531746326) (lf 85231410240267290920763402)) (node (lf 136902151184537) (lf 8855211860285916020764) (lf 136902151184537) (lf 136902151184537)) (node (lf 118211594469526) (lf 8043618185729653817398) (lf 118211594469526) (lf 118211594469526)) (node (lf 3178785) (lf 9150621005030519259220) (lf 3178785) (lf 3178785))) (node (node (lf 106113677893777) (lf 1080980467862077524) (lf 7305676353091263610912) (lf 106113677893777)) (node (lf 14161600707) (lf 8486484144393913319452) (lf 14161600707) (lf 14161600707)) (node (lf 6778806307) (lf 7822284280641524072506) (lf 6778806307) (lf 6778806307)) (node (lf 3473755) (lf 9126969352) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 828752500516749320) (lf 1335431)) (node (lf 12013838499) (lf 1035947767908483083) (lf 7305658340891777351716) (lf 12013838499)) (node (lf 125907840344261) (lf 918828887084204072) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 8855355991966666555450) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136398098442) (lf 1116976279532273688) (lf 6125039685380314759180) (lf 81000834017453136398098442)) (node (lf 1351106279510458404) (lf 7379472332187444281368) (lf 1044942877501194288) (lf 1351106279510458404)) (node (lf 120410416439491) (lf 981901273039798312) (lf 120410416439491) (lf 120410416439491)) (node (lf 1679533) (lf 9150548936441364922432) (lf 1679533) (lf 1679533))) (node (node (lf 46730922074117) (lf 954857688331354156) (lf 792723697592205332) (lf 46730922074117)) (node (lf 3691405331) (lf 8634058094784834912280) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 9150485875051465343020) (lf 132506252353737) (lf 132506252353737)) (node (lf 15973728446) (lf 8043744298613848326220) (lf 15973728446) (lf 15973728446))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 108861718052886) (lf 88521223397517)) (node (lf 35738356244527) (lf 8633913981795782049820) (lf 35738356244527) (lf 35738356244527)) (node (lf 745557) (lf 8633977046484216512566) (lf 745557) (lf 745557)) (node (lf 3391789) (lf 8412724223781565628506) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 8781442887394336833544) (lf 4630618117)) (node (lf 15369281699) (lf 1117015862219309152) (lf 107763145932836) (lf 15369281699)) (node (lf 56630687883331) (lf 1008906378532012072) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 8412697184591615311930) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 963856091224653852) (lf 7453250294686092181516) (lf 1433745)) (node (lf 3288719403) (lf 9150404799263056248856) (lf 127556637884486) (lf 3288719403)) (node (lf 14027432139) (lf 1053965465221333032) (lf 14027432139) (lf 14027432139)) (node (lf 16040943791) (lf 8634112159970596012096) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782161559) (lf 954863185889493046) (lf 13153894420) (lf 118209782161559)) (node (lf 30239992635415) (lf 9150638986443679940632) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 8855392013067104190508) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 8486529206778466173004) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 1080973870792310856) (lf 7305631313796454940698) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 8043681221830785957916) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 8855392018564662329398) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522875) (lf 8634103170363527299168) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 117656804573195) (lf 15570370568) (lf 1122439)) (node (lf 1035923583015338118) (lf 702645107438092312) (lf 12349390886) (lf 1035923583015338118)) (node (lf 8486466157489772093574) (lf 1116994970222805032) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388489) (lf 9150666026733141884986) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957261) (lf 105562176487464) (lf 1044949472155140108) (lf 5435957261)) (node (lf 16040452263) (lf 8265006119719660945432) (lf 1044943978355015748) (lf 16040452263)) (node (lf 6375989319) (lf 8043600165833586163756) (lf 6375989319) (lf 6375989319)) (node (lf 16175145137) (lf 8634031099575349706824) (lf 16175145137) (lf 16175145137))) (node (node (lf 88520954929289) (lf 954865384644313146) (lf 1044919786011836438) (lf 88520954929289)) (node (lf 828762948696850582) (lf 6715389547731715719196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1745092) (lf 8855446056262632734764) (lf 1745092) (lf 1745092)) (node (lf 3162391) (lf 8855419056655101018196) (lf 3162391) (lf 3162391))) (node (node (lf 87045020344130017658339344) (lf 1080976070084001868) (lf 107762474844186) (lf 87045020344130017658339344)) (node (lf 106115624206496) (lf 8265096193911231774748) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510223393) (lf 8855446061760190873654) (lf 6510223393) (lf 6510223393)) (node (lf 3342663) (lf 5903588682303826657288) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 864774700399067160) (lf 6493929530858903093260) (lf 1138699)) (node (lf 102816082665643) (lf 819738698689347608) (lf 909828291207708714) (lf 102816082665643)) (node (lf 128107132035209) (lf 1008916274136809512) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 8855355995265201438784) (lf 16040943819) (lf 16040943819))) (node (node (lf 14027202705) (lf 126450682626059) (lf 882790193923571732) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 8265060162915189489688) (lf 130855843250256) (lf 91882494649641645491159056)) (node (lf 62127843418185) (lf 7379562415175108132908) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 8855446071655795523656) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 918839886428602432) (lf 93468555034646) (lf 102814874558611)) (node (lf 32439015923739) (lf 7527091322972686172188) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087627) (lf 9150422830154240180278) (lf 6376087627) (lf 6376087627)) (node (lf 3178789) (lf 8265123247394833252438) (lf 3178789) (lf 3178789))) (node (node (lf 123705863905425) (lf 981902375571374166) (lf 1044931881311010848) (lf 123705863905425)) (node (lf 8338874188302428700867) (lf 8412724189696705167388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 8633941019886220738618) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 828744803935240200) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 6272586614173472079880) (lf 286725)) (node (lf 8265006124671624773784) (lf 1035945568885194763) (lf 7305793446681575456800) (lf 8265006124671624773784)) (node (lf 55530505183301) (lf 8634103132980131954716) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 8043681238323460374586) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 954846693215076376) (lf 6051225687487578062860) (lf 1155211)) (node (lf 129205167022243) (lf 954846689523728408) (lf 107763548586026) (lf 129205167022243)) (node (lf 1044949476249747592) (lf 1117002666804314152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 129207851638955) (lf 8412670166292385923136) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 131950724382760) (lf 747685501624123412) (lf 1812127763)) (node (lf 132504104607917) (lf 8043735262827291246616) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553310987325458780586000) (lf 8265006130714777223212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 8855473093253559795784) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043492070650799079562) (lf 981890281211904064) (lf 1044931880639922198) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 8412535038512355262492) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 8043645207327418089526) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 9150566962934502342742) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3375473) (lf 828753600028393480) (lf 1335443)) (node (lf 12013887651) (lf 1080983766665396314) (lf 7305676355290286866468) (lf 12013887651)) (node (lf 125908377247941) (lf 1026915279751708712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8412670162993851039802) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 819740903148535836) (lf 7453205258689818394636) (lf 112710479093893)) (node (lf 97318390292621) (lf 8412490000317058220056) (lf 114361021104176) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 981902372551442472) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856929839) (lf 8855419045659984740416) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 792726996127137812) (lf 1237015)) (node (lf 12550856883) (lf 8634085116382599184408) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 8412634126500250615852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 8265123241897275113548) (lf 3318163) (lf 3318163))) (node (node (lf 10738704524) (lf 963880280480464968) (lf 114359276273686) (lf 10738704524)) (node (lf 106115691405495) (lf 7822284264148849655836) (lf 106115691405495) (lf 106115691405495)) (node (lf 794653) (lf 8265060179407863906358) (lf 794653) (lf 794653)) (node (lf 3211569) (lf 8486529214475047567450) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 7674728314962298044424) (lf 11074084997)) (node (lf 1368103) (lf 1117018061242564708) (lf 15570599972) (lf 1368103)) (node (lf 118210990497987) (lf 1116992771199516712) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071984270166999206) (lf 8855446063959214129210) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 1044931879968833548) (lf 1302663)) (node (lf 4228243495) (lf 7896044216647034552344) (lf 127557308973136) (lf 4228243495)) (node (lf 14027432133) (lf 1117018059967332392) (lf 14027432133) (lf 14027432133)) (node (lf 62129856716849) (lf 9150666030031676768320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026202252887867526) (lf 1026920779659116598) (lf 14898937876) (lf 7896026202252887867526)) (node (lf 11437512780695877238806) (lf 864776894657396764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134419) (lf 8855401020266358947884) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 8855491109851092566092) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 954875280517398604) (lf 6493992588950267789338) (lf 14966579355)) (node (lf 175926223028256) (lf 8855337961075482624028) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 8486466144289054965814) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 9150639026026098540640) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 83565568262151) (lf 747674506507747340) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 7379400274593406222360) (lf 1044943976341749798) (lf 26940786663433)) (node (lf 44535120453641) (lf 981890277923356712) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 8265042170506912530496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436088337) (lf 112159514787880) (lf 747680004065902612) (lf 5436088337)) (node (lf 62125695688745) (lf 7527172385566955733016) (lf 15570862148) (lf 62125695688745)) (node (lf 16040730831) (lf 8855256905078282829868) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 8412679177889687191624) (lf 974899) (lf 974899))) (node (node (lf 87971199107208) (lf 1008908580172857402) (lf 6125057705276382412822) (lf 87971199107208)) (node (lf 16711622839) (lf 7822194192156302082076) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 9150611975841031946284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326231) (lf 8855446078252865290324) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954589) (lf 981901276059746388) (lf 7305649331493499338784) (lf 123705863954589)) (node (lf 5570601027) (lf 9150539909450900865052) (lf 5570601027) (lf 5570601027)) (node (lf 123709957996704) (lf 9150611981338590085174) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178833) (lf 7453115184498247565320) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 6125039683181291503624) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1080981567642140758) (lf 1044943975939096608) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8855491083462813499420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 7822338323837052616762) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1155085) (lf 1008889888475185176) (lf 828747003226963980) (lf 1155085)) (node (lf 8633913990596238000266) (lf 1026904284635398168) (lf 111062083518506) (lf 8633913990596238000266)) (node (lf 58829174317131) (lf 1008918473160097832) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925325) (lf 9150539929242110165056) (lf 1925325) (lf 1925325))) (node (node (lf 12013723795) (lf 819749699509993516) (lf 882793492458504212) (lf 12013723795)) (node (lf 1080969475564880044) (lf 8855392002071987912728) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178595529) (lf 8855301941074556616748) (lf 132505178595529) (lf 132505178595529)) (node (lf 2039992) (lf 8043735291414593568844) (lf 2039992) (lf 2039992))) (node (node (lf 1286173) (lf 1035933476472012864) (lf 104463671476246) (lf 1286173)) (node (lf 104466155454634) (lf 7084387479601361141788) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410684874907) (lf 8855301946572114755638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 8486529212276024311894) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3482023) (lf 6494019600652427411464) (lf 1089541)) (node (lf 55528088969251) (lf 1026943869671735392) (lf 828759099465662500) (lf 55528088969251)) (node (lf 7822338331541218279556) (lf 1116987273641295912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238163494748198) (lf 9150539925943575281722) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7527046280383705464964) (lf 864776899690758172) (lf 6493992581253686394892) (lf 7527046280383705464964)) (node (lf 11611234445) (lf 7084369463003828371480) (lf 130853695766576) (lf 11611234445)) (node (lf 5436448843) (lf 1117010363385823272) (lf 5436448843) (lf 5436448843)) (node (lf 16175194347) (lf 8634085138372831739968) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830836387863) (lf 837769595577647158) (lf 11811553300) (lf 47830836387863)) (node (lf 12550824083) (lf 8634103130781108699160) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 9150503889449974857772) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3514795) (lf 8855419052257054507084) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1008916276754251848) (lf 130851950936086) (lf 2080595991)) (node (lf 12953575599) (lf 8486367050803601473564) (lf 12953575599) (lf 12953575599)) (node (lf 12839366270349736509468) (lf 8855355989767643299894) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3408183) (lf 8634112174264247173210) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 1044943974328483848) (lf 13221798021)) (node (lf 56628540137507) (lf 1080990361923141643) (lf 1044928583178731558) (lf 56628540137507)) (node (lf 127008023060679) (lf 963872580610506792) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 8855464078357723643962) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695903) (lf 1080949681804935196) (lf 12349177868) (lf 1695903)) (node (lf 11879702695) (lf 8486340027006813945880) (lf 130857454469230) (lf 11879702695)) (node (lf 936861435992506508) (lf 1080992560946429992) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194345) (lf 8412634141893413404744) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143619768341) (lf 1053942377691824182) (lf 6051225692985136201750) (lf 18143619768341)) (node (lf 105015777091735) (lf 963856087935942684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 8486484153190006341676) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 8634040113371674230868) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 1008918476045942860) (lf 6494019610548032061466) (lf 1318945)) (node (lf 106115691389105) (lf 8265060165114212745244) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 8412697182392592056374) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 8855491123045232099428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 774702707851493400) (lf 891789696731086860) (lf 110511187370117)) (node (lf 1400875) (lf 8264843990133075312664) (lf 122056931524646) (lf 1400875)) (node (lf 128106595147973) (lf 1053947873035026472) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076604459) (lf 7822338327135587500096) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 117657073008680) (lf 10066509844) (lf 11879456909)) (node (lf 35737416572945) (lf 8412616101106624823320) (lf 1044949476047454278) (lf 35737416572945)) (node (lf 14966972615) (lf 7822257251347178405932) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8412697192288196706376) (lf 1859763) (lf 1859763))) (node (node (lf 101165808427144) (lf 1035930175722176523) (lf 90170020102166) (lf 101165808427144)) (node (lf 12953526425) (lf 8412490002516081475612) (lf 12953526425) (lf 12953526425)) (node (lf 122609976533143) (lf 9150666019036560490540) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 9150611997831264501844) (lf 3244315) (lf 3244315))) (node (node (lf 88521223381137) (lf 1026937272333533268) (lf 91270202834976) (lf 88521223381137)) (node (lf 14161584323) (lf 9150548916650155622428) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 9150639002936354357302) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 693629111150739464) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1044923083607244808) (lf 1335429)) (node (lf 6644097059) (lf 1026940570868416602) (lf 130852622024736) (lf 6644097059)) (node (lf 117111747289283) (lf 837764092583575592) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 8412634134196832010298) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 80999653353768227677749252) (lf 1053925884748972056) (lf 7674539165976971395084) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 6715389545532692463640) (lf 12349472816) (lf 26941055131661)) (node (lf 120410416455883) (lf 1080976068271767592) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974445) (lf 8486466149786613104704) (lf 1974445) (lf 1974445))) (node (node (lf 945853788618670227) (lf 900814492534374444) (lf 10737680404) (lf 945853788618670227)) (node (lf 1466419) (lf 8265123213309972791320) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 8265042159511796252716) (lf 114912724066449) (lf 114912724066449)) (node (lf 1949886) (lf 8634031101774372962380) (lf 1949886) (lf 1949886))) (node (node (lf 15944730714125) (lf 1053947875249963072) (lf 7674728322658879438870) (lf 15944730714125)) (node (lf 855786745484361882) (lf 8043618171436002656284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 7896107283534492270646) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 8855473100950141190230) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 96766150443016) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1053965467436007520) (lf 12349374500) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 918834384642424872) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777095) (lf 8855401027962940342330) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187979) (lf 918820094950866972) (lf 91268860657676) (lf 1187979)) (node (lf 11611185293) (lf 8412535036313332006936) (lf 13154844740) (lf 11611185293)) (node (lf 5436448837) (lf 1080983764853276712) (lf 5436448837) (lf 5436448837)) (node (lf 16175194287) (lf 8634103152771341254720) (lf 16175194287) (lf 16175194287))) (node (node (lf 84022336846697872777953286) (lf 918834388602028086) (lf 12751192084) (lf 84022336846697872777953286)) (node (lf 1458340) (lf 8855473066865280729112) (lf 1458340) (lf 1458340)) (node (lf 6107619411) (lf 8412670155297269645356) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 8634085144969901506636) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1026930675532202056) (lf 6493974574551758274586) (lf 6375596055)) (node (lf 12819325087) (lf 7527172387765978988572) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195735) (lf 8412670160794827784246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391803) (lf 9150639022727563657306) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 9060024331) (lf 8191291192222633558024) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1117021359777448042) (lf 96768163708966) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 1035930175722176552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 9150620990736868098106) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140957193) (lf 94567328481320) (lf 108861046964236) (lf 1140957193)) (node (lf 12819226795) (lf 7379562404179991855128) (lf 114361960628286) (lf 12819226795)) (node (lf 6376005711) (lf 7379517379178834346028) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 8043735289215570313288) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261025489527685140) (lf 1116992772475125814) (lf 7010456384819777716246) (lf 1261025489527685140)) (node (lf 105015642742935) (lf 1053928081825529884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745106) (lf 8412724198492798189612) (lf 1745106) (lf 1745106)) (node (lf 3195157) (lf 8412697198885266473044) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 1035940071326973963) (lf 12349292570) (lf 53330676293661)) (node (lf 869299194036617376) (lf 8855355975473992138780) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8265145767599913156766) (lf 9150566945342316298294) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227975) (lf 9150666050922397696102) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 819738704393715736) (lf 5682272791614206427148) (lf 900799099506311300)) (node (lf 58827831861283) (lf 8855139800492854706200) (lf 7010555475006696325162) (lf 58827831861283)) (node (lf 128107132035269) (lf 954873077803057192) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545428901930) (lf 8412634137495366893632) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940553) (lf 123154631229480) (lf 747682203089190932) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 9150485864056349065240) (lf 15570911306) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 8633913990591875072044) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 8412724213885960978504) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1116994971498381370) (lf 1044926383081701398) (lf 85232590831888008332066826)) (node (lf 1116998273120780440) (lf 9150359765465805717532) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122060220711062) (lf 8264979114614571089974) (lf 122060220711062) (lf 122060220711062)) (node (lf 3211553) (lf 8855491114249139077204) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938193) (lf 1080980468130512980) (lf 93469226123296) (lf 123705863938193)) (node (lf 15235342531) (lf 8634058096983858167836) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7896071256936496496698) (lf 7181492323) (lf 7181492323)) (node (lf 3178845) (lf 127552475791368) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 90169080578056) (lf 1597575)) (node (lf 15235063971) (lf 1035947770391609434) (lf 91270471270436) (lf 15235063971)) (node (lf 112713432342661) (lf 954857684640038952) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 9150503897146556252218) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 1116976279800709144) (lf 6272613637970259607564) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 7527046284777389129752) (lf 108863462883376) (lf 1351106279510458380)) (node (lf 129207314800843) (lf 1008922871206674472) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992568731861164) (lf 8265123235300205346880) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10182728842672787832836) (lf 963864887317676076) (lf 11006148628) (lf 10182728842672787832836)) (node (lf 1499315) (lf 8855419023669752184856) (lf 1499315) (lf 1499315)) (node (lf 123709085524113) (lf 7822338316140471222316) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 8265105227498765598796) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575436) (lf 1116998270033264704) (lf 1044943975268007958) (lf 87971467575436)) (node (lf 35738356244511) (lf 8855274910680699322396) (lf 35738356244511) (lf 35738356244511)) (node (lf 745549) (lf 8855337975369133785142) (lf 745549) (lf 745549)) (node (lf 3440941) (lf 8486511200076538052698) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 12349145096) (lf 2483200005)) (node (lf 11611185285) (lf 1035953267681312868) (lf 1044942876695887908) (lf 11611185285)) (node (lf 56630687948871) (lf 1026920777309929512) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526567) (lf 9150566947541339553850) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 963856091493089308) (lf 93467883945996) (lf 1695889)) (node (lf 3288719399) (lf 7084387477402337886232) (lf 936859785516154954) (lf 3288719399)) (node (lf 114912724082829) (lf 1080987063388209192) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 8855473088855513284672) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 13288128532) (lf 118209782145171)) (node (lf 34638307581975) (lf 9150666008041444212760) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 9150539918246993887276) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 8855464088253328293964) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1080973871060746312) (lf 7674566195271317061658) (lf 12819112095)) (node (lf 1581121) (lf 8265042150715703230492) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 9150539923744552026166) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 8855464099248444571744) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 123154362793995) (lf 130851011411976) (lf 1237127)) (node (lf 1035927981061849222) (lf 6346382606463792283672) (lf 127555698212902) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 900825483422728232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 7527172407557188288576) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731785) (lf 105562444922920) (lf 15570403340) (lf 2214731785)) (node (lf 16040583343) (lf 8412580072309605793816) (lf 111063828348996) (lf 16040583343)) (node (lf 7449731143) (lf 8264961094718503436332) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 8855392028460266979400) (lf 16174948529) (lf 16174948529))) (node (node (lf 101715631349911) (lf 954865384912748602) (lf 828750302432985110) (lf 101715631349911)) (node (lf 855785096552431766) (lf 6862963500321660567580) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 9150593961442522431532) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 9150566961834990714964) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 1117004866834595916) (lf 15570518042) (lf 87046200935750735069642768)) (node (lf 106115221553312) (lf 8412670146501176623132) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457250336) (lf 9150593966940080570422) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408201) (lf 6051162634893771505672) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106507) (lf 864774700667502616) (lf 7231799293808627335180) (lf 106507)) (node (lf 102815948431523) (lf 837753097467265048) (lf 12349423658) (lf 102815948431523)) (node (lf 1044949476249747652) (lf 1026930672914726952) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 9150503900445091135552) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 126453166161960) (lf 891797393312530452) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 8412634115505134338072) (lf 15571075166) (lf 106114751783085)) (node (lf 44535388905489) (lf 7527136367765052981292) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986667575) (lf 9150593976835685220424) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 954868683179196480) (lf 1044928582104989718) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 7822239228152575868956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 7379562420672666271798) (lf 6107586635) (lf 6107586635)) (node (lf 3195173) (lf 8412697199984778100822) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454617) (lf 981902375839809622) (lf 891813892027105312) (lf 123708011454617)) (node (lf 1613893) (lf 8486511165991677591580) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 8855301948771138011194) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 82472499068936) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 7010456377123196321800) (lf 548869)) (node (lf 8265006124671624773776) (lf 1053959969609433174) (lf 107762877497376) (lf 8265006124671624773776)) (node (lf 55531042054213) (lf 8855464061865049227292) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 8265042167208377647162) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 963853892201398296) (lf 6125012663782550487052) (lf 1269899)) (node (lf 6862972516324592599178) (lf 963853888912687128) (lf 1044942877098541098) (lf 6862972516324592599178)) (node (lf 1044949476249731208) (lf 954875276826345512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071985919098699946) (lf 8486457142587358347328) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570224147) (lf 136348502523944) (lf 765699900402040852) (lf 5570224147)) (node (lf 132503030833297) (lf 8265096191712208519192) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 8412580083304722071596) (lf 114912858317001) (lf 114912858317001)) (node (lf 3080313) (lf 8855491107652069310536) (lf 3080313) (lf 3080313))) (node (node (lf 8043618172539944263818) (lf 1008911878707740736) (lf 8781442895090918227990) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 8633895967397272535068) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 8265006136212335362102) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 8412724221582542372950) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7305658325498614562824) (lf 1597587)) (node (lf 15235113123) (lf 1117012563415990362) (lf 7453250307880231714852) (lf 15235113123)) (node (lf 117111747289221) (lf 1035922479140667432) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 8486457139288823463994) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 819740903416971292) (lf 7674566187574735667212) (lf 112711552966797)) (node (lf 11879686315) (lf 8633850929201975492632) (lf 1044949474571059248) (lf 11879686315)) (node (lf 8634058124478159274122) (lf 1026938369496236072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833871) (lf 9150566950839874437184) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 30238247673875) (lf 1080958477629521964) (lf 855777391849848852) (lf 30238247673875)) (node (lf 12282388643) (lf 8855446045267516456984) (lf 12282388643) (lf 12282388643)) (node (lf 8855378520966094717072) (lf 8486421102795223040044) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326211) (lf 8412697194487219961932) (lf 3326211) (lf 3326211))) (node (node (lf 2214846491) (lf 981894678989979720) (lf 1044949472826228758) (lf 2214846491)) (node (lf 106115691405471) (lf 8043645193033766928412) (lf 106115691405471) (lf 106115691405471)) (node (lf 696397) (lf 8412634131997808754742) (lf 696397) (lf 696397)) (node (lf 3244337) (lf 8634103167064992415834) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 107761266884616) (lf 13221568645)) (node (lf 30239321546787) (lf 1053968763756265483) (lf 6494019617145101828134) (lf 30239321546787)) (node (lf 127007083520195) (lf 900822184887795752) (lf 127007083520195) (lf 127007083520195)) (node (lf 1044962122311188646) (lf 9150593969139103825978) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 882806691430170636) (lf 1433735)) (node (lf 7449468967) (lf 8043618169236979400728) (lf 14899675230) (lf 7449468967)) (node (lf 114912724033677) (lf 1053968763756265512) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713616) (lf 7822338331533634011208) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7896026205551489900678) (lf 1026920779927552054) (lf 1900564) (lf 7896026205551489900678)) (node (lf 11437512784544503480342) (lf 900805692213231644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569923) (lf 9150548925446248644652) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 9150639015030982262860) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 963882479503720524) (lf 7010501423015074758682) (lf 12819095703)) (node (lf 1441187619047604256) (lf 9150485866255372320796) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099727) (lf 8634040096878999814198) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440961) (lf 9150666047623862812768) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943735320) (lf 765688905285664780) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 7526974227183351070744) (lf 111061815083046) (lf 26940786647049)) (node (lf 44535120437257) (lf 1008911876090232872) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465800) (lf 8412616123096857378880) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5436219409) (lf 116557292929064) (lf 765694402843820052) (lf 5436219409)) (node (lf 35737416605737) (lf 7822320290746845429784) (lf 130855037943876) (lf 35737416605737)) (node (lf 13893198023) (lf 9150404810258172526636) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 8855401035659521736776) (lf 811059) (lf 811059))) (node (node (lf 101165808427158) (lf 1008908577555300363) (lf 6272631657866327261206) (lf 101165808427158)) (node (lf 106115288719513) (lf 7895981168451274506268) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976631495) (lf 8855473077860397006892) (lf 122609976631495) (lf 122609976631495)) (node (lf 3424537) (lf 9150593983432754987092) (lf 3424537) (lf 3424537))) (node (node (lf 106113677910169) (lf 981901276328181844) (lf 90170691190816) (lf 106113677910169)) (node (lf 5033746499) (lf 8043744272225569259548) (lf 5033746499) (lf 5033746499)) (node (lf 123709957996704) (lf 8634112154473037873206) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244369) (lf 7674476113383164837896) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 6493974564656153624584) (lf 1106053)) (node (lf 2617548835) (lf 1117010364392734806) (lf 114359947362336) (lf 2617548835)) (node (lf 112713432342723) (lf 9150638988642703196188) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848542244) (lf 7896125300132025040954) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 42334217707533) (lf 1008889888743620632) (lf 7010456379322219577356) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 1053925882802274328) (lf 15570649130) (lf 8633913991695749628042)) (node (lf 58829040083011) (lf 1026932871938015272) (lf 58829040083011) (lf 58829040083011)) (node (lf 1925293) (lf 8043744292016778559552) (lf 1925293) (lf 1925293))) (node (node (lf 14161207443) (lf 837764098019508268) (lf 891800691847462932) (lf 14161207443)) (node (lf 1080961229026328720) (lf 9150539907251877609496) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353743) (lf 9150449846254446313516) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712007864) (lf 8265096220299510841420) (lf 16712007864) (lf 16712007864))) (node (node (lf 18143888236565) (lf 1035933474257109003) (lf 8191210135125922136086) (lf 18143888236565)) (node (lf 104466155454618) (lf 7379535384781250838556) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489244874) (lf 9150449851752004452406) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522857) (lf 8855464093750886432854) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3539313) (lf 7010528434717234380808) (lf 872488965)) (node (lf 55528357437477) (lf 1035951068658057312) (lf 7010555471708161441828) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 837769590141796392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777123) (lf 8043744288718243676218) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046286980976582794) (lf 900805692213133319) (lf 7010501415318493364236) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 7379517368183718068248) (lf 12752191550) (lf 97318390243469)) (node (lf 44535388921869) (lf 1008926169741606952) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 8855446067257749012544) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 864791193073483830) (lf 127555160375316) (lf 47832447000599)) (node (lf 12416606373) (lf 8855464059666025971736) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 7896161321232462676012) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 9150566957436944203852) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1008916274136809483) (lf 6051252716781923729434) (lf 4228112411)) (node (lf 12953575583) (lf 8633941003393546321948) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 9150503894947532996662) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 8855473103149164445786) (lf 3424567) (lf 3424567)))) (node (node (node (lf 882795696314450053) (lf 3383707) (lf 7674755336560062316552) (lf 882795696314450053)) (node (lf 56628540203047) (lf 1080990363735162982) (lf 828759099599880230) (lf 56628540203047)) (node (lf 118211393151171) (lf 981886979388424232) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 9150611983537613340730) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 104463000387596) (lf 1695919)) (node (lf 12819243183) (lf 8633913979596758794264) (lf 107764890763326) (lf 12819243183)) (node (lf 1695823) (lf 1117021358502264872) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 8855355999663247949896) (lf 16175194321) (lf 16175194321))) (node (node (lf 13745439023113) (lf 1080963975187660854) (lf 6125012669280108625942) (lf 13745439023113)) (node (lf 101717107859607) (lf 981870486713860124) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933445) (lf 8634058105779951190060) (lf 5704933445) (lf 5704933445)) (node (lf 3293455) (lf 8855401042256591503444) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749209) (lf 1026932874287022156) (lf 828755800259641370) (lf 35736342749209)) (node (lf 106115691389089) (lf 8412634117704157593628) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 8486484158687564480566) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 9150639028225121796196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 819738698689216519) (lf 909804095509004300) (lf 110511187435657)) (node (lf 32438747504683) (lf 8412417942723020161048) (lf 15570616358) (lf 32438747504683)) (node (lf 110514274869385) (lf 1080969471201902632) (lf 110514274869385) (lf 110514274869385)) (node (lf 58830516477995) (lf 7896125303430559924288) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940557) (lf 119855827861544) (lf 127553415331860) (lf 14026940557)) (node (lf 62126769446953) (lf 8486403077401597247512) (lf 122059079008326) (lf 62126769446953)) (node (lf 16040714439) (lf 8043618180232095678508) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 8634058121173113978952) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1053944576715079738) (lf 6494001593950499291158) (lf 1269787)) (node (lf 16711688377) (lf 8486276978811053899804) (lf 16711688377) (lf 16711688377)) (node (lf 122060220809414) (lf 7527109351664846848054) (lf 122060220809414) (lf 122060220809414)) (node (lf 3277083) (lf 8634112170965712289876) (lf 3277083) (lf 3277083))) (node (node (lf 106113677893785) (lf 1035944471588290644) (lf 1044926383752790048) (lf 106113677893785)) (node (lf 15235326147) (lf 8265123215508996046876) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 9150666024534118629430) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 720650709317615624) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 6272631650169745866760) (lf 1597573)) (node (lf 11208532131) (lf 1026940571136852058) (lf 6272640672762163413028) (lf 11208532131)) (node (lf 125908377182403) (lf 864785690750451752) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 8486421110491804434490) (lf 15369789605) (lf 15369789605))) (node (node (lf 81000833945388945089052676) (lf 1053925885017407512) (lf 84671790792716) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 6862963498122637312024) (lf 127555698294832) (lf 24741897609229)) (node (lf 120410282221763) (lf 1117004865827602472) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876173) (lf 8634040102376557953088) (lf 1876173) (lf 1876173))) (node (node (lf 46730922074131) (lf 900814492802809900) (lf 127554086502420) (lf 46730922074131)) (node (lf 3959873587) (lf 8412697165899917639704) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 8412616112101741101100) (lf 132506252353741) (lf 132506252353741)) (node (lf 1818814) (lf 8855392030659290234956) (lf 1818814) (lf 1818814))) (node (node (lf 18143888187405) (lf 1080969472745799744) (lf 107762206408726) (lf 18143888187405)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 8043681236124437119030) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 8855491115348650704982) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 8191147077034557440008) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 1080987064931844192) (lf 127555698196516) (lf 10773348921001831055364)) (node (lf 47834058006599) (lf 954863182198259752) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 9150548933142830039098) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187975) (lf 918820095219302428) (lf 1044926382410612748) (lf 1187975)) (node (lf 792728653582860428) (lf 8633895965198249279512) (lf 127556503666756) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1117012562409111592) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943847) (lf 8855464081656258527296) (lf 16040943847) (lf 16040943847))) (node (node (lf 84023517438318590189256710) (lf 918834388870463542) (lf 909834881834975252) (lf 84023517438318590189256710)) (node (lf 1507492) (lf 9150620972045170425880) (lf 1507492) (lf 1507492)) (node (lf 102157552558725185994768402) (lf 8486457131592242069548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3227913) (lf 8855446073854818779212) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1035937874518523976) (lf 7010483408616565243930) (lf 6375858207)) (node (lf 12819292335) (lf 7822320292945868685340) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195727) (lf 8486457137089800208438) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 9150666044325327929434) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 100064618266635) (lf 1044949471886704648) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1117024658043895920) (lf 1044931881713664038) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 1053944574500093992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 8855491099955487916090) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 100064618266664) (lf 1044946173620207628) (lf 2214731789)) (node (lf 16040452267) (lf 7822284261949826400280) (lf 15570812990) (lf 16040452267)) (node (lf 7449747535) (lf 7527091331768779194412) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 8265096218100487585864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261021641035644936) (lf 864793392365174842) (lf 84672461881366) (lf 1261021641035644936)) (node (lf 855785096552530086) (lf 1080949679992406044) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295908548) (lf 8486511174787770613804) (lf 14295908548) (lf 14295908548)) (node (lf 3227925) (lf 8486484175180238897236) (lf 3227925) (lf 3227925))) (node (node (lf 35736342700049) (lf 1053954472319729740) (lf 104463939911706) (lf 35736342700049)) (node (lf 106115624272048) (lf 9150503880653881835548) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 8412724203990356328502) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 630578715964833800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900803497552822404) (lf 837753102634795032) (lf 6051207673089068548108) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 9150287705672744402968) (lf 96768432144426) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 963880277192015912) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630361895557480490) (lf 8486421113790339317824) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 125353386082344) (lf 765696601867108372) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 7822338305145354944536) (lf 122059750096976) (lf 91882494582086001678942224)) (node (lf 62127843434569) (lf 8855274919476792344620) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 8486511190180933402696) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 900825487650652224) (lf 6494019608349008805910) (lf 102815008792731)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 8412553067204515938358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244321) (lf 9150639019429028773972) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454621) (lf 1117009264881107028) (lf 7305703374689027883040) (lf 123708011454621)) (node (lf 14161633475) (lf 8855419025868775440412) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 8265006138411358617658) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 5682272789415183171592) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1044925282630533128) (lf 1204363)) (node (lf 11476983971) (lf 1053962168632688730) (lf 1044926384021225508) (lf 11476983971)) (node (lf 125908377215173) (lf 963864884028997672) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 7896161328929044070458) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 85770966990876) (lf 7010483400919983849484) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 7822194189957278826520) (lf 1044943977012838448) (lf 1351104630041640972)) (node (lf 129207314768067) (lf 1026937269984591912) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8412697187890150195264) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 981879286095626284) (lf 765703198936973332) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 9150566928849641881624) (lf 1532083) (lf 1532083)) (node (lf 132505178546321) (lf 7896125292435443646508) (lf 132505178546321) (lf 132505178546321)) (node (lf 3187075) (lf 8412679180088710447180) (lf 3187075) (lf 3187075))) (node (node (lf 10738704538) (lf 918844284206678088) (lf 7674755344256643710998) (lf 10738704538)) (node (lf 35738356211743) (lf 9150422815860589019164) (lf 35738356211743) (lf 35738356211743)) (node (lf 745501) (lf 9150485880549023481910) (lf 745501) (lf 745501)) (node (lf 3457325) (lf 8634085152666482901082) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 127555697967112) (lf 4630683653)) (node (lf 15369347237) (lf 1035953265466703883) (lf 108862657576996) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 1035927976698888232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 8412724206189379584058) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 981870490002604060) (lf 1044928581433901068) (lf 1302667)) (node (lf 4228259887) (lf 7379535382582227583000) (lf 13557497930) (lf 4228259887)) (node (lf 13758980293) (lf 1117015860944044072) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 9150620994035402981440) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 981884783385329718) (lf 936859778536783892) (lf 118209782210711)) (node (lf 11437260579116744491030) (lf 774704900767809564) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916691) (lf 8043744281021662281772) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 9150611993433217990732) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1117002667811340360) (lf 87971265249306) (lf 14966595743)) (node (lf 35738356162593) (lf 8412616103305648078876) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321431) (lf 8043744286519220420662) (lf 15101321431) (lf 15101321431)) (node (lf 3309887) (lf 9150612004428334268512) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 126452897726475) (lf 1071984263790706696) (lf 1368199)) (node (lf 1035927981531652230) (lf 6715317487938654404632) (lf 1044939578295173158) (lf 1035927981531652230)) (node (lf 1646665) (lf 918839882200645672) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 7822320312737077985344) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473609) (lf 109960223064104) (lf 130851279847436) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 8633941001194523066392) (lf 114362363281476) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 8412535047308448284716) (lf 14027448523) (lf 14027448523)) (node (lf 132506789224625) (lf 9150539933640156676168) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 981886982408585274) (lf 7305631311597431685142) (lf 101715094462601)) (node (lf 855784546461073558) (lf 7084324429206577840156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232641372183) (lf 8486529189186280128556) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 8412724220483030745172) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972785569808) (lf 1117004867103031372) (lf 6125057710773940551712) (lf 87046201075363972785569808)) (node (lf 1597507) (lf 8486457122796149047324) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 8486529194683838267446) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490121) (lf 6272523563778688778248) (lf 3490121) (lf 3490121)))) (node (node (node (lf 221195) (lf 900803497418096664) (lf 7453160222693544607756) (lf 221195)) (node (lf 129205167038635) (lf 864774695634141208) (lf 127555698245674) (lf 129205167038635)) (node (lf 936859236700815496) (lf 1035937872303685672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962059) (lf 7896161332227578953792) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 128651921014824) (lf 936833390257324052) (lf 1204243)) (node (lf 132503030849709) (lf 8486421091800106762264) (lf 15973810286) (lf 132503030849709)) (node (lf 62128917192781) (lf 7822284272944942678060) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 8486529204579442917448) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 954868683447631936) (lf 828759098526138390) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 7896026204447548293148) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586587) (lf 7527136373262611120182) (lf 6107586587) (lf 6107586587)) (node (lf 3162407) (lf 8486484176279750525014) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 1008923973335646294) (lf 12349341728) (lf 123708011454609)) (node (lf 42336097181763) (lf 8634085118581622439964) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772475619) (lf 9150449853951027707962) (lf 15772475619) (lf 15772475619)) (node (lf 3375461) (lf 1044917586049024008) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p38668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1740a3414980ba0522039c05b00e501e602d80788157021405540a9810a02a2057c085015d051602e8144828701740a1407580b601d2986c0872619061604381848307021c0c14189810e062222cc06108b1116e030845a88ab018422a533587e24cd2991c04526454ca607a9328a84f0b749ea542580ba06ec0ae814083b7076c03253ef8c0a00aa9e5c0df27de4f2a3cfc82d0f3d508e06f93caa8431a5c1215111810a02ac34d80a8a14b42940c8818f20dd4296852819522211e5630f842e88bb018422e476f8f2a1dba9cdc0f90a4d1efe3fb87be8fc71f043f15347808a4d1a3b5c8490ed51e1e15e80d927360a543c3541f8202053409a541d804e10caa0dc087038a5032a0cc5550865505e0dd80d0a82b085c1215413889a15ca98ac08926294c76023931ca823016c02280748e9b13b432540b38e9a02caa07c0452655503607d84e301a11d664108758a81703bc0d254098fa21ccaa03c82f0f9a1f2c1e547e18fa6212c3f0540581120b2c06844a581161292183c30701a14ee605993b9026d129e04584a6a75b0cf49d65403817a0c42a00c02f01314f96268805307ce4f929ffc05327cb119422047518ea202ca3a3c74701654e7e9cf82528f471e8c17d4833909a20cc3744787812a4f943c353fd8dbe0c429fdc05304c600cc03253f98e6e1e9a9e0c15101ba099415e93ad80a64f043fb878704a2002400293aca783014c39d876327811ef641087bca7ef0a4418553af801a02cc9d787208f2f1fdc3cb53f58daa4c823edc7c10fb54fce36a83108e931d2405947e5816614143f28746a7e300c402980dd031e019c9f7c75502394f469f083ca83b74f440ed53b5842e4ed213bc37904ed20ae02f882aa7db020413b53eb84d21e3442153e985ce0f2a3dac84d0f691e564108794a7cf1e5c9f2c7f70e894f2604280ed055e4f229f1c1fd0bd14f8641f87c6a7bf08ac19a53dd859a09623c6c82d0f191fb61b68ab68e5b1cb43f6482b859a20aa3e1c2ef07851ece3d9884f0f8520fe420883e8e9f1d3c059473187861cc43d953db83ee0f6a9ecc02500264f5e12183348eab1d544258734a7ab1394068471f81d21c7a9e9c05d038e0d340a0478390721e0a9e8c7770e6f20e439b53cb80ae09949e553cf82a2076a9e6c84f0f654f2e01880648e7f212c39f53a18dd24e843ff53c9809202a29e2c08100ae084c9e282790f031e043c8c84b0f214f1e0fb83dc8fb3015c9e2477f8166025c3a388490e791c9606c829905ed1c7e04280430151001e3bf87870e3e1c9439987d9000d1d2e3a580b2800f001c03447d590721f529e2c21304a54f0e666827318b14f06032800302694ca6022932885f30be405953bf812a4ef617a93bb8e7e212c3d247618ec202ca3afc8390ebd4ee63af88390e951d863a6876102690be63a782f90f531c943d44007800e11023adc8490eb54ede032939981664e6439953b585b2017c1a58258a76720843b753a9a7521dfa9d8c8490efd01c602d80708fa321243e853af90961d223b9c77303b9061e0438186a75b04d403293ab8eb64ea64248732a74f076c9d2c11d0eea4e8e4258754a743213c418539d81124e72999c08b2665205e4268816a73f1e1c05987250e9d4e7616a828a8317021c0c5539b842609420c5c10b03154e664248746a72f017c16c882b842e096203bc05b00ed1cae395882a88ef011c23b5395810e062a9c9c6af0e291ec620c85528e5f1cbc3d842238442088c3785391825e092c8b9538f8cae1c22396c72d10891f0e3e183c4a71b1bcc3805369a6d21eca394c83f0e521f1c1e1538b8df210e42b15389863a0cca9c3c3650e194e161b4870ca7074cdc01547318e621f0a9c0c2ef1ac54dfe10c804904854df61e2834326f71f0c3d5c84f0f554de618f837106654dde0f6819ea6eb14e42aa537386da0cca9b8c31f06654dbe0978342906b20d4374536d8b864d723b4c72d0ed14dae0318ffca6d3213c41d53678ca61c229b2c0f706154d8e32f87088fdf213c3f75361871e0e441958288a6bf4d6c378535d86120c04068535b804a009c3045359813e07d40d05357844e0b5c144535583e6027c0d053538dfa04bc2b2535185aa0a1a0ebc2f303ae0f2a296c2d30511148e29180bd0a594d3e00980270859086e10d821907254d361c783932697022410c82d505114d261d4838ea68f016c0798070a63f0fc498f53458116139c1f884a68f471dfc42487a2a68702e405e85730ba915b627681c90ada17529a0c0bd019a080a3ebc7d70ec320843b0533f88ae4cf631886f0a6770c7c198533981860324015533784360874378533580c2139c22a533389d2129a998c6930d36358a997c6eb0ae14cb60df85d4a65703c402d816100e1082e05b80c5040d081610580b904094ca602d847b00e94c9e2ef932589c614aa991c05b01e601d2990c0f707a60c423f2c8490fc94c7e04584e709414c6e04583eb263511de02d80f508ee01d298ec05b01ea11dc039531b8972137c25053198a8615143778331262f090411d802aa62b0b5c1455313843e0a1a381c7030c1e4c4641e8801909a2002987c50b0a3a0342382c6f50e094c360898184a6171bac323864305b60962984c6f70e094c1e29e853f00554c1617586caa6070c5c1cc837c88d313e4234530185d60a6a234c43908d1) (ReplayFast.packedGroup 6 0xad419a54cb874a0c941c654c9814e0692a63c3dd288617a2a62c5ed0c1d530e3e087fea983054c82054bf8a821642a5ec4190ab552ee1cb83d8a97314ec3d854b787e2115a21ac7fd103110ae2158017086952d639586caa96703bc05654b186e21c32a57c36d0e1952b629d8554a95305fca0f54a58a761562a4fc23f0669522e18f8334a7c30db419b4a4d82fe068a523c4250ab128fe20f8a318a72155a50dc41f0ab5281628d85e893e309fc1c9492583ee0f6247dc4990b1d1fce0bf85908f3f20f4380467587fa18322fec5fd0bf600aa183c53b0b1d0a7e33a8a4d053e1fcc405879f148e525c51f8699060e24923cfc675149a0c1c3478924860f0a7c3f9879f00fa020414e82e911f50bfe17f83068ceb0a7c33a87f2931f07942f248c78d6a1acc06881e50a4217921c0c6b501a10a7e1c0829f118d217e37a87010b0b4f841e2429f87020a7c51885850e261acc35a885f00f6079436785e483cb07d40f280d0918f263c46349d581ee08024c7c6930b5627523ddc1cd0bc919d6405948a87030a7c5188585070219d450d868d13aa169c4f8853b2952163a33ac59d0d1a27522c2c07f010616bc2dc85bf1436281429a85848703291c1c089d5148e293414f8a310106020438b8713072e1a7c16e86750d82207427287cb0f761794a4f81cd131e0f1c175869b124925b616e86c087030a7c518807f010216742d385ab143627c446385b90a76163c2c8817f12da52941c094ab872e1c5aa52c29f14621ee44059497294a28faa54c67b0e25529e27285e0a94b17842f1855309be03e4212841f0a4d528e25d85e0a9430e5c1e2549f80fe02041cb8381075225b2a4ec27f29370c7c1c6549984320a22a4bc0830102511a14fc08300fa02042d189d50d361a3434b8925148e28fc2f78677103a1e8414f822f11f552563809493907e2062a48c7b7291f20fc380548d89c61484068548b810602043488689147e291ca23c5ef0ced47661d684eb0d81456604280eb01a106de02580aa836306dc0d681b0836f06dc8aa81b523b106de0d981af036e45628c7c0f9288d06c60d881af231d1f4e39f87d2a8131104a0480688e7b00dc02a80d7291620843ad873ca917065c04a5489806a118c220940900cd521e94e948588c64a62a41c2cf079a4ff2a40c2d10dae1394360547f810e170c2dc80d1003206122e3c5c728fb15042c7547b8382042c0c154798b124c32a3bc111063e060aa3ac1b3067a04d2a39c5410b6a163aa38c24306420ccaa37c183030e044c2c753ef861e033c29346078c0e4fbaa36c63b0de151ae36b8310a8d318243785467a8520672a32c5bf0bc10fd61fa83f30de1518e2708456a8c31acc389545f80c20342128c20f27f64ea4128545d863a0cc29fec0fb27f9516e276845ca8b311b422b545780ba071c06854558bbe0822a29c5bf0e2d51460e48140a89f4dec1e1544d8d721c4aa25c4d70e91512616886d5061d505e02e9416a88f177c103544583960eeaa21c2cf03965032a20c5390f61509e0e3805d284d50fe0a1802708a91dd639f8774a87b0fb4218543ba746047aa1cc6c30cc550de2708454a86b1384292483781d620daa19c029085d50c699b82428ee71d1c3b9542f8f761ba29d2d3a503b950b61f4845ca83f0c7c1c951a1a282053c8d054018e6e01a299fd33f02814ffe0228070a7e30eec16e871290830d3442053c587c211029e0c4e108b94efe27780d0a73f0fa42368430a67f0434199484f8c3e10c2426c0950e821d5c08e484b834e063c01881da87df03bc26380ac87db0fbc1f686f09093012415a84cb015921069e98147021a0e4c41cc3bb05ba20d62df87128f7b0af413080d900720a6441a478581f214921d1c7850f7a0e8a41bc4c90a4d20d603e93be8f0f01f43c3483180ae4e7a416c061267d001e02c800684ef020413b482382064fc2410c1a9283d207e0d493c09037134c9ff481580fa5002408c2c1278901a6029806880cb014c032406780a6019a0b9c07f02e5094602b8250813301f404c4279810209e20bac07f02e9110602c8440812b01f404a443f80b210fa221c0590885095602b825484af015c12b425380ae094a09bc055026d04d602a81348927020c249409780fa025a04dc07d0135203e42088349007210440747f190821fc23d7c8410f5d1e2e420878a8ecf21043b347fd9082200a3cdc84d0f351c8e41c87228eaf20e43ab474790921d1a38ec8490e391f36424881e8f971f343e547bb8f9a1eea3d0c7cd0f411e3e3e6878e8ff71ff43fd47df8ffa1f7a405c82d1035201641688108ff320b44024727909e1c9a3fbc84f10291f06427880a8a6f1f0429b47f58f821fe23f4c7c10fd11fae3fb88228ef320843bc472190961c823bec84b0ef91ba641b86e88e4f20c437445ad8fea16b229bc7eb0a6d0036393800c8e471c8c00647218e42003238ec71d0019076e06e805303b550ae02981a701be054c1328031031e076aa14c0e9008601c29eec05f27b94d5e04493568a5b0224296535181124d42998c69726614c9e07c93268943022c25040b1810a02c2056c0850159096602f82588947022c251425d80be097212dc05f04b5097e02f825e851f0224147428781120a1a144c08905110a2e044828aa6270224989428d81120a3222bc06108ad050602e8140828f)) (q (ReplayFast.packedGroup 6 0x1c441ed4a418116021c87c859514131bbc19a489780220084121836d0d16225c4a690f92a6a552c0978a08946b0a4405a80110042021c87b82731482422c4aa824306da1a2c0388897119228d40e9914b21e2053c8004a418522030405a808500220084043830f0d261a2434889d711922404121914f148143de044808722a2022404391b306da419c87b814d10c5422e0428087052e0a4c84550afa15e0a54917500386e60dbc44e953b22f2167c060802104b2229c80188c90d1a45362ce88b6a0070c5c37b827320060e5c8a651b7845e433a801c291018202d4045808907b6400c18791b58d2622da8bcd53b22f2441c45f8a2104e6419a8bcd53b0522030405a801100421a2c344868d04860c3c8838a17215a2722883c08b010e16e42c95067811254cc8338191032a441a833d533010a0224833818f213945560428089215606448f050ad810a167445f8a2511e2024c174822f2159454e3688714a29f024c1179084a29b52441be50f9a3ae2322875c1f70341439e9119167067a485a871c5b1235141d604580871211418683a9061079e43aa870d135067a4482830d0e120c20644871509f872e514a83ad0e706f24382803c3170f564f341bf817113fa27e637e936e913b25d41b9889d2a7623440b88a290116021c2ca853b0b5227e2801c27309224a048bc833d249528462d089f892ab02140448087210a470c14a91c4921314ec2ca489d913a54ec468489d80220224010808712aa0a44508889d04861a2c52a827323a20f3ca99489d94222554060802104b20db448480b5010a00440448087113a01c48039085238e45348e19003052a0f341e781512369401e0448087045e29143458a5504e6401413191ca92ab255418b892b200e28461b680c1004209641cb818d12aa02140438a1107a63fdeaa4833d21c2452c0cb90749423242405a801100e2227405f808707b6080ca298a11025e453c7fb826522a5401e05a808500220224043837f0f6e1ff41b6889d200e0adc34c868f045629148678a54a00f0f341e9915500e246dc0a8900686e702fc00f814106e60db405f953b213e007c0a495350e1a23442cf8a2886e70dcc84f953b21f2007c05f8141029203041dd91d32a9a0dc4468554f8c5e1bc28e9c70d11a2021ca9a8a2902e2474aaa6c15d20d155260428087236243d40cb908686e743e405f801f0282427caa483732a76167caa6480b84e60e0c33987b990161ee2aa6c8a711a20e64a5788acaa93007c05f953502910dce514894107321c341b98984aa8708bca625533810a022404390892366065c87b54bba8be1c028ebc1711441442e3768334a19f17bc307508f907e1c1a834c085010e41a4847509f817e007c0a495352a7643e409294bb128222fc18b909f072e552a84fd09f219e5544aa150cf810a02241bc90bd032a44a284fc08523ae44d40ca90cea0d341a48858195213d475e04391d6aa631ed43d654bb817e007c0a4953b21f20304a5d83bb2a62514c05f80b5040e553aa98c6f7062e0494a9888ad07325522a98c01f02e254ccaa1508fa11e46daa5dc01f2a7643e40928085010e52eca1295312a99554600f9533a84a54caaa6c8a72a9a0e5c8ea54bbaa7643e4a5d954f914e05c4aa154bb817e007c0a0812506da52eaaa1c085010e550c88054bba976553618b954b8dee55261a187012a8f1cbc4235545a6460f72aa1d1bf032e425aaa0c5bf0bc554d604580872a6954fe0f7819caa7b021404381f103414756044808723aa49f41bc92aea1f343e4455953b810a021c0d15095832e063c84a5537818202d418750cda3aa43340c891fea1f343e4a99c085010e54c287cc01f017e05040ae814901820db41dd89572a6e0754a99508fa1f2065c8475069831e06448345537810a54dc88a9539832a42a2a9bc087237d54d62a085c90b2d54cea298968aa6344c48ea8195219954be169821f04b554b602580acaa57327c643840518e954a6276882caa4f089411386f0aa4b1bc41138392aa47020415d874eaa43085c12d551f81f614a238ec057041e1c72a2cc3e928b154762b583f308b9546e0e183890305546607b9517837a0342a8ac0f7037e0342a89d2b508ce4b0aa88c4ef08b5543e10c8286aa1b03c49ff550b808a01caa84d2ff24de189c97855078bde1c0aa82c6132a074c4438054fb80ba53eaa80c5410fe553fe026943ca9e753b40688087072541ae25784ab20d546868d08374a8bf1b24a13c72b10854686a79831f284e53cc0de820904021c341c9808702f65094a2f5149a34245240a791ad0cda45ea8a4d1290cda4522a7ec6870d1a1282a7cc7e30019517e1d985bf0e2617842ba84e528bd509e0de8209011216fc38985e1284e53e4a7dc0610ae953e60de820929da16fc2ba834789de1c4a19fc33f0dca0d1aa7ac29529e953de2339196a9eb02549f393eca9e706f41dd883901760822a78c1ad020a05caa77c2cf077553b604482d501a14d169a2868d263d53ae16c8258a9d304441c385c92729539e26494b2a9cb1bbca71c5bf0ae153860889394a9bf1c8439a53b980aa4ee2a6ec04d0055536e30086f087470b0c109833d0746095aa6cc1c102160522a6bc4ed08b552de27394b6a9ab070c1c482d50775534e1c49350a9a309b41c654cf85660c4e07680ac861b0c4c05d830ca99b) (q (ReplayFast.packedGroup 6 0x19fe275867f07f2128a512d453106a0b742df95410ae253ec0f2947a93eb0b74512859d0b36167c78b8dbb13ea27cc7b88be307721af40f285e50a320342512c2dd1ba63ebc5118f5b144a0ee435e85a90b4e03445fb90631e59283637986f50dee37245058a0d1f2a2fac7c185b90e2e1c4c1cb83b707720ec434f86bd0d6e38d40688f97204214ec7a785a90b4e419a810c6e50dc616442c7816f09120dfc3dc867097d71bcc37a8f950dee372481083b7077241a42e18a0d141603442ce8f210b3e41845f55069941a282c38986bd01a216742cf90679e422fac831c519131d408637a86e30dca1bdc3798f95141a282c6e487170e2a17142e1869f0d7e1adc06890211c6a0c942bc8a0d14160e341c790630b3a3c82831d0630d360a22831c0d1004a0614830c1e5205f027c0d250219f2e1674790869b1a8a202c0b7817126b22faa803c05f04b600840685005952a024c52f5003907a20043064ff78e2a1b343844a4f8d5e1c4a524c5390de1290624193c1090d28ee29e842e946b101c50bc5ef0c1928461b1938893d70eac38b49e78a82163ca5b857693c7101430649db837a53b24e8c323066925ae0f281a492d31a842fa86708827104c211802a92ab004ca0e4951845e0b9c1504937809602c247ec07b0e1a23f248fc8090f1e09a247ec48d0d2a23f434c866091fb03040108259091a1a5403d88fd12a2241448d8a4e91fb123434a807b123e1a3c47e4901925a183a47ec8fd0186030448086c10d424b3248fc48d0d2a01ec06180c10116022448f927f25821a3c3608a490cda4b3248fc0c1091a1a5403d80c3123e1a3c360491f8182008412c891b123e4b32496c7fd1051247e350868f1299246e125925c8fd70ff42ab448d8fd61232487c41f090523d68bf924f067a4a42442c1fd07b11fae03d870d110a1fac47a9107145123d6247859f11a122163f5888511ea28ec83a8599145123d63f58885142228ea474c22f0c25233636087129193232484084ab20f9232625784b323292306369852a9147008412c488b8dde0cca442c07b0e191fae03d87eb2a762214453888b0b5224ea445d075128205c40428089010e473c8468273012625343468936910b1faca9d88a31182167c03d87eb110a228ca9d88c120ea284c46481fd1116475483a8373072e23344fe900710761c12466c53929c5232603d80c1016a0f742f486dd061d230683a88bf00f645340458089010e1a344648273239e160493d48b783fa0f72451c8852a76228c2d489eb0b3e441c4f348ab8a2217a2451c8c11172166c88388be910b169444290752a76166445f48859146022c04388b7115616842cc888513ce4c24a9a85930b2a20ec4f185af0a5e1fbc9a948b78b4222e2455c085010e54fa451d53b114d22762ff86b70d0d225e139927e8e9f1a7c047c3970e2901ee1b9836f113a01ec3a7808f0fd754ec45185a9123641d42cf891e811f023ca9d88a70b52167c49d90751281023e04787eb0182008412c83d3079a0b8434c953b0d361a3c0488896914316ac2cf89c8912f1bdc46188b711921c042f7883d10862004395860d096a1b2a048d06720d20de404847eb8d2a0f4c04280870d3606844ed85ab1199023e0428089056e1a6c3478699045654ec04786f7126e16ac453408f8e0220f4400808f219e27442d588c2811f023c464474f86de227449686f70f3e01ec487837306de227449686f70182008440082590e02210c395874f04561a3c34c896f219e25aa3a7d53b1156022c0428089056e0b841e683d3060a1a3c833809112e625bc852866d0d9101ee03d848daa761232247c085010e43aa246c8ab091a16944b4448d9156167c883896086f71aac3f5874e848f440c0c89062812302140438ff720d101ee1b9953b05220044010807b07a60f3c995824706f609cc845809112a90dee060802104b202240439151239647348e89005067a1232123c01126560f3c1e9953b0182008412c8089048e0dec247889710a640841339246912f22840b888f120ea16a4474485384c60984816448f8182008412c8089242e48848739017091b099446c437b848e004499583cf07a60304010825905220214044824328421874348837b091a42fc0428089010e06540499061223e0cf449b448d8112228446682e924f10dee0428089224e49d492490b9205e065413288a0848f0f3c1e98291010a0044010827306f2091c857809184861a2c04888c8848f0a5c14990c081230044010824328421a2c047c5ab13ad01ee1b9836f113a54ec8018a3506f601ec1159067114e4c2418b883d0f361ed414d837d05c20e5c1ed407b946a0dec84e807b20ce022445388a11182233437b82e90e0247c442185db296901ee84e8a35112e0dec060802104b2022c042807b01121a4c3488a41142e23d49109155244e42ac90b91e122ce0af44538853114222dc246848f011e02440d48105048e4eba84eca3506f603040108259052202d404483cd061e1a443498a1711ea439c8aa88a691eb0214044836d045e228447a886b11ca074c049909c942f419c46148978522030405a8a1686f70a4406080b504e60de41bd8897215a285e344830f142d42b6148827306f20dec44b8a40942f43c4344868b142e1a3445b81711391285e2ce90ad142d43c60458089010e16542c986eb0d0e) (ReplayFast.packedGroup 6 0x3c34a94b2906309844185251818e016c00d8291050e49447ee82931fbd494614a8299202d492e505898105d62472924c6b70e29413e06380b706213f9e82784b31fcd491e29386970cd1490e00e800f08621a5c2165227a44e4902917c06100be498a916c4652285489e13188f2a4471c04393883aa443016c7f9521780b640f28aac6eb0ae540ae8aa902aa32b117c8ca5215818e02dc36d86690d320c3a901c5ed0c19207e06e805f00ba469493492f7248205440d48033041e01940ed87332762207c1e182c52759207e02f926900ba469415e881f0262094a8f8d2df11824b9a8ddc06125e1453e01793b6909f0074007884ea127424c8dd81952145424e0cb818f21253f668e2845f0a0213e47ec806125e2119c96c9203006a47c48a7520380c2017c931801d001e10bc30f923f04c6238a8f8c6970d2227628f7c061227943b60a890eca3a7018402e915f029e443a8a7c693229e295c52191cb8bde400c3834a478a72291a8e2cfd922f3016c030904a9fb314047ec91790b4227ca8bcd179006a14047ec84f913b21184232845f00b6411c2128668a2f31194800c05b20b53f66232805b1fb2416a7f7c01d001e3fb63498691085d3f66230846500b63f648234fdb87ce124a7ecc45f22f10dee02f805b2052014482e91cf058e0dea7ebcfd91fde3f5c0c88fec9fb33f647ed819520013f660cb818f1fb145e600e800f0d26186c217443b8876250a005c00b000a50228a7c6930d1a294a8a6c30507b910ee280894e825710ec47341278256049c9d747d38fa6025a1b4c3690e15449e1b7870a806b40dc8e594b1006a13d406380c5016e018402e805b04124784893886711ae237c8849179090a197c8b092110622240c19e91f90d8a480c3889214a24f478406294b1016e08248a791cb00ba1c24893887f229a4712893c0c7016e017432f86570622449c8848265230605448fc5127816e031c188805f10f6449c8f78898a29f472ca5880c7018a02dc02f805b20521c34384836f0412404c8a6865f0cae0c4481a8365224e453c8e99178a39752c401a870d06de0d9406280b70412017c02e805b242e3ff48149013239647c290bc06100be119490b926323e347c49b39126a437018402d905908ca4bba90bc06100ba11948cd8151241547c64468501113147be1779254a3c30d9485c51d78cae12128eac3e12911409e030805f00b6409c90d826724a1474e52582ef131900d638683710069474613082632069473e030805b20ba189c825413180c201748d292eb067a189c96a871125f500d681b80350e1a473c02f836523a204c4934926f111a21ec06280b70412017c8f681d510c2219c06480c727fa495417382ef10da22649b194c90a4904c643380c7016e449c132936706224aac09892a4a3a321c4030805f00ba016c7fe905320520cf4893904102621c4432451cf818a40dc8e3c0b70412017402d91c71ffa404c8e5c14d1fe5471e06280b7041201748e3815102a643b28e3c05d238b45840a79114a3871684473510980be017402d902922e605448f6503786de1c3242ac06100ba14e42b9443b93de092c49c4131819202dc9b386570a5500d6386836f00ba46a497b915d018a02dc01a82092422054402f926d018e470c433403580c24bbc02f926d00ba46a497b903722ba1c34063805106d6470c42a88d7026604c488487130e12447c32b8475255223e497182bd01be093421e843b006a4eba884c06125de40dc884936711be10e447c51c384ca4bf49fe92a8a367250c517824b11e5449e433912710e1457602d9058a06f017c936805d00c215d4475870d0e2e40dc8ae87090e26031c05b826527e64aa28aec05d00c215d41e688eb20ab099495450378e121c5c389805d00c215d4386805b20aa230436994830cae282c81b88eb14060bbc125898106d224f2884c0c9016e14ac97b4ffb829a3fea874d10902a2054c8745109a212053c8ae5195819202dc29586930a49453e8a7824b22f323cc0ec88daa2ab098481c515182fe067a8a7c94303b224ba877c15102a643ba8a6c9ad10fe07644bb514b80c2017c3578648a24f092c449511f818e02dca354f979f2e405287cc3a907b543de02f805d07620c941af50f180be016c82b926b04c6490a875c89310fe10e444350e784ca098c91650c184ca219a85cc05f00ba42be18e835aa15b018402f90ab8bee191a460c0c9016e2302852c05f00ba0eac1ae4831857a20c2003c00704a542760d681af26f942369bd83c4a1170a3c192838ea103083c1638252a0fb1414a0087e6a0d3010c0748072a0cf005c00e80230052418e9838556a0c313bc22b4faf8bfe1a1a7cbd1fb04ca47ba3b8c3eb09411d0e2c4939482e7088c12c400986f20a543a18173000600246bc47438ee24ecc3cb874304ee001404a4d79857653d2512c3f90de12836074807493eb07644b9c5850e0d25c637986f7141a514c41a85bf05ba28949ba89f51ca625cc4b88d791c561af41dc80d10b4e386c28c85e503ca16a45ce49f5941a514c41a86f707621bcc2df93751f2e2e24a8089f49f2f283437b945326ea0ec42d48dba9f2b1784a7d930e9ee30eec0688e3583fe14642f24dc981f2178a5f5c0d103ca502a512c377141a20d4a2985bf0de61bdc9ba89f5141a441c2a085bf297e20d4a3984eb1449)))) (q (q (ReplayFast.packedGroup 6 0x38c8298fe9206a4a0482383e1007e1c8482d90310dbe0a94187413380be016c81482bd058a0b1c81a904120ba0f3488f922d2001000625c83a1012e44f422f805b0b064004829846109a6411c28184fd036a00040d9813320810006080805b00a204d43b0875d00fa020c00093a31fd241442608234836b016c06380e726fa40d2099c5b30266016c2c19053018a00640da81ad2436402487b85b9272916ce27e805b012e160c82981330972134c06380c5016e21c442b81f10e761784a3f90350e2240240d685b289fb016c04b858320a604cc269805f2052031c06280b7067a41042f0871109fa51fc804807f0e7606b42d990348e77025c2c183a120021c8e063937c8b67016c82e80e70d8a0dea27ec4b900b6160c829809700be40a419e90410266117c23090470bc216fc388806103e243ac325924308771bac2aa41338742025c2c190010a0644f408084b900b6414c26985b308c2411c06480c7018a02dc0288207031a1c8c21d904109fa1cec19c83bb06ee04cc05993b9276615742af915d29e24cb40bf90088267016c04b858320a61184823873b08be06d409991c513fe4dd4921473b8742025c2c1900100b6414c2309047227a040425c84d30b6613f406280b7040e1c8c104850300a21d840da91c506c6250a281c05f00b640a406382bd058e40d49fa905c89fb016c28184fd01b6272c2658fe88877016c02f9029072e10ea391c07d00fe3fa40cd90088b67017c02d902900a20f4c1e7903520820af4073833d03661d84428836710ad160e04b913d0972465408080c5016e016c00c800f0bae177ca7d9059036a136c2af811f110e1d940f887f5117616cc2bc8185201206542c18fe920a212f405544b980b60e8404b913d08be031405b814b029a404c25c904708c2414c82d87630412177c2ad94fb20b2157c4f08403080e271c34b8a008973016c89e814d2026052c02f90290742117c06280b72502414c25c8209079e410421dc33d08be017c02e92431fde155421d86ef06bd12e604b845f227a0e8402d814d20264a04800805f2052031402e801d0032003c00d84b907a60f3c0fb903520820cf4921861b295a155421781850dde1a6c265934906be5084928890a8973117c04b805b227a0e840a5814d20264a0482984d32002017c81480c7018a02dc028801d001e08040c6937d24863fbc30d903526ea10bc15e80e70d3612a4265924b1fd204b403e80370efd0e8602d921685ef117c940411f836a157c09b409780c24ae41d080610ebe4a7422f8723227a45e40188061003a003c06f9409029e040404b91bb245e099415e94230e661cd439d93b127461df43d48121247e083c1298625023e10c43058236823f08d405b800f0a9a109408f818d01520a44a1c82f6846b02dc00e800f015610b40c693a4812f018404b92f08133007400784b9263652b42164097a81204040a780df0062117c030922f04ca508c39987350eb61cfc9d1877d024248fc86a820f003a003c04b8299095208d4305842e812f018400d80970132065497d8291052a1e548e494d324490486427854d02411e56030805d22d648e408094748e47018497883a122f201843ca87228f7f0bac1e547958ebe018422f80c9018e02dc00d94870ab649ac36c85270d2e1a6c34682890f2a248c48c840725b11e56030885b21a91d8e1b792468ebf031c9be91ba8e8b4b6c23392ec8e474b6423392ea874345e489e8061222247f4a0091f707420acc03080c7016e48341ffc6db061d0e8603091d30062428c06a83a107fe1d0404a829100c201748af805f23d6031c05b830b06da0d841e68871067a48021ffc3a100c2428c06a805d22be040402f91eb23a600c422f87370eae1d7c9fd811f28ea47942a69201241a213ca41920508ce48221d0c0612146035402e915f0202017c8f591d30062031c06280b700320634849818306ee1c8c90081b3058a0cf4a3a93ad0ec6098c3df91e507420ef4185829105460ffc8f94723803203140c18377018e02dc03083cd2a3647cc9fb83ff80be01848f582130582035403e845f00a2007400793ed0f261e5c39b87230e8a4fec40a91e509520ffc9068795240950068bc911100c2017c8f5826523a6016c02e816510cd4e962a6811ea22350047ec9179222244f40a980dd0062502408081a927493f662eb8fd8a813018402e919aa803500403092eaa22344f40c6819700c2435405b800f22214e66a1182bd2731500602e9179227a054c02d845f2802059493581a510c1500689e9401032e018486a5401831a02dc00784c901553f662ec8fd8a7e7065c9f947218102084c39053f381ae025a9e0c6b70c954ede30e8668a6fb1b6c990526b819202dc264926b0a4d4dbea1386c6a48f032405b86d9248d4bee14c8098a5df210c383522d8daa413a910c27326051cb63968706a3df018402e86eb0aed216e14a92888007136c02881b50abe216c06f8265057a1d1c9dc87330006019289ec05b1fe644f422f91ef08c64a0489d513d80c24884916913ca42f40f403092b9242e117c23192812569485e0309217257211949615001a5524002960c46325c94aa623292f8a523032406380b725ca1b7c93fd27f0a4d1f6616087d8a503032405b84c51fde149a93fc69b061d49ee48182eb11b549d64be82eb13e51e963be87a4a4d7) (q (ReplayFast.packedGroup 6 0x169c79353b38b3616847cf4bef8b3616845f753b18ffa1f1a9d7c04d08614eb611787029e4b166c2d385a11e494e9628d86e0a74713ac38953998a621c9a9bec3b50e2d4d5e2d08b82a6271f0441d52fb839a528297bc5ed0de61c0a971c0cb04014b6e15287f4a5ab145c2f252d183a24fa2967c04901614b060fe85e2944b0fdc51243a5864a0e941c74bcd979a4b045e485a317b54b062d285ab1e1d2f362d385a10b522f32055c04901554aa65f285ab1e314a4673685ab17494a062a481810b21137e26f84a2a4d70ec438b525187e2139c251524ba5aa4b4423092cea48f11f40238484a48700044d6522f817248ba91fc1d503a22c82875d0eb175548e60ea8a72a45f061405e8027094d48b62138558a44f20643fe8a16a44b0e642c25223800226fa4bbc00112ed26e600089b8a437140436352178a2a034290ac543005548369e88700a4131fdc412520583c20342900c3f9094d47f627a86c6a3ef17d43799222a3e717dc32551f18de652544b451eb8dd615ba8f2c1c1021606128e9c0f90a5547261d48716a38b00ac19691bb8a8a1bc28d0c7cb078546562a2813d0aed463ea89903ca2f311343a2475b8eb605aa8b5d4c51c81457e00d80c7051d45762fa942ea28b10e43144677901e206433b513d8c96191432b8454a23f14442f045858b0a4c22888c1b901a143de2039504a1d7074c56e49a180022682860c21f05a60a3a851c4710c96198283ed115228617648a24d7981c241f2004c2bf00111e1e02b8786874703646bc41b383660e8a84bc1cb29d11aae27a86aaa0c300e497d472180ae1c82801d2c125e140060f885e29fdf0b3ca8c484b82a6212a13bc2c304ed208e0a98822869308841a4437b89a20dea7f5c03727e53f660df918e90430154410481581aa205227ec1c509f928360218a0c97970714a3c49ff8d024d5a4e5c2d32625230642788c10159248e25284a300520fdc3f9828c9183005400b8289019e128a003c627000d216e0bf859290af05fc428c5910dde0e4a427c0bb017a0a2401484a2906307dc2f2481f8c9e1c223fdc21704b11fd619283568f9b1ff430747a987561c523c4c8010f110d261a4825c8f2f085c12e47958dda191a3bfc6cb0efb509c383477981be001a3b1c3cf23411d7e1e981dc8ebb0c7c1c7475b82da051a3aac0ef015d002e27582d70d061b02003c00b000d1d162a085c90add1d0e2e494be8e77166c2d485a7179504d609a9539237d1cd6582859f14d11c8e07d80f70bcd1aae23287448bbb17dc32145b381e60c422c6d05b25524bc22c1d0151fd63ffc39e8ff48ac310242038c728a5b184c281c92d0d9113f6089874289732d8c5b6840916c910de10c824287c71bc41f683a18c0600aa1bdc3e30956124a17bc63520c10a9610f852c84a3044c2c69394846b042c9e94123885e10cc22f854d00ce1d5409141dd81ee06d61858695062101fe03f8105035a4eba099c07900ee02f400b845482631bcc2f68121a0061c0204bc52908fd000602e845f012e0004090846308ca465c94091a48243017402d8ffc823f0c7419a40e3841e20c204cd3ed0f2e548a001c54b0de1000689e81010742025c22f805f00ba016c000803108c611940a78003200249a496f809902ca1c8c95280df2846099415e87330e6a1d6c9d893a302424904128820f04a6047c09892f68133026404b800108ca000c800913d0742031c2f480e326fa4a92071c05f24d2053c8604003813244f4000814f012e017402d800302ca038c09981b50b7e221a0dad13d0002053c04b805b00ba000c0b2885108c6117c02f8051086e0bdc9309291240e521406e81a9273104d60cb818f212d04ce22f809708c64a0497140e38b5e157ca7d888680070bdc04c85df29f644f4000814f012e118c22f805f24c24b8c94880032909026689e8001029e025c1d080e3026616bc2af94fb0132221a099c09701c6117c000913d029e119401881010742031405b805f00ba016c01a889b02ca465480092690266081c0c6921527964a92099c05f24d20f4c9528265120d038e22f80e3012e00040999281258104ce06480b708be038c29586c3227a00040a7809708ca118c02f86df0266521493091f128460af426e86270e661f34355413388be4a04071c001012e1194231845f00c2017480092df01c615d42d78855109e04d43838845108e1fec3e58132826b017c934884f244d038e04b800108ca118c96f805f24d2400422f80c9018a038c2af856125ee1c042ea8845108e52b43fd87cb109e490413188f30267017c934924104c617742d2881e81c744f4000814f012e1194018810100ba016c4ff88870e0e059442281cd0ff6177408f85a10b4a50ec3ae40b38b7e15d204cc371141d000689e8101012e117c02e805b097200048098165035202cc269843709b2414c443813720a221543ae809911061cfc8238403007e22049f984bd1fd102ce25c805b227a0174000816510a2404c02f90290742025c22f8133067a410407180b320b5038e02d805d02ca404c8298fd90bd22232059c1a900be016c8148101019202dc0289483206a0af407180b327721de42af915d026a14ac46086c306f504d606380c5016e016c2eb81dd031a063ca3f9008826721440d4805b00be40a4080845f018e02dc02888210eba04cc3b080e501ae) (ReplayFast.packedGroup 6 0x141caf986931202486c389830d0b323b5458295b10a020764952932723f1486e28395f30d26240434f85991daa56ccaf0921a9203141cac295f30d261684480562181e20692480ce5f1d0a3a2c67f8e890a0217bc63095cd045e240436545078a0e57ccb0e94bd2a35587e2cc8ea2ac3b4de418f95f89ad70bbc6b5561b8bea1bec3509619849618aab02c0cf2c09583e38a960d89e21c5a1f1c17702fe58240bd80870d26175446687172c1a103c20e854b07c558360bb8087242e583ca7956058766175438b48cd8baa233228ac5cd092a164a283d5f30d260dacac2831f26f2561caff85a10b3258540bf817b02ee050428a960d2c0a141ab06d4410e1250046988f5b1d02195cb0582eb04be3d5c1868c9b0d825832b02c5990b425824b0383fd08323a04b0295b28a2b1454264961784120692b0ac31f26f255fab09c7c50f360a6ab08c3c52c0b1f14b00c801142d141e2838419277f16647aa4507ac0258149df8507271e1b02b00c7130baa141c27684e92c01583e04f84ccac1b092c3509258ac1717442248574ac13581438984e90ba9581e9df87130baa13b4b00560589d6289425352178a0e485a9dfc4cd013e580403093beac0700a42a55601899a50a423f55ff87661c5416b949aabe757ccafdc3a9063e0dbca4d95df04320cc23b3c7670f8d24260bf8908abe7561418f93792be657e43fa55f38b324de418f95f32bf657fcafc831f1dde32cc7958d4f080a0b9c47487fd053957fe18f95f91d4557ee2cc93792be617bcafd85a3063e57e418f8ec915f2322c690806305ce08bcafec26b0f160a72afdc31f2bf657e473855fbabf60c7cafc84f9080a2b64af88c650c22018c40387df08d557ee18f8e632bf305fcabf55f78ab60cd402695f587da10baaf9d58526c61a727a5cdb5161204bc7a555f19a0608bc63255efa9220e4c01295eaabdb0fd422e55eb8052152ca9355e984964952aeec38904325772adcc31f06de56e2868c40325be4b7425790d0abcf0b6c0b9492382fe248aaf2c5a31e2d5616ac2918782fe0c7c491d34d066923061868eaf1a0a361c56d8e911d56569409786a1230d213e2c989231182213c066956cabc716bc2b255858d2e56129e8cc9b05d6574438385db27a1578639587c8abbf0ea4a4d95ddaaba0a22ae5c3972b960a6aaedc43925e1576632c8708abaf16bc3895585ab0a3c92aeac4fb2b75574e2a19316aba30bbc3bf55cf821e0512ae6c2eb05d23182ae5c26d2935572632e8708a91f523c41486c6ab8f509c36555c585d60ba463255c389d21292ae0c2e90d9156fe2a186f0ab7b13fcaddc2e90efd56e69a68330ab6f090419a55b589fe13e473455b3960a5664ad8cf5b05d634c2ad7d5972b5b012c0d153538a6a16c49a955ab8d42486aa4ac2eb0d91108e211862286d70c941d894952a4649ac38a836b13fe15a437848258f822092ad4cf630b4e3cd279bc5a71e6d569617595a4ab4f085c32355a585d2319aaafc3a92abd568e27484a2ab4317dcacd553982de54e2acfc2db04b156762fb8622ab371134321559983b20f2a792cf251ea5565e0cf81a301d602b2acac015005210b27a9cf530b4616647864f539e1e16747a955938bee1bc2ac8cec70b463b5aac7c5c92a011cb600089a68aa31cb42a84fa38b42166c7d1558d85ce0f0aac5c59b1d39552605f954890ff000443f45d9a5f2484c2ec92fcab1316647ae5587810e0084a4855858ab610a420f8417084a0c7ca9d8335047655dc000899f0b4626b2ab0c3a923921c5427885d5017e5582ac1c4a5274713a49d155818bea1a84339557faace0e3cabec1bd033d55ee1c78391011255c2abcc08701120e42abbd571005655d60bd9490aae754cc0bd9533292a05dc0a152db876252541c6815d25b555c6195832d005555be0f681a501d205926c1c7010dee1bd46c1556d84120682aafc3910112557aab5c0cf017a0c3aab4c3a907b1559e0cf81a301d60822ab2c5a30b32368aab1c2eb078555860e29548aabf0ea49b083912abb0b5c38a4dc18dea1bdc6e05495864a0ec4a4a835eaab70e344ff86f0aab334841748c8a8e1f193c387555783e60f6aaaac3670285554e2978552aaa3191c322954d89de1152aa4c0cb03964d823cecdcb0b3a36921b5c325071a0e3c152817702f60daa14ec79d0f8e0f0c1e58397039a0e340d2826d011a0a72a9fc2eb0f3a1f1c98082a104da02341c681a5072e07341e35539839a067aa99c32507620e3aa91c32507620e32a8dc5a10b323d62a8cc2eb03a2478aa89c5a50b462f4aa7ac1410aed53c62d185991e5553a62d2859917e91fd62d185991e4d0dae1af87f506d6050aa69d4d30b3a166479c54d39f46168c79754b58c061bc2a50d4a11f46167c60154a18b3216945fc5495854a0e32a48c393071e0b5414454899bae16646e65485a90a39cc2ce8e9ca90b16642d18e70a8ff3cc4a3cc59d1f3551d65d38599175151ae1fe93f2a87750ec5eb85a3180550ee2d585a51e7150bea1785a30b4a2f3aa1cd4391ce616ac5d454398b4616945d1542f9e6216ac5fd541d8a7601342ac54099eae167478954019b6216646d953fb9a62166469953f78a6a34ba5edd3f70b32167c5ed53f79ea616945ec53f58e521c029f9d503142d4f2e29985311f092fbe2d48bee9a9b14cc6a653b98b36))) (q (ReplayFast.packedGroup 6 0x16643e64f539ea60dd23e6c7cd066a4d340bf822b2b162844ae28d4f1d4632cc6e893092bbf0b9c14e55c5a6ea541cad8c6f50dee36faac5cf530666089c1ba47cd866a1f349e8d5df27330ea410c838c8f9b089c19a934d02fe1f342cc8fb48f9b17bc1138335269a05fc11585990b463a9c6a995f30f9a54fa7a9d3752ae53d269cc87fe9e3b1e6c3e249018a86536a0d0d5850c62240478e8f5f2b0a0684aaf817f0ff90686ac287fd1d520c7c515817f2a661d741c98dd7072e0ed42c285a7039a3cc40d08515013e53b278ec6312b0a3c74aaf817f0f113c7648095850c6216847428d350b461e24788817f2a6636d498488470f961d7434983972ac63daa480c631044e56147b69585044e16847df4631a7a23d4c4808f492b1e18c47a996091e92563c4808f1d2b164ecca4d826d0b363c943498fa12b62585278ed58f2b160ec41cb96172b8a3c72b0bc2eb0b36372c9fac6f727e9562eac7958a9ea73d4c9e8c3a9063e4f42b0ad52526013d4e4808e831a663d8cb048f492b1e5854a4d826d1ea61a4c7b282eb193a08bca92829aac2b3a0cac78397076236cc37b8f250d263d94b08c2eb27e958267a4958f1202089c7d18f669203168448056078ff24bba6e9cdd30d26368a279c6bd09e558166c286f72be2541aafec5d10e2557ce7db86931e5d240618f890127f70ea49e8d49b2bbe086419a5227a44e55fa480d5f31e92563c2cc93fb1e4a3a0434993d112010a7641f829cabf708bc8c3d1870e0d026615d8098abe73d24113958f2b1157aeaad87149e933d24aaf817b02fe0ea4a4d95eb2bbd4d86136829aa30f4c448674f499e92461c9b0831f2bf657cc5088dc1066a08aca8393b2abe7089c8c393611e9255ccb15859b1ef6372caf98b14abf73d248c382271f453d2611393611ece3d2437a8f630bde34cc9d68c9cabe704bc1ba9188ab8b1a4c79255b38fde20ea9b0c5a126c151e61ba8332a6c3461c18f822728f228449b055a9aa0e3a22a3cd187063e089cab99361abe6562437b951b227b17bc516d3df0e05206635a935d0a0f555c06843e38812101c7654227abf6089c283958507c63cc4b0e94788ffb166c7cd43e38a0e56141138ea91aaa1ff47cd859b1ebe1a4c7de82eb063e4de4a5e8b21066a3bd4115829d19721e2c1f147fd844e141cac2817f145a4de49b043e380c609aa113d5fb0a0e089c6ac8ead26f22c9418f836b1bb20f8c9ba96151f1205fc0bb83350dfa04bc9eb822b072e32ec173829d0ffa1ebc1a186e70c1d0f8e11385071ec60f8c34995a887c7089c283836b27663ab46ac8fc305d637649bc8b25063e05fc40c934d1f1258ac097830d197608bc8b44227a27a089c1f193751e4944f61f1903726ea1a4c11385072b6644f42cd8e831eca0bacaba90cf045e3272adcc2ef0a06433aad9ce9d1a923e841759575219e56c61178caeaaeb202440087cb104e55861e1874f0d910f8e113956107c5213e012957487c75854113817727ae0e1c1f1836b29b2141cac2884f0d3a4d8cafb540785ce56c414e48c1991a1674657484f866a08ac9bc8693297a0c344608d0519ba35046ad8aa3184604bc42748c1918256cc65e8b271df60b9c03195fc9183361c7488eaf15b6569446053d78e2e4d0eb0785d487c7089c1f18f248c63166c6a443e3844e58540bb831f26f20daca6c817b0a0e561434993d70de218c41f191648c631c2433186010c0618c431787130baa4d0c99c820913d302940d243e38a0e089cb0a93790d260daca6c830d07c6166c7bd8dcb162a3e84ae288c1825e460a1f1c177063e58249bc960513d20f8c46080bd0996585a9ebc2272c2a0c7c0bd95850a964efe014801727ad45966a4913d8b3634ca78ec59b1f41230604392172c0d20762768712844f05fca03822690331504403c17f277d089e0bf95b9295a4de40bf8507100e169c1b5962b02fe141c18f875d2bfe0e4ca4882a5003600a411388c1103a2a8c40c8afa9183369440c8cdc903b0dacb158507103a348c6828d4118461a4c097830d1ab6213e1779182903b05fc18f934d07265244113802900360a94aff875d06d658ac2838819109e323478e85cd0e2208bc097913d22ca092c799481982fe0e4c13683b5072e145434994f3013e06840e680f91032511cabf84890d3e133489e83fd2c22230240cc819103a1ff43e583c5236e319a403cd331d06201c18f87c507261e6c1368c9d045e58a2403cd331d061d741cb83c305ce32723efc7df100d58aea6c8145004a0cb4a48562985ce0a6ab13c2ef0d9156661759598ac47053c8c155f38b425002aeec5a127f54d860cf9567019606f49b0557f8bde19caa92cb05219d501e2a093bf863e3a96a929490960b1e844044507abf6141a480c5a116091e262d093be8a0f4de42834767a80e1b2a283c9012c3a141caf9869306d6561418f9375066a55fc11595dd29360e5c75287890b323e0c6a88b1d196a3bc46e9812f03b2018c9f4876702b11e263c485991dda352c28096248f131664b1185012c4a30846a78aa100c60bbc867878904d5589617593052bc20f0ab11cd131dde56cea9f95b18ffa433a752d5f32c3a1a4cad885991d4956c618f83350456587428395850b32398c7518d031d3e1404ae290cf243724b43654901ac3a1684af9869312022c162cc8f5a9203) (q (ReplayFast.packedGroup 6 0x59248c6564da55e592e94a83bf23fd59260a79040ac8f493c8739032ac8b05e42ca5643a2fe0cf49275641817a0334104563d8c9e191a902c1ed240958e60df819eac6b04342b9563383ca0344b02c09d034957de2a48590abe70b4418855ef801e007402d8061086611faaf5c5470945577e007801d00b601842198482ab8b1bdc9d68c74ab5353640b25587a932526a730c57328a215ba6bece611afa04bc56a5247890a491c03855779b162b7c0978e96aa9317bc4f1553fa9b2067aa80c66925914fee0008914a7ef05fc2ca53d18bc217a42e181e4a7330fa422c536d8a1e1484a794f838bde19c214ec1a1063e0cd414e81f7034a01249cc82429ea70ea41c6429d853a3d4c7c1508f8a3612127a9c1a10d260c7c19995f726c628140f88f529f070a7418f83352b0e068434e855b1f06109c26285c30bd257fc121801b03c93e0e2ad84c50bc1248e1179504853b0c7c14e484f8a6614c47c1429d853a213c0d0848f03ee58fc1d4838d07b60c0436e82891062006c9b6484f92460a7434e884f0342123c281955f0752423caf5513d8b3628b62d38da286d704bc8c4429d863e0a741b5892327a21a4c89e8a2d1ba7166c2d38f2a945b166c34986c3145a169c6e986f7275a322a516cd2119b61024516513d8d264f4449186030d2644f49fa859d1b421bdc9d68c86a7eb167468e513d9a6236c437b93ad19353ece2ce8e6c945b1bdc9f9429d86d6248c14e869c8f773d6c2ce8f168c073c542ce8f58853b180c9e887bb0b363ecc6e88d4f1d464c24175829c8f774f440d086032b0e166c3dd8a2d12e235449d68cb4945b166c5168cdb0dee44f2516c59b2c7e28b449f93f50de656c46e785bf27ee089cae253f5a75a30e2516c2eb2612210c423872b0f965582403c74f07851eee2cd96048efb14cc2988e8e8c07180c7ba8e891a720bac69c8e8927a236e414e93088c07561c0d0963f27a228b430185bf106a514c9fb869f072e201c3be8dbb13e61eec2c2477d85d61df436448079b0225f437b82272b52179411581f522a60cc2301ca2d0342180c4b893ad1945180e9e8963f0342213cac386ff2bde423c37895eb072e0ecc9fd82eb27ea24e4b1e953f0b86129c30188071b6e52361fe8130a7f7423c378963f0dfe39fc4be86f52c7a54fc9f985c3094e0ff44034a2da7a217bc66c86f714594f460d083b128a6577a1b5c31f06d54b6e2df8a4ea40307c4aa04b058b7e2c14a2951d78b721fca8a2c6a12289140e1d4945286d70dac28191d7034226842da9500a3af068434e870923331b3441a45038a060daa8c0c1f70bd1454e0f88762a00308bcadc4503ab0e06842df88352b1e58fca29926b27ee1a7c1cb83a9160a4004281859b1f69140e0d095870b7e58fc9fb88350d3e514c1cb83a924d62c1480081a10b7e514c9358b052c7e561c9fb8f95075220d434f958f0952166caf98ea71aa63bcc17585031469400669e89f71d1a231c1138f790bca0bac0e686c92bc20f1a582c70d2002178c0fa876295f305dcaa4472d960a0a822dbd587034205fca4893590036034424a85b710b50dae491872d06d626864d0859b0b3a3c624d0cf5d0b4e3cba1b5d63f12460684427958706d61a740a489a1138707dc1d4915307b526860d0869d2c762be42cd859d1386268257cc69d26c610ac1b591d70b4e58cc7388da31e3634849bc8af9191604bc17391810db646628ebc1a10d3a58ec4f289a1918e170ca4696348e5b58fc0d095870e5a26840fb83a907b60e341658289003658e24d0c9a10b363ddc2f78e8d13ee34f4b1f89230342213cac392db2bde423c34995eb0de258f47bc83970766170c17583c324021f1440388010ce926864918a272c7e0684427958725b64fecaf7908f2bd61bc41d9953f2aee4cdc19a472d9246068442795872bde423c37893d10036007402d80610c12475c396859b13414e869d094c4ac7f0ed40bb838eac7b4fdc11385e503e251e2b19c4092c6558ee1d995738d6a1c5296dc1a12b0e55cca9183b125b61c5416b9639844e17a2b1bc5c30e3158d60f285e8ac67101c76448c7918e1c4a9fbc3b3071a0b5c38c496b8a664fda301c1a102ee089c3019577014a57142e1896aab8b1c4c2f286bd03c9561629985351ea11eee11387baaa7f0fb41fc8806a7f7029419981a503e20dd28ebc51123ad4f460bb89232b0e0684aff8335266e090c00b804d100e4e8c253508f82ee152c00e83ed07ee201c7dec3b32aba0e32403c227099a066c04f85e50b860342113c5190a1203420d0c31f03420cd41158631100e5614ae28f9b0b3a3cc46aa82271f7e1a4c9e88fbd1d52423ca9f4807863e4fec18f81a1100e4dd4aefca112ae5201e40381a12c6618c4ac2859926ea3a7c6a595b10e02577c6584807834214ec40356338c62089cac2831f066a4d340bf85991f5518c618f8630ac63166c6e5562fa6ba0f72b16c59d1e69562e37883a18c020e82a03c2e923053e260bf838e8f9b0ff4aa94631a80e1f34ac58631066a4dd42ad822b1f120ff437a9504ab17501c0d085ef26ea0cd411587cd27a2562c5088dc10e0558ae37b93acac5310542ac561d809a10bcb0bc0290485501e3e68227066a08ac6ae8fc527a232fca038eb0a75b17bc9d65607ac0e183ab04c3fd0ab557160bf853b1d491f360d0833527a2) (ReplayFast.packedGroup 6 0xe5c38388470f521f2c3e18986a0c31a7c5f7c94d130e2f6e1b090a4929b1c1c177945e90831904b2e47f186c60cca3f6cbef17b51f7606c9060824700c4091412780aa049a3b0c0550ec11d6e0d3909c8a2f053c8704253838e2102002c065000a094a245c04527050bf618182fd01a111aea5385e908d636ac28885171b3637ac2458dc70eb6362c3ee8829105e1fc43e587ed129616bc2dc8dd10a6a4e2c6f386bf0e2a31041cb87c292971c4c16e87168fdb11ac6d585171bd625244a682270b8a1d6c6c58717072e13d4b6247dd8eb6362c2358dab0a2e37ac27a96ca8eb71d6c2358dab0a22366c2458dc70a3214240a5894d12925ac438a87170b8a034435f8de708b6310403c843900c6412a245d4a72a8111ae23593750b4e36e2235d4ed1b8e11ac28d8d9b0fda1b4c3578de708b6576a235c7ed1bd613d434f846b265237b42458de726de4e32245c6bf2d9911ae6e394ed095213d43ad814b0a4e02ec05c80d301f603d436081470eb637ac34f8d9b284e37b431284a912965b3c38b85b91ba2129438486370c9e3784620840500c64dac9339035205211ac096848b01c61f744008612a84f1b1ca138704ad9f529c38885e2ad9b529c4a689492d9a4c3a994c51b29da4e3c3f686c105ba4ca438b56cd8b8a178ab61c6d90e111fb699487128eb71d6c55b87ed06e237b2ad9c6bf0e291fb6b6187ed1b165b34b6785af28a6371c2dc8dd10a6a56cc6f586f509ea310417795c7ab8e1c02ad9d4531b8e146c9c98d9b1bce4e2cad9938cad9f529c2f156cda94e178c3f68d8b2d9a37ac1cb96c309ea16e46e8859d1b565b16b1296c4ad9b5b0ca5385e30a2e36ac994c5b90b3a374241fd5d118811fb63f6875bad862adca53894d129220fcb2693291b36142c3ad83d8ac9b514c41a83af075a139406880fb07b9592ea408718a6532adc3868dc708be529c41f96c3129a25249948de70872592c3ad845b07aa4bc436f8666ac97529c2e185e2a6534ca43ad94ed8b865aa2994c7150e2e0f5435f85c528191d6e1d796b101ea1d6a41fcab70e1a37b4b6194a71292362c41f850f0a42146c96486d30dbe20d4b26964b0e0e1c4c4238c410b8a1f2cac6875b29da338c9948a0d056d5afe21c92b8907f1c346f694a72d7e20a441f87010dea55046e356bf9b165b0c27a8deb2d7e1b2ab65d3052d8b1a6c67156c3a94e17a2b60c1492d770c8c19956b7837a0b742f093d581f24f52a53d4a72d6e2e1aa53d6bb0e2e1c4c16e894d1292529c0f256bf85de3102b5bd6bb0e2e06f438982dd2d6e25344a496bf156e07eca5380d0ad7f06340a596c304015adeb5d96b70e2d5aeeb608deb2d8a37b42df85b91ba20734b5d8d8b2d96211c3e587bf19c61a6cb5f56cb8e0a371ab5dc5b91ba207dcb5d56c58e1a5b141b78d8aad931c5416b8fbd072204440c256c5ad8a5b046f58709188215542ad82ef0dde0ff430d9575066a3784b63c22b0c255b162dc8dd10b3636e2b60c94d12925b04389871728c20b740de80d12d8703e42f056c18b72374434996bf8b3a36aab5ec1ff2d615aee2cf8b86878f0bac1e356b9897e15621c0c6b307015ade4a4894d03fe5ac42e194a70e255ad6b5887150e2e0f64b59c3d72a2b0b44a8a56b1875e0eb406856af875a1c5416893daad5b07fc1ed56ab8b721792b54c4e50e255a9e898903d029e4622b52c04700ed5a8e025819ca857021c042942aad43021c0458594a007400c82d569f827a4552b4ed2c70abe4ae2b4dc32723755a661cc83c2ad1b55c4015817b0a8a5a32b4bc0e901593ece7d98e710b4e3a02004c0d900115a560fb81a4ad27003c00e842cab2356442d085a71d950ca62148328ad2314ec29f9394ad1f06e49ca557b805605ecabd568d82720452b45d24520b6098c937566589fa1552a5fc2412cc943a6139829aa02316d4a5f4fb38b363eca7fdc07502c93fc687490111ff63fc2b44c2930785419e20b9066aadb55b471c859d1c2555b62cc85a31c213c66ab68f670b463c62ab6c5a10b4e3ce2a15c0b5017e55b2914c08b285542f60e5838ea16342c493b90c3052e48c2858d0b105260a6485e50b1a1620a5491456879892169c625568599fe168468256838b425a062d18e6cacff02d4060830aabef05f4afb428b85960a2ab3ec5410de159ee1658286acf307040a1567784320a32b3ac1c102160502936c1c32729415682c905524d9499e933905104ca4a82a15c3eb005543b68ed911521da3fca09bc101026d476e8ed8ffd02a645828edc14d029e404a89dd20724c2411c94c913b2856476ab39c3f70941485602e81c7021e48540a4567186b60d5c0e38142aba759ac8dd95d2acdf40f494a826524b559b62768456acd70c7437855a38a9205f4b3495a30b2959a62c78591094605f499c566782f21642b24d64922695996b238332a4330c9c37847f78fee19ca873c3e92c8d40960ec93e8a037409480d90e72431598e08786f0ac8f0c84191802a8653105cb2c4327864e0ca21f7c04b07dd4096812964686530ca4015452589c61492b30cfff0abe4132b2fc00111bd597616d825aac7358e4ab3565b866e0cd418e8374acb3274419a8321005540961338261204907860bc81e1033d595e81f929704ca4972b2ad3070aa9594e0d281a303c24e52b28c6ef06ad593e0f885e6ac93))))) (q (q (q (ReplayFast.packedGroup 6 0x53b41fe869315f610242ac8b06a9db2c442ff8b25254e2c8450b87f910864d9c3838b28a39708bc5454b1196224d9c5944b11a54e2c84349868915f62c948e58689164a1a5455186af254e2c8432a8643089a2c4437a93ad1515472e575840523954a9e34b92a715f65834a768375063a564c2ce85a7162a14ec58354edac1a53b434c8aa3254e2ca43488b272baa17dc1b08ab32612210c39586c90d3e191438a821f079a0ea43459279159209cc592560da9da1a649538b29011e223c3488b272baa17dc94b830d243e2acc98488430e561b2434f86452bb74f7441595d786420cc2953d5c915f61a445938aeb09f65754953877f16514a9eaea8afb0d222c9c57584fb0a4653b4953870b06de1a6418655d58d222c9c54582e90d322a8aa76c691164e19443278a8b29da2ca2a8ac467253153b657586990d2e2a8caea8afaa9bf5a6c01554438c7e5a7a90fc3ab13d61ea41ec83d7243713c4a8a51c1a436184a42dc49910b546e62e98716a17b071485e502b8d6e191280fc5412ce51f9e12587e68f4b1e94815901e8f4b1e94132826324651e9690f826724ad0aee60e82ef1a7508ce06f82bb042200cc149826705ea1e9411951158e26510c38a404380865a5a887c04929654436a818a34a10f065c0c7908689bb125c1fd400789ba001a3a8c1ab01ca1d42882d60d0d81440616b828ea1eb1bec12582e4a143138422d4731a6060e643985091ad621c5a6e4cdc90bc141b68368195031e4282836d091032e46e2832d0f520d93fae7f59064a1fb41cc8808191222943ee87d8191221943d6887819121f93fae87a819122091dd60cb81952381077e06b81971fd61dd40ef48a3914603429c1c0332705529e1329172a8fb460c0a89034a8bf008c217544baa4e0a1aa02c4e90ee14e2e37f8668a707099c032536f898a1b7407d852680cf00bc0334d958dee1bd46ca536b81720334293531d821e052292fc01324bd0dfe18b837ea5c35014a4d52ad838a060a938c1c9028d497e013842ea48711dc2f44bfda63a17a25d6cbfd14e207645d6521181e206ec104421f843e0b4c12c51e18ff6011405d8070a367559c8afc1bb033d042e0859678a1c303c41044073828e051405c801300e50fc627383f108b9418602a80570689409e24c8594a02b16e42c84bef85b6097a51cc1c7028d28de17086ca94674c3c2f34a2f83fa16fcb2685e694571c4c2e484e9094126b63778570925b1b1c496860c930f1904241479186c24e223bcc36128b91d2602692288e7f1724a3e449398fe32043508c828507189c95d427b857a1de20dcc28304f6068200cc19b0372060c00c915881370f9c26c8059010606b43a887490fc61e4439f849327da05c404d49658d261a6c186494d844609724a1c0f10bd110fe26c83e7087d248610481d911e7018402e91610abe482a446c311203521760a89210849f093c315400b80161c62429c0c9018e1a3c34a86c08fcf0c5c1a0479f88c64b82390c7b506f90d6e030805d0a8217242bb42f1829e053480a4127a9be01a2047c8f3011e049c51c800126c626b2172c31707320d02093c127145e1bcc3cf808f0d2a023c4008127145e2484aa186911455049e0478001135a041e32a914a811f041c04787091471023e1728943000226b40838a370e4228ac047869f00c2016c37b870112ca210c39586c90d8e0bbc27a898709020db41fe888d2a0a049c11642e5946e023c34f805f00ba478418e8a3905e20d6a083c107011e1a7c51b8001135a195c51c82e517de250a178c361129a261a172ca37020e00044d6865714721c84515808f0d3e1bdc380883d1086200439586c905de261c4b2836d111a049c429822d85c208ac1309026824f28dc047869f0dee1c04421872b0d8e1b24178883d102e0004083862510ba134c09383e108821f543f386b70a0a28cc2558f82824f0b9417886f70e0220ec3d5883d10025414306822d0462098437385f1024e0d124b2ca37011e1a7c38088430e561b24170883d1002041c02f805b203608ac429d0cf0d6e28ca390c1070e4219449214721a15a041a124c5f700c2017cb1e4107820e28e400089ad049257245154249945e041c51c808f0192031c8f089430df646cc360869f0bda18ac40688012a861a3c4904107946e28bc047869f0de61c04421872b020e589c4c34107811e032406386c1145e1bcc3808843100a1a7c5ed91b30c5617b43458a2a811f4dac8308a3700be1bfc0838a2f0de61c04421883b100a1eac3d48943236609243508a33011e0d0418b89650752497c345866084931ea48d98a2f00be49c431586610bea1a2c5194107946e00044d6805f00c219243288a2b20c2217402d80510c961ea42f586ed0bfe250c38a8a330dee0e5c1d487010e064fcc4b2915f107a210c41d822b04620c5c39587ab06620d04419954b079e0f34130824904c6214c1f28107201e1dfc364872103520394a25506180be018495691f31456192451b8001135a195c51c90e120c2250a9b5ca392bae00d2956ca37130e28bc05b80c706220bbc02f925505de018494e86272559438651b898705de02dc06383110c161bfc02f833921c228cc9b591b30cc2495a9b5c06100be4ca62ff864aa1c31bdc4c38001135a574427a806100b64fcc84ec3fd08fd4186030805f00ba418432586ed06be) (ReplayFast.packedGroup 6 0xe5c34f86f709ea1b1c41787cb2ac61a7c27a86c7104e20049ba895f0762336c6d88a350d3237324afcd7312be25841dc93d52a812fae35e86bf0d3e1bd437b8bf309ea1b1c41787cb1b9e2fac97d954097d736fc4fd89fd07722faa6e7c71728a617144fd89fd17d7089c5f58f1b0b562f9a5f9c69f0bc216fc37a86e30e0e20f442188170e5619c433986c704e612b469f869b1e35286685f86f50de61bdc6e78f9d1efe16fca2989eb072e0b747508a190d8213942f28a1d839a25ca50cc6f30dee373c37a8f7f0b7e514c1dc93751eae286450e96190a422fca862c5a9177542fe37a86f30dee1adc35d86b9143a373c7ce8a191efe16fc9ba94531eae0ee406890bf17e716a42f281f517e542fe37985192167169c7944fa192e23e82149d22b218a42cc14990beadf344e4233904aadef34542cc8d12adeb1a54b71492d8bda24b2b73c05f2dcd4c9607d9324ade71a8436356c787fa5b1ab78c273251d5bbe0099596addb5074a455589847a0cd2601cc030b5216947b35517aa2e00aaa96c0a52a5a545e9839628a9671a3434d81a09f473e8cac48f668f331a842fa8798a4670b74a8b522ba45649e414b9232a4570a6414a922a897b12f4a59801709bd0b36166882b0f220c2ab75c04b245154b604280a52af51306260952cadd302ec12c56e7842e5372b72c3e908a95b8e34d8526abe71e4441548118cda2042107c6d52be501a6107803300d14f162698461278944fe1f4913eadc3057c03856df8c7e1bc23a5c63d0de10b2626b82c90e955b7610c82a305115b6ea93828ea707037c9c144438abe110ab6cc4ef08b95b5e0e38148a82f03dca0b444187ce1102b31c3f508ad4ea6086966280d34ea403456d580b603cc06854dd87da5372b69c1c902855b4623d8078ad9f038403443f789d20fda003c0e7058e09942328006ad9b09841498810a79f043c90c513f88da0bda89cd139208e119496f513988c2118c829507b84ce491283bc0dd279d41c68388297052641ea838d077052a45a2835d06b227141be837913f096641c2837c4b7095641ba420c4ef10821904014845c8ec302043b052738b86518291bc04d086546d691b925d04c640fa85bc39303860e320f4c1e90bcd1cf60f485e28b07448c7cb8583216e099439e50b7a36a42da897d273225d5b16376832f06420c8c1fd804f00554da62d085a5169549ce93981d903a62d12939cc6703a22d42897ca8b14fe075452d5123a25e3fd413291228e7b431439e9184a36b1cf48ba41118222060a8d7cd110b522d8288dc46508c24122881c04700e943f60798078a17716a42d58f12a11307c450248ad915a244a4e6c27324e52716139897b85d61cc24abd30926d24c0a456c8ad132a26144bd895712df09cc04580850112021c04990bb211212440b8896e917f04d487e48b9810a22e44e681a5117e16748da48b9810a021c83a819d117216a42d58693138922e645c85a72369273634988a09393440c4e685991391440e2ce85a3142543ce1b083ab06b11d861618760a1370a5c14a911a9f5f022c0448fae8fef1bb43214799a1d209cc3fb8798a13309cc3984247848e43ca849d099235e06548815065832a426a7f0d01711f93f7e84990649fbb3f7cb628fdd05263f82b62c295052e4062a0fc0c1017e12341dd502d8fb61d4280bc089010e507a7efcfdf202e0a6481647818f021f62b59c5410b2d5a7e37a93f2ad375a6c5cb85a117255a6e2d285a91c454ab601385470b2b1654956858ead2f3a0c2d28ba498072f942d08c02acf316942d08bdcac9b59342cf859b172559365ca85a91c4158b6b168e390b4a2e52b16c59f0b322e5aa3ad4750b4a167c74e54f1a9e258b47cf54e9a9d22ffc2cf8f9eac7b172438956358812285a244c4891f05542e078950a90271a54246425581be0994a1182bd27f20bea107c20f04c6095219fc33f0e5e204ab13c6950341141e17e85068f9f07dc2f145378a6e0032263c7d10f9d06de26381b6ac330e0441a560f8ba25182b06c15d0ae103a607780e9090956960fd85e8aa4b114c2ba53cd84e60e0a980c6450c96113433452a78df65862913c36f243f0ea4b078717243e1c521c5c38b1796556a90fd6b32ad1472e0e585d4962b54948744b11ac6a3982583c59728f615da536c2732c29223e16c939704b20884198463185b205ca1fbc3f70b0e129a1a8d2a716420d44346869b111e2b243188a6d0b3e16a458a94ad160d223e8e583fd06a21a6c551868d164a4a9c5908273111e487c5948a1716222c9c1b78adb2b4a55d290fd3f3142e489c37287ff0d3e4f3438a839706f9223e1a8869b15461a34592827323960ff45888b27254e2c8450b92270ffe202434f93cd0f421c541cb837d062a0c5c1988ab30456223c047921f15b64c0413682732a462b228e5d2a71642583459483510d362a8c3468b250bde472cb03560d86a21a6c551868d164a2c4459392a716421c24386865715162bac11782e9219e2024400878f104e09acb06846725320dbc186560d96221b2c59355d58c6a1c4a1a8cafb2baa169c58342238de2192c1118350abab155458892a7111e023c29d85390dde1bac2ad833506660134aea93070d6e08e434e55d58e2a1c4c0e593b50e9a1752a76c69f0d8d50ce00a943286a30b641a8825896234a9c5908b110dd6)) (q (ReplayFast.packedGroup 6 0x61c8f28113004e033422b85768fbb07140c347b387321eccb4b47258fba4eec392570d81e25042a2fc01128bd5c2e2df87172a825c260de8dcaae0f09942b057058dda1bac09e8114ae0703d40384bb39766167c7535701acda45520aec5e302ba06ecb7d56ff80c212144bb56fda63e59cc2b94009832a0022b7dcdc90402178ab68c0f52da15be63da8382ad930c4415b569787320dfa88bd11705e2458ab0cc11126be060a5d4d6970b5216845d44b9783b207445cb55dd8a8217243a1947b0ae1574e2e487432b471c5c0e18dca8fbf1f7c7568bff03a22c92ab4cb2715c2075453a555d94ca2e840ec8bbca8ab19fc2c7537f8d5a58f2977c6ef2db50d1e2e88346821b0434b6b52ad8d6e53f2318c6310c89136e2ff92ee8887136c2214497892e4ab2913d017244d41de0d490769fb706fca2a429d804a55720d7c60b053900260d7800889b313647ed521185524dfa815c045282907062ff902a80cf0354033415b82b648420c5c1c1031506de07781b6a147428c334448b87665b22129c05b091501fe02a807e846b08d4129555d8026568a8a9c1f522a54f3e1d6955ca6fb175caee53338b9e4df2975c3e907e6156250cc28714324f3c067864508ad4b662c59332a27344e497592d8a4734f7c30947df8fbe074c0ec8bae8fbf48e456f44698fbe11a24f3c39913f11bf62e487430e2e08d44f3462d8dfa10e42f6824b0c5905560978154aac707cc1ee55558df61f9aa95c5cd28c15346037809d01f9532e243942d0909531eaa193b127d127e618b89f8a63b4c742aa4925a98e249251bca3707b9515e2f692a6a4cb092c93252ebadf24baa9f5c53b283a50c29f2c5b90e250da63278368a7ab372429385e0a29f17a423b816480fb01f402980d5229d4f3e14682870bfe033c22b52fba5f603442e79090a5f71734a2645cb8b96599a977c6b70d0e1a3c4e5507982fe565a838c23f2cb53dc67b8907120f14b8e07b8208a27f1d14b1e913f294948ae125812f06890b6616c8714a3d30d94a2e51e389ea5aaa8efc61b0cc5464e1779296a2ef3e7c38b5167863a574a873c5a516c9430618b8832a17f17242a088faa08b4fa46295043a6ba0f6a0edc1510352076a374c5ed0df21ba2807d6b123720e02806c63717dd402e2e18fa18d7a1c4a7cfc3d907ae486c38a4f9580c2439a7bec183031207142c74f7ba08a12bc8214e8f9192464a2b0c5611d1e323a7b8c08d20e2459c14c91768fa7036c01787d327c93d5e1fa84549e370b64a224ea181764b8a74ec0292b2a1a5c2184e8faa5615842018c7c8ac31584a9540af81d602ba6e7c36d0661372e9f8871699b701240d14207816a02fc1034ca584e656025f9c5bd0bce2fae27085748f7319cc3dc837c97cf0fd422c4a33862a4f7a516c5490a8e4c5a50fc5bb2ccd2866014868d0519284e5098a19201e098c8f44a1984ce09848064a13a3c6402c13291de93fb0094009824293f7011403b472d8e5a183a311c5fd0c45269e27f86c6930b0904a4548f18d5a1c5244bc39903a216123d4c70105de4faa390d10b0c451b9637795b6884717dc3288422827704ec38a8897195e225c09d86f71b96284c3798f9d0dea3dec04786e50e261ea47cd87211a921a6c79247a9863a17dcac993190ace0d2c32547218dc60f52372c89702761bdc6e587a91d3a0ec471c839714261bcc7ce86f51ef6023c3728539063a59aca5a85ff1f3e23c46a4958d04e61c843e248f1863a5624b2a489782761bd437b86e5106a1c546df839707620eac7178e8f11e2225c7be86911f420bbc1e187c50f6a0df43458f8104e61a6469f4897827620d437a86f71b7e1c5447883b70e2617142e186e313fa27ec1ea8d3f0d363c6c2d5889692bf07444b949418b522f9a478c6f5027620d46524897ac662f9a0aac70702aa1da442243d5845e581a1d2c44d21550d56031903e827728643578fa1217e04ec37b8dcb0d3e0d543c88e9c86b308f4a454355a5de1cac36482ef195d04ee35e86bf0dee0d6409d8941127e56c46cb85bf28a611342ba856f038e515c2a2930f06ce050209dc6bf0d7a1abc1ac83a507aa16fc9ba9453072e0ee409d8ed51352269c4b985a7039a3b2411385e482770ef422691950aea04ec1aa93d31b92515c188801111e201c4b3743d58d3e1afc35e8359074a1bd438388430e561b241778ca4874b1bd437b83a51b7e27ec4fe8e8f075627ac2e280d117e607fc1ec43a58dee16fca2983a513d60ee44c28f951cc50e96a2985bf128224fc6cb8d85075e5af4519436783f6179a1acc6bd0d7e1bd437b83591442287c7c08dd10b7e514c1dc836686b31af435f86f712be0d642df937528a60e944a0893f1b6236141d785031ee228b21d2d4530b7e27ac1dc898513060d9e6e480d086b3257c37a86f71b7e3a3c18e86f50d7a1bdc6df89fb13fa27ac2e286bf01a207fc1d28e2f07562fac1ac836706ae0f5431b82fd112e34fa1acc6f513fa27ec37b8dbf13d617141d58bf306b20d5c0a1863d0026009c9e74bf38dea1bdc1b08dbe97d74304147835706be0094aaa43a587560e94a6583252ad20f6c1b382fd02160a941af495f8d7e1a7c37a86f70dc62fac4af94531b7e38bc1928707107a205ca68867292bf1bd437b895f1b7e0ec4717495f8e22257c2f043c785d60f1caf086c892bf) (q (ReplayFast.packedGroup 6 0xa0e02f805b203508b60908035018e02dc02f805b0456223446d4121824226340838976824304841168035018e031499d945d07761c52090c22b12ee0a0c32d898925ee0482141c035045a018402f8282845b08b44978035217108b601a805f11b61b3448d4121845a25da01ac977006a265c090822da6c6266a090c8db12ee00d44cb8107131a4e3441e88010242196c4c495430d2a2442090c977006a265c090808f00b65bfc289904c824325dc01a8997020e263402d851b2dfe196c4c485ed201e266c379806108fe0ff4090403591b600d406386c3016e0c44116805f00b6415201ac03513360cfc4c086f50e0220f4400897710f616e44c1859b12fa1554377855b14360ff491c898890f70cfc06480c5011e17542d1897912ee52e482b433f86b6260ca7d85bf0b32023a01ac22d006a0cfc4c085b18b7e53ea19fc977271e263402f805d06ca0dc4497939110f508b64bb822d1336236c19f95c913110cfe2d8898d0bda16bc116899b29f62604389869f0e2e0e5c1b28371125e21ec09792a704960cfa2d8c977045a4e3c4cd422d8b5e16c44c69085132641fc116508580c2017c815c5ff278108b62d8898d12ee4214328898911b616bc2f7902b00be017402d86f50e0652ec1338261045a157c7fc50858b6226342d7806100be017402d86492156191c34f89890bd647bc4c086f52cc21c0ca5d826711b516c62d785b120ff1a7c389504d8b4625e22d8c5af0b6240aea7d89808b63189481586f30e02210c39585af0b62413404745b18d86031c06486c10b5e269c2d88979130623ec29d90578b4225f2815c5af00c201742ba898100c20174815504d8de61c04421872b0d8e13d42f0502d80be01741ba831d06bd40ae979855f2359407e1339028a01f25dc28d805b0cbe5bfa24fc17f201e27c424f93f6a01f1bbc1df828507253a3e29d930c927b0ea4abc921e8f3f1bd437b893c8d571aac82b879f25d9380635e864a97934c8c85781628fef1bb437786472bce1fda464d37310431bbc2aa476580b61d923edc04d28e11f5e16a92ee8d571aac88d904c8fab1f5470084ff1c111f5627c85011c351dc62d18e148ecb01740b447618226565a3a5d61b104a1b22341d00f2d621c5221aca17086a3e0a2eec1cb0e25091e2ee8246832b1a0c0ca819122251a0e839818f214d18f604391108bbb424c0cb818f2109139e3d090e8898f139c80f9334881b4b94978846125f10f861778c7480eb12dc01d846107c24f14263840c80ab011402a821700ea28444fd45878b0e13a4b3944c1871a4e5223bc05908df0b9c1778d6c8887036c07290a888830bbc1758b3e886756fca6f405588661e5c508805488670154508821704b24e5cad943f78de20efe2a483be87d707c40cf43bf8a8e00aa193c58b033d096e96586c52529059e6f78ec50732396a02ac327008a01c405d952101ea015412d8167276a1c52193c167276a011403880bb2a420be631b8714824b2324747812520fd096e320847c82cf4e248f04125896e467a02ac47900a903fe39d8bc881170204041928c80b3334461682eb18e1015623b805500b2469c23b96b72589016602a805905b61fec9c496b723550166022821701fe022c22f846f00aa04943cb805908de1fdc19940598f2e189410b825905724e5c2698059281e5adc8b191a32322020c81684408117085c02283eb0116096c12c80cf02ce505434784bf0945059e1f5816684b7085c02280ff898203fa0b3c41b0d16128a045c3eb008a016c10b922901160b6c3fd83270ee2106c2199414824b4674b5b92ba80ab0154909940f259103fe17c825a80ab11bc22f804500b65c9c02a833901fe54bc260863d228e20843b287db25e2189404485dd08860fac341921907ee4bf207fc3bf2a42117c237972700aa13043128339039a0494022821700b61d84815841b063a059c03880b529ba03fc3b8874b276a4e223a5c0e50352451c0a688210fae1d2a0b3c36302cd1d8622f846f2e4e01541df952109821a64219474b8bba4a2c96992e909a21d822eec4d32e4910cea908045042e016c508831d00e202d41f6874b0d364c1c21944c188de01142ee8643282a1a6c375860128310efe22f846f2e4e015402282f981762844038405581ca06a402a8217043e20ac12c93970f2e02ec15c82db0c4a4aac978928f25ae4bfc2698081077e1b1416482f90faa0a4414a972509824372b93c47725f15c9622092f4ad6f057c1a791e082bb150438685b502ba15c2ab8c5e9037e17824b4c7172d6e178a258c801102e285c2588968893f127cab8427984260b0413c565da0721b1482b477189d659743b885490e955c8e0c08d798a9204521c3c03304c635e2088c1c3070e044213dc46504f55c8605c80cd0a55524e9c694932b015c06b80932eadd3015402b917480eb5ba403a571f8ac24adab8ec5ab0b4e2eda966c5410ae14aa62d58af685074b34141925ca1374aa42d485a717ad040e84d907281b300dc06c8295020521360e381408207040c0ca884ca4371c5490d8716a15f06f41e882cf215e0eea3f0c0fb0a5510fe26c87e1087d3e7e4f583ab06c23e7a396c2e7045e1cb2b8dc6ed0c89278e2f689e2ae3316e438b57179eae192a244c81709115c560b887b2ae2705c4b4b57118732513c87a570fad2e54c487a53bb8312) (ReplayFast.packedGroup 6 0x12b6030805b08fe0ff49f988f680d310d413380670002018402f805d00b612b4324869f210a42b432391550a2615fc242887f137626944dc89b30dea541c8d5926f20b652ec09780df00d115fe289806100ba017c25684350c8e45542f586eb210a42b4324869f0002016c27a857f0ece19c433a89a5140e280424186c707fa5804413467589ea509a338c0670002031405b801d001e006c4dd8a0b14a619d438288f3107a082410088170a2259a433889d90922288a3b3c57f25f919d60e68067006a22640ec85e3011d15fe27a806100be12b43248711095a10d4289890300c2017402f864722aa1e541af879f0c921a7ca47451380c2017402f84ad0c8e455437590ad0e12019c00080b700b626fc44d8a0f090a15fc2898fdb21d9144e38480671136031405b805d00b646a42899059041221722bfc70900ce226c01a80c5016e144c490808e8a271c2402d8061000226fc24285110aaa577a256c26711f110d6133800100c2016c21a914b136e12141ae8513011e168c4e9443591f21954b2f42678afe099c483965f10b2197c47b85ed095a234c34d8434895b240c06380b70622019c433803500c2017402d927b0f1a51f43b387c509ea200433a847e886b597c471885911ee197c481868f11fe018402d86a10962209c36384f508fe0ff4256843490b3099c000857f11be1974483457f84ce1c24483426780ce219c2bf904f0de6240c38088470f961e3445a826711ed1e3601a805d00b60baca3e87be8aff099c000857f11be018402d84830cb623da2bfc2672cbe23dc32d841f11ce1534430835d0d265a4a1aec06100b6423a133c26706b914de2bf85368e530e64b44930286bb5234030805b2cbe240c23f851b0a26023c2d188e28593017c02d91cf2051099e00088df271a20f440085ed0c1a0ff4361860b0dfe1894030805b0cc2120a095c05f00b6099c1309028820f018402d865b211d036e37980da80cf08b41b1822d0002041c0338371137d019e06380b7036a000408388df00ce24cc01a812b27f60b9c16486f7006a017c02e870124ae4614423833d23410b2600088df006a4fec37b86ff0e02211c3e5958d072e4e4c348866482571a5403340db8d4252ea033c107000226ec49986f70dfe052c01a80c7016e018402f805b00ce26cc46f866906220bbc3d2929f24ae40e4ae3822b09a6092c07091d52a09019e0838001137600d400081071266052c46f930905de20f442188470f361e3439587cb00ce522cb4c895880cf00d4177800110b20144115823f04d64fec1509495260a563406d8067073e1cdc164410786ba041c394822b10f6217c37b823f0d22286c01a806100be239c4f988cb0f5252ec095869f0ca2192242fc87b020e217c497865b121e27da42fc107045a244443d835d121e194432e885f14a121ee083822d06e221ec4fb94bd295a27742ce8a2690f7003c00d872904861a541ae8729045621eca5e94ad0ab60ff437b9505139e167450a487b86ba1bdc01a800f00361ca412182910456041c030805f13da239c4f982ef10f652ec381869f0bd6192a4bbd5051479243e030805b121d256e01a89032c4a234a48cc3fd2949217e42f822c92230dc44fb48c594121552394c107045a1ca41b88335104227da394c8c5020e0d7401a948b066a1bbc2aa895b26120e6439448cba4ea2462462c8c5020e00d419a86ef0aaa239c1738918918b1a540838035066a1bbc2aa88e705de27ca45ac69911a5082e29495ee820f041c02e805b12222182083c20b06ba4c2442387cb116a041c827803500be017492a9183067a0f0a45ac107006a16a444f82ef1195082e083835d045a082c42fc37110be031c05b805f120e0c44af4485f94ae00d41778906841708b4105837114a1082e105865710bd082e2a6806100b612144308511215a577a083c20b0b52041a105c97706ba22d401a805f118a146c289808f0416238c0ea891a918b153434988ce916b25dc34988b4820f041c462497789521534467851b10c1246e12591ec919f018402d84850cb657ba1aec35d123622944678511127f16ac49a492f86e208b248dc35d00b60174488c1f102c921862d0808e86bb023c2cc893f295a168449c422d845a018402d862706ba1d944418861122211fca5285111112167444049118e1a189c3b2889b045a0d744418855110e1bd41fe841f1122236e0988893210a4fcc44a48618c4e0d743b2888310aa03143b280b70412189c386889b006a221c382883d21721ed44388861033e4dc40b7969710ed21863138765011e169443048cf8bc216e42cf893e86bb189c386835d0eca226a42fc5a9119d0d76313822d006a16843b2835d011e217c2f284f50a362264ae8886690bf16e42cd888886bb189c3b285a1011e00d40e6835d10be16c4443435d80be01741cb835d10e20e649b88876911b14d42b2488b863e3e2243dc22b13de246497b823f13d9189e02e805b2d4d0cfe4458558845b42e40008933018e03141169371077508b602e918902434abc02f833d24b500d64bb822d131a21ec4cd86f302420cfc330899711b6031c05b8311006a018402f805b203608fc48882e92526493c31394ba90f700d4386422d845a0cfe0908035018e02dc02f805b11b60c44b2b422d845a00d432b86511336262485c892f0dee1c0c2f790851325)))) (q (q (ReplayFast.packedGroup 6 0x7dc116825705c60ad4b4a42e382d606d4452822d006a07dc12b805f00b60b8c17083db0f4a19843e7806100be1c44885864a85c700d40fb82e305660692171c05f00b6284c01a805d00b60db4a3e887084af253c4a28035018e02dc02f805d00b6003c00d830f1216090c1ee82e9045e284c8b4901906da0544438422d806a02dc00786990d2e02b4b4a41b5836a05ac116869b127d06d60da8337045a017c02d82b12cdd08b606380b7061e095c01a8361018e02dc187800f031a02a40b5894f12a6242c174822d126a024c861425780be016c007801b2036595c30e8242845b242c3468697129257ec4a241b586c200d20b5c03502d60db40b581b50b62226444d888726121bdc41e884310761cac3d582570b72222429a82e30d3e0bb44498715006a0e5c1d4822c85db00d4030805f0c961c542f583a9218221da171c6f70b3a52ec44082e90d3621b212bc8990e261a7c01a8717079e47f42f3422d8fce21da0dac257045a018402d835d0bbe121423f83fd0c3616c45078a0126124c440da42c99ffa0cf4820425782d600d402e805b04ad08b6116816a853f017402d829f1ff908b6a7d80350f9e017402d822d04af04bc7fe829f04930f4c876422d8bc222ec28885ab138d085608c90e482d705ac313812b11324c24421872b024200d42f484f5146d048601a805f00ba016cb37918907a204820daca1711d2281c347891c82d704ac02e805b2d4e226a095c03500ba016c0fe816a820f2f6c01a4067863e3d4a028c6930d22233c36c95de806b06d40838051006a031c02e805b001e006c124812b21da077420d82ef086a090c34a851300ce195c52588530591019e00d822d00ce01440da82490256016c2898ff300ba041c87680c5016e08042a8819b1fd200dc0c68035018e003c0ee841b05da0b9c04a87410f06017c81482ef086a090c34a8a4305c608ac1ba866114ae0ce43128257042a581a2a8c12b045a006c007824900ce041c06380c500ba016c87681dd083610d419780b70402090ca6681a28a27041c02880c700ba016c87681dd0836017c14f8265029e448220dc05d00b640d4185d623225904ae028822d018e016c185901d0256106c81a430b8a26014411680c704ca0c2c20dc75f0835144e0838051018e017c884921d03ba04ac92a443580a200d417382ef036a019c32e865b20e2249a20dc41b04922814827441b820e031403391c686bb017402d90ec8493041c03380c5016e017402d8249041243b2124c1b5018e09249fe81dd0bd10926028805b06ba09240008035206a0bbc34a89ba86bb041c028829f029e44b4028805f04ca448214fc05f00ba529c8c1424984920a7a185c05100be48c41319254853f014401a93fb05ce02dc063830b0002003c00d8243136608bc9184249853e4fec05b80c70616041c03380c900ba016c00e800f0036596c12486910d2e1a2c05684a305121b044dc91491fb90a7e30e81b5820e014406380b700be016c14f830b224606d405b80c700a20a7c185841b000200d417782e7122a0d74493429f8d2a0a7a20dc10700a2019c01a80c5016e017c02d808f041207647cb429f80be016c02880c7016e0c4408380350d321a3c34d9123053e290c17781b4853f014402f805b018e02dc18887a50456000401a829f05de26ec52990cf0ff2210c3848a570e0a282c42a95de853f016c0638051016e0c4402f9123020e06d602e805b2072053c8c2410780a2019c01a80c9018e02dc02f805b003a003c00d8107112206d414f87a50456090c15586950d1e1a6c44c889509460bbcadc92a30cda49e214fc29f00ce041c448887f00a200d432f86571132224c177841b10da55d4aa1441b806a0144033887f053e197c44c82ef0cae224c06380b7036a041c448805f00b6214c34788950d4256e492c826320750a7e116805100ce0dd418e889b006a017c02e835f072e0a7c44386f50e02211c3e5958d078621b4177869511310a7e033835b111221542cd8882820f019c14f8107011e0d6c2cc8888853f019c43f829f2b92226a14fc067110e00d4116887f00a2017c02e805b0dfe1c141ba8847063a1f2c1af83970786563417082ef10da226411f865b0f49041e033822d10fe286c4418035020e2264030805f00ba016cae4837520e20c74436835f072e58942d384f51102106c23f426782de5a5a096c6a1292904a6377855880d302b40ce40518002237c116800104ce10d403489030252019c030805f00ba23e4096829f205a014428988eb29f6455438890a28a2710d4034822d0002099c48188f9053e014427a8067025a40b41cb895b08ea018402f870510861cac363869f0c961bac34d855311c6169c473429f920e04b632b88de80a308b4000826700d204a4033806100be017437f8051025a23aca7d91550c961c44816412d8002018402d89b7140611fc1fe94fb00ce224c06280b700c2017402d88550b7e15cc4f782090a5e476c2a8412991f2194446f40518002237c2bf851300c2016c23f83fd00a2038e84288fe80a31bd438088430e5620f4400826700ce0004030805f00ba016c449829f147a25dc30686c90d8e17cc2f880e700a2412c8148ffd09a604b4071405180c2017402880332d9e049c39981290fa2206c8cd457f8a261bfc34f8069086a018402f8661265223fa289c6f52cbe) (q (ReplayFast.packedGroup 6 0x16c62dc83e0812b0f5400e8edd0492181c2d8809507c3168477d4095800239a44de80950c4e367204ac971261220f43da969702de4054346852f1e0e017e2f790c0803b000430385b107aa09242a8805f003a172404a89a307c23e7c6c943e18d361a3468895c51db5025600085a113623b8c29886f5012a3e7c6cc40958e0220f486085ef0d1a3be200ec9eb003a364c37b8701107a1ed440b869b0d1a344476d8273012900762d08d990dee00743808ef7107a023c77c85ef27e6153c860405f8aa2092430383d50ce2172402f8e5f1dae3b4c37a83e08c8f16945db405f8b9216bc25485a11cca3b8c29886f50e0220ec42387ef0f96158c3238d990e02211c3e588430e5626bc4d5865b14221b2c02f84d303ae141490683c30fd20e6c3a846718aa20924303867107a90f8633a8d9314222b9c0ec83e1241919c63388e5f1dae19d46c98717072e27d45088ae68ceb4c241cc884312e61cac2ed93050d363442338c6710de61bd438987170d3e0e5c2d08ef71dc6023c2a090211df119c638085a11086399439587130d3e1b2432dc2ef18f5191e1cc83c305d61a6c68a45099c6a191c28490908c8f16e42f04627a7ca1c5c1cb82dd0772089c50e96aa8b5b0c5cb4b83992a961d6c1e28105032605d43b585ac8c0f1544ac845f38002402c84845b19db215442bfc5a11de9154608382488a27169c76643d59c06092408383d489cf0c747ab449f839a5aaa1eac5a11c0d0a2e147910105aa1c52124c28b0d2609221adc59b21890bb618a833085170a2c81b828b05da3b7472f82491c061a6c68882eb1a221a3476d82730e624e1c6c942ed85160924176869b0b363bc47318d1305d64e1c6cb90990d1a3bba145c24907aa127c76a8e031dbe3b6434d8d1106b60e5c2cc859f1dae2edc3468edb04e60a2a1adc9a305c6364c1ad868d1db50d6e18b85ef04e61ee41be85990d3e1edc76b883506b614d4769449f893e166c779428ba7b60a2c334928e893f09241ea849f0b3626a41718d970d36344c3468eef2c5631e2256c5c31061127e2cd8eec87ab09241ea841b9c063b7476c8e5f0d1a3b6c34d8d1104e658541178c7487ab092420d859b1dda3bcc77785ef0d36344c1ea8c78886b0bbc63e441b8d1a09221ffd543045e0b9c273880886bb08ac8f4435b862e1bdc40742fd800245dc1d796b505fa558a176c59b1c090b8e0008f9e853f0004389900b0e2e1a7c16e91fd131d0a5e34f883485070094b014277ace6161ca2642578b7e25a441a424984923b242cd8ec6849316742d38ed4845b0cb409c972284170004b76853b02fe127c813907883bb522c18f817f10b6336c4f8959682d7024c572412b8002181a083c0010b72441c4b493e481c71aec38a40c7818e1efa064c001244d031e3e4872b292903162e48570816f000442b87f304fa0efa04ac7170e260e5c34f837d0dce19ca047c6b70e250186b4781a480bf16e4575403980720a5c108809527ce09da02ec3d103b9016e9d48142806b3dec7f14001806a00041b7870d000101462fa9144803b17b49c6883d100243042a79202801f16e42f1400180020074433800f006a017402d82492d4d007612b803480370db4442400f8002597c00d8001120e003c00e808f019202dc030805b09060ff42d088e7083e106447b85290262452c47c401d88ea023c08394a50b3223ba00dc001001e597c062851111c6082c433803500ba016c0fb90ec801f018402d801d090a0074000800f11ee018402d861b08fd003e000801d00a2031c01a800f0036182c0b580e30d1a23fc34d82430ef2017c25640e3806a238c095822d06c2017c9f980e2845b00d49e3820b8b56227a0b5c00111f204c4095c06100b64272063c05b00c2007423f808f00a2000406391c2820f218447340c787fa107c47b885511d61bd438293f3107a23fc4009203210a23e202fc6f711ad01460008906803b597c000c05124460004028810712661bdc06480b700be016c06386950d321a3c34d801d2dea26cc33489b9133e4fcc2f7870304561e9487882b3095612dc86b40c78002014408389330dee018402f93fb025626ec98482e9108652ec402869f018e1a2c4dc961b23e626da063c0c7016e0c3c028805f00b6003c00d82430cd21e92095c0010d221a244d9962b1371031601a836d025501460628051067e03140b590b90eca017402d83fd2d4e224444d88710dee236a0b5c691018a1a6406380b700be016c18782830c3a595a090c1290669031602888c500a2156c115805102d600d41fe841f295a4dd43c8836d0242031406485d5006a1c5c1e7835c8243226c448879f2a09014605b816b018a04841168203006a0db40b580b70192017c02d800f00360a7c02896570c3a090c34a820a80a3031c05b82b100a20c3a14fc16b016e00d4064805f00b60a0c8da829f0d320c14105c69b04150a7e06380b707fd0076064801d0d1e1a6c2514121806a08b40f7816b011e04841e985a1053e041c49c429f811e220c17189e1025e0a7a171c35b0b322792090c035214a21840908938845b00d4116825786da1d92116c16b011e0d742d08882836b1a240d0416b82d61a540b5851b001e006c349869104862314af7416b806a05ac1b090b902d705ac0da88a5006a07dc02e805b045a04ac7f88870845b00d40b581b5114a) (ReplayFast.packedGroup 6 0x25f619a822b12f3582430948db803a4dd44bb8751136a3c0c68b8ee505d61bd4382920d108e07343e583c3072e0c7ca4d8335034a086446d4977803a25a6462855b0aaa013451d495b9de225662ce8ece92a714ec8eb494f816e0074a9d831f06b20cd4a3c8239076222441f6889e926b09cc35095812412525248bc7130bc2178c47d8dc90d3e13940e689bd0a4e031c34d8916925f0edcad940b7816e00749c38935296224bcb329638929354c44fc492f925e1c5a4a2c39903b224fe84689f8926b1554462855b0a7a013421784c50996178427e81a2816f54ec05b47f9ab5a10ba05bc01d0ff202dc49a86ef09fa0cd4b1c81a326ee21242ad493d8d821c6a493c0ed06211fe600e80b7124e1fe4508831d2cb6155429c853f0ab65b9c1af8939821646ca3fcc01d124e243c9ba871b0d3e19a449a86eb0dde14ec29f853d066a594c1158049005608e410b95510ab60ff4217868d1272184c40487f90f42210c3838e0b1cd611dc68d90e91e1124e67818f011cce345c77f86f305d652ea49ac555003924ceb3a91b2924f007405b892f0dae2844493492f8dae4fc2493d5672d221552492c05b06bd248637586ef2e2d247673489731e15242e47381e52816034236bc1c32af902de00e80b726ea242c38b85c50aaa1bac3779691066a0ccc1ba805b06be336c36b941492170074485953b016e170c2dc85c5123a0edc0f288712cb6067c4fe926c923b02dc487c5550dde51e2485d53b11f723ec38943c792e60f1c68d46d7aa761a6c11e82392bea227a1adc0cd0d8102de2aa81f10bc613f40cf401d803a02dc064835a8c8f171448596ad07010d6e1ad801d016e191c4878bb70cea007405b86d70c8f02dc00e891d06b6140c3238ed6923b02dc00e890706b63b4c1ad8ae7003a02dc1d495790cd20b8c3ae8d93025e2456b3a91aa92170c2448546d78fce243c1d4875d0d2a24440f585c507b6179c36b8718922306144fe948a921f270c4874683ac1e1a0a487c6892c4d242e42a83812c6d21661d4934323910d6e1ad801d10b252cc1ea490786da4dc242cc35b2b211cb60ff85e8865b2f2c0c2832d2ab50d6e00e80b70fce0ea4033875d0e5a0d6a3f3c5b923911cb60fb87cf21f217a416588588c8f5644a59864687c3024c39640b7803a02dc1f08ed90d261f9cb8e8ec68c7b0fd43a24001800218f2481c0012d690fde00083f6877f00041df48ff800224f247dc00112d110ce000843291f3000490d48f780022492479c00125f523be00091768c47000431148eb800228b2473c001131d0e8600083a091c70004ac548df8002410a341c0010d05236e000952c91af0004b7548d3800253723a4c0010e91233e000923291970004a8b45078002141a2fec0010bf9231e00096c4917700048e248b580024b82452c0012121228e0009114913f0004831489b8002228a44cc0012d61225600096bc91270004517438180020e02448c0012af52226000968c910f00049024885800252fa441c00122cd2206000965490ff0004463487b8002591a194c0010651089e000822690ef0004b2c4871800258ca40cc001103121b6000921690cf0004b1744138002104a430c00113b5217e00094f290bb00047f742ff80020bfa42dc00122b1079600081e490b30004a0d48578002503242ac00126b9214e000931690a3000498c40d18002034240dc001261d00ae000802a901f000498347f380024c2a1b3c00106cd106e1d8945287c302dc00e869307c2106c3f3c6950d1206ba1b3c5bf28a620d41da83810a420d9a289c001063e583c2df94532c760ed49b6836729e50f8605b86930a2502de05b83e11dae191c00e8ed72966168c76343e1816e3b6472f87e7176e3b742cf85ab1daa3b1c34693e50d363b6c34f83e11a211f9e05b8ed9003a1d44763859d020e3b523e8d37129161cce155952306e902de05b87330b522e82399c01d1cce1d4404a40b7816e1ccc1ea47b9863e0ed485e87168e6702dc39985a917891cce05b87330f721a6c34685a906b646bc5e193e50d3e40045a342578002095a3dcc0b708351d0617785b783a20f2a05bc01d016e16da302c6052b7d16dea59959083bb52cc77a85a31d9902de00e85b70ea202dc34e87410b72077205bc01d202e1d441ac80b70e811ede2048ae48f3f19a4102955d24251e5641a85bf28ca13949ea478d8f7e4c143b5c1cd23c51d9e2dc88fa8ecb00049e847518d361a340d747418b36169c76447338b522efa2dbc01d0b4e3b342cd8eed0b724ccc0bf91d710b6214438986ef0d360b5c2db40b78b7202da373d251094615dc01381408ceb169476b45938b724054af585928c4f169477a460785ce43a200ec01d0d26181a2bfc2d511e1106e2d485a7176909262a09453143e20e200ec01d206e092420d86068aa313d498243e1a00231d2124c01d206e09221eac5a90b422ef2124c55107c2154412485a11cc9092612486070aa215fc1ea869b0b42345477190bf2c7a3be434f900118f50f561ea801d0c0e154434d86270e1919c62f686f92741189e2d08d1505d6189c1cc83651b31189e1e187c70f5e0dc41b28aeb13f236622d8c34d14711426a378592812b169c72e401d8492007476f81070b423bf200ec249003a3b742d88095003a3b74303824907c200044de8508812b007476e8249012a))) (q (ReplayFast.packedGroup 6 0x3ba457a8d9f025e1c5c2e285b924e2061c8ad45518276270400e866926ea3ba457a82e31b3e04bc05b831f26921f9c1b18c852cea244468d82e9019602e4187918489a7270409d82e31b3e00749ba8ee915ea02dc5e383970752382c244894906fd12260b7817113663bca1e3c24503810e6e882871486c7019c155948a8277007405b83c702761c341b8839a83af5694068413b816e0074a56813b11622f1209dc39b003a075c9b88669291608ac1b194ad016e122426985a50b3e156c779813b07fa5412269c0b7003a075c1cd937106c6522c1158669091252b44cf4489978e2efc5bc8b470dee0bbc97b87030f5252ec5e085eb048a1a7c322439b816e122448e80b7091200741cd84d3040a16945758c7b1326167c34d8eeb12ca34549f5822f2a31134e102955d168e0bbc4c9896523f11226244865b137a23ec2e280b703ae134c2a88af303a2041c384831f0cc6320c2b183970f3e346448882e7045e0e4c1e0826d2c251e7e778869b12b1196e05b84d30aa2041c2cf88af18f21a6c34682ef1a263bbc313d575236d158e18f87150eba2f2caa74551978a041c5dd8b4705de1674aba8bb50d361a345b091b71785134e05b8bbf020e267a244c0b7003a1224269879e891302dc0eb801d0ac61224458801d016e075c24485510ac74ccc2dc96fa8aa3167c7798707111a1542244d375178e2f145328bb90dea1c14421883b108e1cac3f787cb0ac6201c0e68b790bc604bc2d785b90c4d075e0eb80b7003a0f1ea5688b483af075c386837103ae0074a569375016e4e1c1e38e0915e62f146ce84891de10f1e32d89970b3e266c7708ae907320f1a32dcb8f14ca2d1c5bc8bb905de0e64a2789e689130744b8a41d7816e196c0eb8efd0b4a2f1a0ebc93f016e075c32d801d0912134e2d2859f295a3baa244cbbd09121664aee8bba89132e3c5dc86f509a60d8c244493f816e0e6c32dc01d295a175c05b89a5127e167c4578ef302761c0441e88010d36156c63c865b1a2524fea569375178e2ee45dd86f50e02167441e8bb5100224fa4d2c01d295a02dc5df899f8b3e3bb249fc69b0ab62d845a3865b87fa23a20ebc0b703ae196c48ecefb0b4a2f1232dc1d7016e24742d2859f15d63bac0e895dd1dfa3b8c37a865a923b02dc3cf48b18b3e3bc2457c59f0b563b2232dc65b2419154642188470e561f2c45781cd03a22ba454d85512d5522be3df83c51356344a446c5ab0b3e1a6c7688ae51d9226ac4af4807a4d60e742dc8b6117761a6c3b3c59d1769189e4468bba8ac72f1c38388470f9625cc3df839716c21a6c5da859d2e322eea269c99f178e2ee437a93890913264c4d28b78886b1a7c9f243c783a224fa1cec2eb100e52521cdc627177d075e00e9375016e10d44d781d70b3e16ac1cd8af515ca2ba438385b90a761d9c9f2883d060e2bc434f8488873707441cd83970e2e1c542dc869f1de23b24063869b1a250e6e0e88973123a3bcc76893e50d361a7c1e341d7a6ea175c5e38bc5116222bc5328bb90e0e1bd4421883b108e1cac3f787cb03ae26d41cb839d07361c5c38a85af0b721a7c5dd86c70a6a16742b184d30fc926d638388470f960f0c1778b46936714ec80a49af971e382c55f895f132e26ae1cb9718886b3c0c7808bbf1dca2bb437a81d1086a48324d2c707107a1ed41cc969712e605bc0c98bbd0b322eec29d90270ab251ac5e149a396f216946cc499f971e1694703499b96f2167c6cb4997971e167c7024993932616ac2d28eca93272ef42d18bb491b71564090853f0a7a08f411c802a916b2e842cf8e628a331adc38d43918376051a0cdc0bd019a080205bc0b711b600741c890f90752066c4c994b30d1a1f3c2f48af90b86146445a4993803a02dc46d839121f2156c4c7c1a50096533a1c8d4ad0721066e0cd94ad034a0e460fb81e326ea2162156c5d101a1066e1d482b3055a43e40cd83908abf52b42aa853f00c1082e27e820a887f157c21f498d87a223e2485c90b131a12bc25590c6931b4ac425b90c893131aec34e4035806a3f9c25584b71fc9242e86592bd09664aca46dc01d1216236a105c20b0e2d260e1d5941f113125e62e2893c92ef49b49ca895b8b8a1c5a485c90b0aa9254e2e88fa0921714ec29f80610996156a030c0610345236e24c801c8ff31cfc33d963c893352b42aa855b0a7e14f421787f900960182195d26d23724e52105c30724d9077635c890a816f007405b8499065652cc9ba852303ba399472e95b526f2082c6be89332349082e19283b12c7e3e249eb41dd816e0caca5981dd1df6168c76741dd83ba02dc00e832b2966236c34e93752a761ee4a45820b27ae08ac1cb96f705d60f0c3e2880112f1077619581dd016d0cae00e80b70656254c733432b803a02dc19589538ea225a248bd53b01a20794a0587648657007448b85c5016e26d44bb894f07663ef4377832b0aa648b420a8890929f089c3b2449991b602dc00e8499121252cc00e953b0aaa156c377853f2866234c19a490983e206942f483ef0ab5232e05381a302f654ec1ac948b0472232a46dc0b7003a54ec1ac948b0aaa08e44074499816e00744a788db1e0224240d08efb0b32168c77884991d9d24264a9875112b5236e00e80b711b6399c4c18e6a91b702dc4a788da8933126448449838e0e20f44008981863e) (q (ReplayFast.packedGroup 6 0x3b56b2583da9da7142c28e88990be61714ad9881a9da3167c7cd4ecf9d9e2f8c2d28f649d9f16842d48c0092db514c4b688349d9b376c75785ad1c893b2678b85ab17c53b1e37781732e3539ae210855a8d671d74a4d817703720342286c50d0d661b82405c5f510150e2e1d781e30716067a433d60f0d0602e40f98866871707141c54e679fd6421c83291b09ccb4ee4788859d1ea928be5178db49cc738942d38e1490ab21543704e5d9d5238e62d08e849a37172c2e48dca936b346c4da4e0b9b6a3da469a92211d0931ae5218ba92d325a6a323c7110c8d26c63798c6a8e0b1c144d88f30936b26d45ee4bdfa1762f7a702c1110665380e19f83331b8b1084208887a9b7338542ce8e3a9adf35bc2d38d709b6736042d38d7e9b4b3a146cfc5a71ce9365e6cb8da50b4e36ca6cccdd90b4236e26cbc5a30b4236826cac5cb0a8257dca7a4d93804e150c7304b118dde2c426c8c87b066535f60e581c70ae92e0e5c185a50b5636926bcd2910b52169c5d14d6396ee16a46c04a43948636cc2d28b7c9a3716a42d38bce8b7707ac2dd4d17a00a2ac268ac31f267652641c64d13875a1ac64ac86e1079a215444786b09a230c8419a4cc7ab4e1fca5c1cb7b0b462e0a642d51317fd31f622585d493b7276c6d085ab16f9276e2d485a716f527664ed85a913b119deb3c86771ebd31de525936919390d8e18b836298d71bd437b8dc498ab16742d18f9c987f331c61f8c2718aa28f46354c738b562bfa5edc69900392f6622a80cf04b12f5611d880e978b419c46285550a7e214a5e1c59f1f512c76580859d16392f065e08bd50b3a2fda5e0c5ab0b3e3cb25dec5b917792efe7e68de31ac6393451e8eb6977b044438b47e78752557c3f391c90e2a0cb60e2832c8c9350dc32440ab81de02aa5ddc5ab0b3e368a5dccd071d6a09cc6fc4bb797e216745e74bb58b3e3c9a5c7cd250b4635523b8c7711c7d2de64bb81790b72372a57cc54510a52ba60d08fc31d5e376c6ad8a3d1c89295e8c083ef2d29294e2d485a717a929466d8859d1b41292e2d485a116a10e9e06583a72b0d290e2d49356947b09cc4ab4249ab1e092251bc1a117f528be2cd8dcc945b07e44334a278336179a511c6eb0b7251549f24a1f8b4e16746984a1da1c2285602181a4941f4df48b24a0badb2516c38947a98762548ca9787a8941301240d24a0783ae170c47d4a038bee42ac1f49550940354841af49f7869a1c5a4f9c39b0e2a0b6c1af49f1876e55ca4f7c5bf0bc926e64dc89ed9e66169c7b049eb93d657947b249eb8b423cda4f2c5a71e5927869e18c2a93bb0e5cac649db990e16ac5a549d98b4e2d224e9ccbd0b42328a485c90b18e516ee2dd85e4939f13bc92349c7890e3f640b249c3a07a44c40a991fe8bf7214c2fd8882938317ecb804325aa460a94192495b8772256a4dfca6f15fa024c55249bb8b4e2f424dcc5a10b463c4a4dbc029002e090a4dac5ab1e2126ce29c85769363169c7af49af83c605e40cf45cb8a82172a4d5c80f0de126a62cd85a7191526962d085a71919268e2ce8bd8933f07cc0cf499b86960cca4cbc53b0de12566286851f01a10bfe44380d105fe53424a4c9fd0a9524fe18e834d066524762c6801c91ef50cc46948b5a2060592459c59b0b4238e2458c0a3034918fe375863f0aed1ac635888af88961922446c4e11ead1cb640d872d01a10e561fa8482864b0c941d8926b06be17140858143072a009484541d7860e206c0eb48078b521f662cd8bf08f530c943d4838e8f5b0c94a9983b10f53042c1af479f82fa35e23b3c6bf0d7a034239ec5a30b42323ca5e8c9e8e0b168c2d08f108da346541d04677acf216a45fd46758a86238a2bdd05b2d1641ec9ee92aa87ab0f542bd8bb68cb722bc3b38bba84b7096c96145af87fa08ac090457b87aa19d22b2c7830fb11266b3a8570814f1264053855e8ac707dc24788f70f9d062e0f881a5033e28340c581648aa3549c14644d3928a31da244cea107750f1e2ea8dca87171c6436883da86c709cc33b43078b8a1cf209dc581288d02de1c58714803b02dc00e869312d102de09d9037027602dc1838f0b178a16942cf8efb1de225c42dc92c106c50c1e18389a5016e00741e389930d1a12242d2859f1dfa3be477586f712324fca244cbc7177a2f0c37b859927e624645dd43c782760074464830709120f1ca56859f067200749ba8d95134a22bc34d868d1a263bbc9d68c78878f007409d88c909120c1c19c93751b2a02dc5328bb90e0a04bc41d87ab0fde0f1c5dd87e70b722e3ca5589f8878f22cc2ce8535176a159434685af0af62f0c71a91f10be62f02183c13b016e00741e383070b4a268c4d882e2860f0f1c2cf830713d60b8c2dc89a8860f0f1c2d5899b1b2214ec2dc96b9060d0f1e45982e316f10d8e5798f0b003a4dd477380b7178a26f44d2813b05c63674334812f09a60d8c70483170aa234646418701045e20f441d918710021eac7839543068a0f1c78245519e16269400e868f1e0e17bc380883d100220cc3e6860c86c700749ba8ee715e626f409d82e31b3a04bc33480b700ce1f9c1b1875d043e320cb3a891122ea092c05c85c50be63c12269d3751dce0e5c1d48e0913f21eb43da837f02de05c44d98ef08913270409d82e30cd2134c2a8801d016e2f1c705848926ea) (ReplayFast.packedGroup 6 0x4dc45dc862b1bf22e6451e8b6c9bf3225c0e8904519e52ee65d58df917720c5c1be8383072e05c4b8c8e9ea04b40ec56d86ff06ea08147f74e0ba72e087ca4d4adb8dee1bfc81d8701107a1ed41ba8adb0d2a415481286931cc628f470585a71a49409682a948b063e1a4c9a6817f1cc92a9637b8701108e1f2c41e87b5034218ac5528cf318a6409471f4adb8dfe40ec1ba869520aa2b6c7425055866e1f6c19f44b993b208bc25c85a90b563472827d309108e1f2c41d87ab0dee0e6491282e507860984897504d96be08bc5a250398dee40e2821c6f727e64c2441e85ef10660f9441d8f7b261220f440b94970dee4fcca8380410bde04244d2822f19d940ee37b86ff06ea40e6380883d100240b686789c384560cda0adc6ff06ea0dac4e194d902b6519a788c6f70e02211c3e581a1205a3c4459c8e571f860764912502d961634e47ba95991ec53c4681683990b423c441e1502d99ea2b3cacc8e42a04f3c542d18f62a0431684756501b8b4e386280cc8170342406457485a11a0a3aac6528df695d31684574501999fe3a2c7438ca51be514ce29990c09d9337cc1398cfe9b3f16a45d54adb8d26367a29bc3171ef509d612b80c312d90426984883b0f5620f43da86f7062e5a5c4ab8275218241840848536954b28f41cc89f51aa91e4e2d28ada8c572a949108aca855b174c156443d825e403a19dcde319be04b46ef42f38b4e335a127c5a91d91093637b85f50d4247dc19d862a839f051ca6c915e813304bc984883b0f56279c422876910861cac40286f70bea093c21e812d29261a8406d96f30c560bcc02b824d01324fb40e7879302aa056439b80312d9d403e8d5814700e606ec802d14720b6054c9094d43938601cc1b54069828e536405c81bb00d1270e1b581470376270a354c801219e285c11583fd26762af4353d553218118a66a192211c6510f62fa86a7087a18a2127c5f50d52093a7f7cfe723fd30065d881d918013f9e7f3923f21d63aa27f5ceb700a23a4a411c6ef10450c4e8838312938317dc4e049838752260a194c32917ab54ec5ea4e03aa76380a1d2c65107493f6ea9d8bc48b8317040f447d7863a43ca1c2c0f91fb50a76013829c86a70e143eb410d86a6043250cc53d2c51231e4e58a188fa71bbc463412780a6049a245c0cb091512be25787d29d3b005474e40518df20142442c885066d3f9e5d58a6f03b22fea7f2d6bb02890ca6a9d8328838f514c2df8839038e26b224cc5410b9212643a14db18dda36c443d4fe3a8e649444734fcda9e2285c3fa947e977b1bbc5de901495ef101c2028af69f435624afa4f9f8d7a240a7cecf010aa53d2e7a585a71b4e3c7c0978afc9f2f029402748b9816a02fc10488b89ecb3b3c7a6cf651e993e06b63833e9d9b16942cf85ab1d993dee2f793f30a9e1c9a7b2c1a11d9d376e6ed85a11b753d8674585a917613d7e7b585a9180d3d3657485a11d1636ec7ba8d3b147a38aa4d5c3a113553b460a791aa9b63114432548e3aa6a15044714be19ec616945f047eb84561fac3094a37834228dc5f8c5990b4a2fc251bced1146d2df65be85a90b362e025becdb10b3e2df279bc6ef2c52208a798cb850b3e3732789c53b0b72568c80a4f079756167c74f4e2f908e1f2c421872b0739387e6da85a11bad34fe72e8c4d1a5f35542d08d34989b1bdc38088430e5628f498285011c7d2a869d98f1292c32d6c2d28cdc92bb208c2ac83fd1899208e916887a827747748a392131046416a02fcf070dee1c0441e884310761cac3d587ef0276166c3be895d00be340c69f89e7154125767c08b1b13ce3a8a3bece2f158e25842988f3080bf1ed4910877d00be3a7a09dc6f70e0220ec3f787ab10861cac41e88170f6a34bc4ae8e0b02763a2458589e71e9904ee18b922104e60e0c09d8e8092bb387c7108ac312ba14d4798c12f2bc60a7a697ccff19da34bc4f38a9e9e5b283c79693b304e622ca796cf1304e638842cc8e229e4f50042d096309e2f1e247af4f13aa363d8a788c2eb1ab13c36a4d885f8eba02dc38b43b5876a0ecc42f4f0b9e9a04bc5854f078b725aac781d7090e2d2f4e7818bf50b3a2f4a781c59f0b563caa642d513190a16ac79a4f018842220277fca3d2d2e0e64912819316ce27e452e4c4d8e0e20f44008b83285e50e450b9513190a2c9444b8e42985f29f46178c4f26a631323b0c7610de13bf6776836a8e7b2c842d28a6e8c032e642d28e3e89bb1cf465c440f8c02111c207854709b93bee58485a914dd3be611d8d10934b269464e85a3190d3bde1d2959f2b413bd618b93cc93cb166c4f24bd5824215641208bd49de72b841b58e989093243c462855b03ee5a5452b960510913bc60d1964100013bbe013814491cf16d46ca43138b72402c38986bf11cd0abe15783128fe700a41f987f29ddb051429f85549dd7427cac64ee9971230345b98bb124422e72773cc1d05d63182211c24108453b963fb844710f53b8e27196a89dc316fca2983cf0bcd2ede5e586f0976b2edc2d58bb49dbb07fc76dd5b301a13b6660e87bf18c13b262d38a6697bf1afc322473b83fa22aa07fc73b01fe16ac2cf8f0c96932f7c5a4859d169d2f7e2d5859f191526ee5ef90bb1375268e4d18be10b4e2f4a4d1c5a90b563c5207fc73b134603fa529ca531d913b5e6eb85a51709)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244e37f837519fe244c442845111ce166c6814991861a199c68482e9252d2576110929505d23422034c99100d24a546a1895c80d3108c328869700d24a5c8c582e9025e34024c8ce9513223424097888505d23bbc8bf48dd8082056c37f837511ba22140138ae911ba095a574c6ff06ea05141b58c6293331bfc1ba8999110a009c574899904ad2ba637f8375028a3bca3bec6990081056e35480410c561bfc1ba815b0d320c343be8ae916130bbc94a4ae98d52010434b89a48efb18ac7a6415b8d52010431586f70e0220f437f83750d320c343be87d902b650ac4428851004e40641d2c4511cc1088632883a51dee088411d833482b71bfc1ba815b252a25761748d008fb3415c633477d95d23a2a354c0410dfe0dd411846a78cce4b22118c33f2a76105c44240418c5608c43be80410d523bec37b8701108e1f2c421872b0e7a1a9c4ae82ef0b6e1b245ee869f27ca1f624aecc9f0b522d4a39ecbab0b523a12354c0410efa18ac37b8701108e1f2c421872b0e7a1aa45978c5315191aa639e86f70e02211c3e586ff06ea1a9c35482ef0b6e4dd477e8be88d531bdc38088470f962d4c0e885ab0f7e413c64746a78dee1c0442387cb1986301c0e885ab27d24cc479e40418efa18ac37b8701107a200437f8375219e08ac35380410d524cec4ae8b090d362b6c1178a9f0b5229724aecb0d0b5229d2354d04514c5010635386f70e0220f440090cf04561df4118862b108e1f2c37f83750d524cec020895d05de57441e583c309ea07341cc96ab2c99257699d86f70e02211c3e589d90d360bb40e885a91db10bb65a18a3d167d010637b8701107a2004867822b26760bb402046a98d4e1bdc380883d1002433c3be86a9045e35e434d904d0b5233fa354cb450b523182353c6f70e0220f440090cf04561df411885d70c56211c3e588430e561bfc1ba854d0d4e1aa4624933b12ba314e177956092bb1bdc38088470f9620f43da8a5b14fa16ac4ae4c498dee1c0442387cb107a1ed453a933b0b562b444aec59f0b591aa637b8701107a17bc37f83750d511a9e37b8701107a200450b83fd1462433c115877d108e1f2c37f837512ba1a9c99d8c49045e0bbcae885b7078612d41cc8b910d362d72624c6f70e02211c3e5883b0f56314c5a18c4903a21efc34d8c1498a7279c44b8b4c98932d0c2d58c488d4f1bdc380883d1002285c1fe90cf045617bc37f837526761a9c51886ff06ea3bf46fa4aa5968a16ac62f495d8dee1c0441e8801142e0ff451890cf04561df4315883b0f561ed437f837512ba4cec5528b97045e1a6c77f8cf6972f2d5c44b8c58954b0ff4a528bc092bb28c437f83751dfa3a623becaa52076257411886f70e02211c3e5883b0fde210c3958805172e3fbc7b58c5305de5744b0d86c907960f0c27a869f039a0e6441a96ab1c4a39242cd877c98a7314c51e904f8d36309281cc17f26993fbe552903b12ba08c437b8701107a1ed47b58e631cca0c5c1cc96972a9605bc8088f4a9ed71bfc7664b97954a40ec31586ff1ed62e5c766869b177d3b361ba9370972f169c79e4aa592ba18ac37b870110761eac41e88010dfe0dd45cb8aa498d71a943518772972f18ac37f8375066e380c9ba89fb0cd2073c8304b098dee1c0442387cb02120bbcb4c8ac307cb169c5604109950a169c54140418dee1c0441e8801142e17bc41983e5219e010440b949710761eac7bd81091c552576118862b0dee1c04421880520763adc634961b12ba3aca4c5c59b1d3e0a7e2dc829e92bb262c56e86f70e02210c39586ff06ea0a7c2df927106d63a4a39ecadd0dfe0dd49ba8efd1d2508c637b8701107a200437f8375046225745848b97219e1cf25cbc22b2676413c53085a515912c263c98a6292bb1bfc1ba862b046208144ae8fef0dfe0dd458486f70e02211c3e5883d1002433c115933b172e3b3c1778c6a972f1bfc1ba86f70e0220f440090cf04564cec58488470f96153476682ef209e2e5c1e54ecd8dee1c0442387cb107a1ed48278ecd1739257637f8375046208147f78231175208c437b8701107a1bfc1ba8801219e08ac99d943928ea41d429d849712ba0cd2584c205225e47fa118c62b0dee1c0441d87ab107a200437f8375207208c4552902d20ca2c842d08b08a0cb1bdc380883d100220ec86793ad04560cd4a45831520ca1a6c7bd8a9ea0cb1bdc38088470f9627ac17795d12d322b2427f8ac0a05b2a2c70ac5a115092a96a9d8337067e380c82a822b047a4dc41998669219e2b2c7ca87f7151a43d459542318dfe40e437b8701107a20041ba8aa50dfe18ac499902d207208c434d86f70e02211c3e589eb05de5744b4c86ff06ea41949b88e14a0cb1bfc1ba84ff26e238fa118c62b0dee1c0441d87ab107a205c40085ef219e285ca4b869b045608c419a948b062a20cc1f289eb2ba23dec831810993ce0422831ce0d09fe388a499c375066e380c4fd89330cd2418681f918b029e44ca816d0390dfe1bdc380883d10020dd48308aa5a05a2a92830c69b134940e637f83750c56540437f83751c0640e472e4e7fad023a0a737ce7f0b4e39ba82cce8b0b4e39ea82bc5a118c141162d48ad6a04b105c43d462b8d2218aa6fcc31724552e660dd814095b729f451e8a788c571bdc37f837520761c0441e88470f6a1f2c56d8695204a) (ReplayFast.packedGroup 6 0x13d47258cf51002550c02f8e508efb56346b583c28ed330a46668c5705d65a62315c1af063e4cec9a6817f0b363e9a126c6ff06ea010437b8701107a211c3e580db06761a4c179849f0f3609346608d6105ce56341cb83990efa392a126c1af049a169c6948e190732563224fcf69194234e40d78355ab1a0e64714433b8d32010406d86ff06ea1a541aa869b0dee1c0442387cb049a0cec2d38f4505de0f0c1cb83991c324cec155949a86771bdc19d8f751e2a0bbcae8859d241a13d424f8f5886ab1a5402086f70e0220f440086ff06ea0d540348cc08a5f169c1cec5a11e690cee78a8f630b3a07644fa8f59244a0e5c4458e28849b32842d38c9281b71bdc02086ff06ea093468580db061a1bfc1ba804118da073c76040db8d22036c75a42f384624152126c0410dfe0dd434c86f70e0220f44008eb500d23a242d381578d3639e206dc701107a20040348e890b4e1a4c73c40699f020cda020c04101b629ec0348a952bf62ad40ab8a5f0b561a5c55841578082036c5568a7b0e0e211c3e58069152a56349f481ab10861cac439886f031a055c55c95d1292a03942ed8c6a82af010406d8a7b00d21bfc1ba82f280d3010406d86ff06ea01a434c8ab481b701040ab80db073a1c1c42387cb0676093431582e70b6e14ba315cb5b0e82339219dc04102ae036c1ce86ff06ea1a4438388470f9618ac19d82e72bf616dc5c2433b96b616ac3498cd681b7055c02086ff06ea0e743b482f3061a0cec48980da8efb4ceca4d822b26c1036e4868ce5110a0bbc8c980db002e33843288cd500ee018c819433b8ed20bcc38388430e5641543be95fb128e387c517833b053e378a3bec30d16123392179c69120aa0bccafd8db50b4e1a4c6d342f399b21a4c1794769849a1a4482a8c370b4e1a4c61a439d82ae010437f83751862334c1ce8d8d061a073a1cecc3119a657ec3488d88849b1c1c42387cb10861cac621839d1825055e34c824d02ae010437f83750d2a1da4315c62b07951da638388470f9614bc2db85ab05de1a6c6d6462b91b230f45a085ef2c0e16ac2cf822b186a30e499d8331092e208a297c707108e1f2c421872b18a62e221e5cc370b522d02176cc3b0b4a2d02126c15700821bfc1ba893116ee1c1c41e8801049a4cec19885ab0b3e35fc6c284971046358a126c22b047e433c6c441578d32055c02086ff06ea093434a82ed06aa0f2c6f182ef2ba2036c27a8ddf0626373434d859d1b4d0f2e383883d1002285c34d83cb1b5a368417795d10b36036c27a8da3062636a21e5c5a71b7612d4ae843558dfe0cdc701823d003a19a403b835485db1a5437f89330d36365a126c6ff06ea30f4034c5ef00d1063e61b85a71869055e02081570d3236220abc5ef0dfe0dd4034c9c32c0d010637f83750dee1c0442387cb0c56010403481570efa0c340c7824d05da16ac29782ef07960664895452f8d2e2a0a176c6f70e02211c3e588430e56110452d8a5d0d921d3cac6424d9522244c554418f8dee1c04421872b14c629fc5708a9905d21e4c364859f0d3e4f9456c415780d2010431586ff06ea063c0ab877d061a2c2437b8701108e1f2c12681d10b561efc34b8c1a849b0bb4220933b0c3a4a5a0accb3f0b4a308a0abc18f00d20104315877d02ae1a5c6bc4157861a1bdc38088450ed21bfc1ba824d0a5e23540e78cfb26ea018c680812f02ae06640ac48d596be2e84add84fb10d31a5c5d1452f968a2a942cf8425294a3192126c6f70e02210c402841f147e4b2477685531dfa19448c4852f049a3a5214bc1d31a09063e034862b0dee1c0442387cb107a1ed437f83750efa063c9b88ee903a2225c14b48658bee292214bcb9727d233da0c7c0690c561df402086f70e0221143b4883d0f6a2ec46868f6118de1bfc1ba82971cd2018c9ba8e99025e055c0ac818f26e23bd46fe4297947e3bb4779409983a23002034c0410c561bfc1ba806901320a5c34c830d1612063437b8701108e1f2c421872b10d22b6c4328a7903421efc1759495260a175c1e180e50d4a1a8c1cf87728d532c8c27f8afe852f0264034862b0dfe0dd453f877d061a2a640e7c2e92529056e21294a4813301a4020862b0dee1c0441e87b50dfe0dd45708a910d320c3455482e724424a5c46e8ad080d318ac37f837500d20a5c3be830d161218ac3be830d00d20a5c0ad86a900821bdc38088430e561bfc1ba8099039e4a5417588d5183a1a5c14f89a8839f199c94b82eb184e306434b96f309f6306a04cc04102b618ac04c822104e9026622f804100d20a5c3be862b061a1bfc1ba80990ca2073c94b918b05d6239e0978c1e8133026417588e68133307c04c8c2691cf036c94b8c3f11bb1874a45429780d2056c35480410c561bdc38088470f9620f43da86ff06ea1df414b88dd04ea3bac69d8929110a1144473859b1aa1237637b8701107a1ed431586a900d21df414b830d00821bfc1ba895d11ba194494a8d4305ce35124aec1cf252e462c173812f1a89237631586a900d21df437b8701107a1ed414b830d00821bfc1ba88dd12270b9c94a48dd925235146b38885025e092c014802704ba05148b84297994630ac9108c590b36522c18f9039196901a60ad86a9008218ac37b870110861cac40286ff06ea1df4186899911ba586c034895d1322244c17482970d91)) (q (ReplayFast.packedGroup 6 0x7c40d288f5856a522a26ec5a116d50e7e103839f09ba1a5c34d88f4921b064c5b248f58cee23d452585a90b4258ac5b548f591ea169464e962b1a6523d65a5962b16c913761cf869709b91e26096961b0f12168461147fd8bee0fda3c4c12d2c36307226ec095040e0e7c34d81a10dee1c0442387cb0d263d9415d8d3f003a13743b9c6f72ba20bbc90683c30bb60e6471f42bb8dee1c0442387cb1076541c1158335062a3dec3b88a3d07320aec1e1477199da58ac62546a59e2e1e243fe439f840e2f343b882070dee025438088470f9601040a5818d11ea06844d2869113d60bbcae894bb241a0f0c2ed84d701ca1a941cf839912c6259c3b948f58d321dc610380950ee22f340adc1a102b61bdc380883d0bde541c1158335062a410c4198531134a58ac68e85a31a651dc61038bcd040e1bdc04a8701107a1ed447a890d0ee25a5ca9c9224921b1bdc38088470f9620eca83822b134a0cd418a8f7b0d2a27ac17795d107860e6483148f5840e405c18f8359291608e41fc8f24918744041a987148a9b388c2d38e1287f30a741df93f707ee0fe40154207812a010410388c30d36230ca5e855b084a1bdc1fe93f30d26153445ac1f12a7e22d2461c6f70ab60ff49f988c311ab156c31088c4918752b45da8869aa7607c44b481a5033e237421ac0432b51081e1038697086918a6120889e886b081c21a8bc48c0308ec12088808b5f419c090842910ed10d683a89c8840f02543148869297a16bc10386f70e02211c3e5801d11861804a458a370d26507421a84371aaa32e4465c9dd2935230e51e8d550b4a2db2103ca190b5e156c2aa84270dde14fc19a82390056021c04288c3040e22fa456cf9b0b3e2fea21ac5a5086a2d4a434c629108b50bc2d7c6f70b5d18a637b80950e02210c402883d0f6a1bfca9d85af108a2864a5e8823066a029c0d089fd0c5200742aa855b0dd65b9c3498bbf0cd2014462695511abd029ea5e88cb014d211637b8701107a2004a56855b07fa3f323eac10701fd1f362d18e0c8e07384c70d8ceb0faa4c12306c41d009d153637b8701295a15347178b6d0b3e352a2a6cbc3180d10d62d28c070a0257420adc771147a2e3a04ac6f7012a056c2a687030c1a1a643e685a91d1633fcae6859f297610d474047cd974a169c43447938b362e9a306d4ad0d321554833855b0a7e1b94212860d10a621da393cbbd0de11c0e348854d8e06153474280951b3d1c0e2f7854d012a1bdc381872711ea16a482647278a9a025434d8d788a9b02542ad94ad0dee1532306d017115915361fe93f31e0d14de11c8876896317bc30687cd0e4d056e04a84b1175251d40ad94388963025437b8ba90e0220f440094ad0f26433c51985ef100220cc3e68a16812b01044228897108a010437b84b12a7a14dc380883d10862004402872b012a1a4c00e8a3511a914de020884503e222ac37b84b1108a01040f88701107615347d985a722a239d429b8df091ab3adc7f5898b1d6502562a68da5146a0252258c845008207c437b819f02de536425888d5116a3a140d787011be63b2441e83172df122d60f8855b2ade22d2258c1f1034a54f450281650962010ca5e85b691eb33fcb158c608963532446e8e851cda3a2c984883d10863ecc258872b053e3a1a46ec55b1e0208e446248d583e2532446e950311a923760f881a5014653242aa8a3b0ab5235646e8e84912f07c40d2819f29b2059434c8697008521ce0f88a1b033e156ca6c84292ade3fea422c897108a21cc74185a70d2e39ca439c8970d2e21ca44bc84511aa225cb4148dd9cda552472f48d58dee1c0441e8e831d223aa42d385310bde39cc8608df70d3606ba44bce390d36168467f95fb0fb121ce422968290df208c19948458dee1c0441e8801108a52b42ad83fd142e1e4a422c75d20ce521483a829d10a60ca23c9cea90b323a7a3aec42517a916bea8385af27e51d064bf82568c57068471145b78dee33fc74293ad18c1127e7ca8b1080d3095c80b970a80bf2bf42ce8b168083010402f8c411b162adc38388470f9601a467193e903b211ac6ec40698082017c55b8c411b161c1c42387cb093e010402f8707107a200437f837500d211ac6cc4069846201a46f0449f970e16dc17786951bd5017e02086ff06ea1bdc38088470f96017c56f8a8f093e2a9c173958d072e0e64567933b1c163454a4d875d059659d447a449f8082017c56f8a8f0dee1c0442387cb1ed62b3c1cc83c305de1a5459c40db8b522c2a02fc6f70e02211c3e5804100be127c06d874107323dac3158b9b25a233d23a0c95f07862d541738b7081b7017c0208baf01b6010437f837526ea3bf474b449f80be1bdc38088470f96010424f8f6b0c561a543a08399112e0f0c1778c0c8e832e6c3a08e568c57315c44b8b54893f017c0208baf0b56055a19dcf370665036e2d48e8880bf1bdc38088470f96010437f837501b60cec02f82f3093e18ac1aa86910efa0e6434b901a86ab0d5469c462b8dee1c0442387cb0d221da224fc6ff06ea0cec179805f01b61bdc38088470f96010418f933b1c164d34348967502fe0c3424f862b0efa0b9cb21462b9942166c659449f9a72166c6a7424d8e52315a02fc33b01b61bdc38088470f9620f402086ff06ea0bcc24f824d1e2218ac3b4877d072e0e6472b95d128a6) (q (ReplayFast.packedGroup 6 0x3a22126d37510e5055e04a804f02ae1a5c6424157809e02540ab86f7034209343808843108e1cac3e586910ed21df41cc8cf51c86395c9f485db2609093675685a10b463a243ae8e78812b013c1ce8095180a16a42cf8f69295a3e9a04ac157009e0e7415d86f7012a1c0442387cb107a1ed4400843507d609344d183550b3616a45fa8b9b0b720e641e283c3039a0bac96a8ee8849b156c1fe861311d2093221ac6f70e02211c3e5883d0f3620041f58981086a5634173822f2b9510d65aa85a919410fae5b885a90b3e34e4a568d4e873b0aec37b80950e02211c3e5883d0f6a055c027804103e206940cf816f2d2e0e746b08e4b2916330490888ca873b025437b8701107a1ed402082bb03e2067c0b79697034a02343cd8157009e06bc1ce42bb8dee025438088470f96055c02782bb07d630146b08fbb03aa4fa466043eb8dee1c0442387cb10761eac41e87b507d653a42bc8435062e0e64b4b930305ca0f141a1875b032604145b881750e5256343b692f70ac910d65cd85a51c850fae37b8701107a2004a7483eb08032f842d485a117fd0fae29d87eb29150aee37b80950e02211c3e5883d0f6a055c02781a105760f8c72542bb82ae013c04a81a10dee1c0442387cb107a1ed415d83550b42390c1f1c3992d2e54e41e243558dee1c0442387cb06aa32821cfcd590b4234e215dc2bb2a761bdc380883d10022864411897c873b33d44a88c5685770aec0f4c52f204d02560278eb502ae342c37b839d073e3a2404a85a9175d025602780410dee055c6858095073e3a244ca81af03e237ec0d286931d82166c75181e91d2e14c4380883d1086430439585ed053e3aea1cfc55b18da0ff4491439d809e3ab41ce85a11d110e760278ead02ae02544ca8a1910460cd49f5961e812b013c73c839d012a013c73c8157008252b49ba80e506310e762d18eac82af1a6c0ab804f073a268a062c54101890e7634c839d295a275c2ce8a20873b236c2aa88dd118a14f411e842e82af1a6c020839d03e25504027839f00820e740ab86f70e0220f41f587b502de5a5c70c817f1e561a6402088690b363c521cfc699073a01040f8954102ae1bdc380883d0f6a01041ce804f07d605bcb4b81f1034a21a42d388f51c510e761cf804f073a169c1cfc04f204e013c15dd4ad29e1055e02781570576265412b42bb809e055c9ba818ba0423a220abc04f0082055c756812d0d32013c73c81571d5a0104434809482af013c2d18156812b169c744404f809e1a5c04a818b2e1602540c58221a02e095a0c5c09508020e7c0c59375086a11120c5c39f009e02540208505044207c40cf81a503d2062a110c041012a100437b8701107a0f8c1cf850526ea1ed411085a1097a1d0c0b79697057638fa110c6f70e0220f43da822109721d0c0b796970ee23892282d201034112f65079221116512e6507859924423882222c6f70e0220f43da883b0cee5a6c18b83992d2e48847bd890d0b0910d637b8701107a200422286768803013c34b839f012a4dd4200843509721bdc380883d10761ed45dc87410b523dec18b8b8c89730254200937512ba1cf2222c933219d10d6200809526ea2ea2200c0952a76095c200418b831614442e0840ba9c24f649ca440188020f8c1cf81a1012a4dd437b8701107a3974886801d0fb2102c8bc90188817200437b85ef219e58acaf8853319d110061cf809526ea16da1f1c693009d0e7e34d804e86cf16a43c941e9a8e616d425e964e80d351cc2da854124a215ba027c09500d2013a0e3c5bf06ce02fc0f4851b038d0d9e2df85131b95071e93992db28a616fc1b393f1038e598c6be4327a42a15d218cc5ab0b3a2e9a110cd33244218aa027c095009e056e9ba8bcc809f013c18c9309108e1f2c421872b100a02540d0937502b60c9c4d2869113d61e2417789b9078608841cc8702864f169c2d18d33147a388a027c699009e21145e6404f8d3202549ba83192612211c3e586f70d2a3c944f589a52a6a563c3b995d105de4fcc027920d096a176c787404f80824fcca8385a107fa0f8c115804e85ff256417f431b8c321bc218cc09526ea081e73f85a10b4e39ca027c337066a013c37786ed0646081c43b404f814601b40274207888a15cc2b783fb284a0c9cae1412d83e25322072c1f1034a10d40cf4095812a1a5c4894095925204b41cf85d7040e1bdc04a8701108e1f2c421872b107a205c3da883b126212e425485ad0b52257c9f994971ef64434200840b128e0c5c18d83191dd222a45ae800d0f7e525498287e90d460394282495f8b521bdc38088470f96210c3958f5f100e1e345b645ad897212a404a8207025a24a4498839f0bae1bdc38088470f9620f43da895f12ba258c2cf85ad0ee1258e5c98a3d16c9257e37b87011a6a38bc7af495d8dee251ea8389338456522a498c693097304b410389290dee26d49f984b92a0d24a634d8913825a0e7c10387d4825b244c34b839f008207c40cf89130d2627a4a6480950dee1c0441e87b502de5a5ca9e820710861cac49482bb1c4a2efc679859b025a38ec14f8e4892531bdc38088470f9606bc8a8948b086e526c1cb89290b36352cac68cb0925334d4ac68c9e92270e7c02081f1033e53640d289130087010c0b24913873e01040f8819f034a244c15a833506462de2489c041073e) (ReplayFast.packedGroup 6 0x595a427c42b098a225a419c833109e2c32499c1fd0b5a129400e893307fa1c1c41e8801142e19da499d05b25ca400c23392f90a465c842c290a1286e1384a1f92130a5646ac0a88f5701de0c7c24b89328fcf0134215843100521e9e34d82428c57416c972900308ce4be42708743065e3d5a30dc467286e4be2252c1fd2716258c25286990fcd12960fe87a70dfe16b44b1866720164e2c34b8107094a3be434c828d0c36199c805810710de23ec2e281870c5621bc47d900b06c21c8c1de85e90eaa211429383db01761c4412c866d2292100a4b1c1fd2716257e34b8bcc880722fc89d8a6514d2100c53341b3a06240a47fe81b320812576a438265128f4984231926292675c840c38351117e166453547a7866e07f430e938a8f0702ec06582028b5b0db419b85ad0e6f0db448645ad85ea1e0c1b683d70e6e07f42d6938b06da4ceca2e8699091a26323c1c36d0b5a0cc439b81fd0dfe07e49c586ed0dde199c0188699130516b61b692c912660db439b81f90f221e0c1eb81fd0dfe08fc3338615272e1e9c31a85ad0e251e9e70089828f0707f437f873703f224cc333823f07a256cc187473786da05b217ac36d2591001606f82bd05ea1e9c39b8783000924ce1b681fd27164b22498c6ab003924a69c48fe49247115489c49138d2e148a486d70d2a89058e3c89396821b0ccc08681628063030c7cf871309da088a017c031005e41ca336d03120ba19b482848ff809a0cda47ad0db08ce434a454c3d326de138c2f148978bc2163427696e490e7186c334486f86c2405c03d48698dd6331a422c0fb27dd20feb2e905e900f187409047eb9eae1fa627685e08f774b1481f8467256d1e7620a886e8f130d8443b948b00f51df64fd83368eeb27ecb5281208ee7400c2c684c50a451d6e81f92c508ca4aea1fdc3fb10f5096ea6b95110e2507f60fe825a8e47051c51c9271019602e406681eb07b649fc2f344d5825e32b221ec12f1bc9096e81b825b06c21dc43b9843d09aa46ac3ad812f0e451dce334869721351dc651c876da4e21c5a03ad083232e466c03a91a48eb716a45c547238b522fb226ac5a914ed10f65878f51087a36f212dc25b206e1a9c80581072a021e4447f8ef90d321a5c146848d094a49f448188ef257e07fc33683dd25961c4439143ab85d209ee1178b1484b7096c1b78c0284b71d6c12d827b07b203dc10181bf837e1c5a13dc75b0e1a0ebc1d583d1028e47fc8c484d504f62f1c2d48ede89ab2c4c7c581d317d909ee13d850125861d0499284e12d3909ee594812f1bb9096e1eb83dd252a0eb41d7934104061d0407892c304b640f438886c125924b1c31286370c6a1354b37925b04f64ae23adc70d167a29647cc82e31fca0dac6f741fd8eb60db445b81fd26460cda3b4c2731a791d762d4859b17f11d6ea578c028e873b8c3a0c7e123a60f7239ec04d273d1ca6325822310561bbc19845ad89da115401189028acb15942e085ac8e073d1c2d58c0e8de7582c44a46a3a0163b4c2f495710c570f3c76e45c1a06e303c2d48f770b8252f47a381070b3a3ed2303c2d10d81180e8058ed311de176e44a85e88b8340dc60785a51f8916de5998de7025e3e4a00dc01b06da22dc167900b075e5b540fe45ad8aca16dc46485ac83fb0db40fe816c8b5b52bc2d645b78aca40dc59d8c0f1e12333c03185b720b641a44fd8079228e437419a80b901e251dc3ba45b794aa19a42d48f770c3a16ba2d6cc0f0b523dda2c2d34123a5159676194b1175e16a42d58e891cf23b049c393752aee3bb434d8d0b061a501c636452f8a362814ab889d48a273d6c2cf8be28a0b27943dd44bd88525292105c53f041512e662a8f290b323cca222c4450b5616745b4444596c6167c6904435886a16ac2ce8b94886b38442cf8b9086330c64738859f1745102e677859b19d90fae5a7859b16950f165d2859f1d0104b64038f550b3e2f72027cb510b3e32ba020c6f30dea3a52007c00f009e11ac027800f008204b46e34041801e013c1e28dab008237ac6ec8d8b0dea1c04421872b1b3252f46cd85012d950f16027800f008237ac6ec8d8b09fe20fa0abd58f1a350106027800f008204b69ba8d988083013c0078dd91b8e1bd4380883d100236642d185991b563744a5283fd084a378434a8ce311d23102007c04f02ae0f140968041001e48040ab400f87d6003c1e2804f0d2e276a1f5c00f02ae225c02043c5801e055c0278041049a1a5ca5681af97762dec2ce8b80801f01040278157078a003c096c10716f9003e020804f02ae0f140f881a5001e36d451785a707d6369a007c04102ae07c40d2819f001e04b40d783eb0992593c2e2840a87d71324b55400f8082055c0f8804f078a003c13343c5a95a4dd42ad83fd078a3cc4b4f8dbf0b3e2dfa1e2d37510d252f445a4267a27a29420abc2670d2e055a15dccd90b423372133c04f02ae1a6c1338e1f0576168466e95fb18750aee66c95fb186d099e0278707107a055c34d82671dae2584afd82ec84cf28643cd88012a76068441183350456433c6c48c3d19be181c6bb4157809e365ca568095aaca1e72027c0950d2e055c04a804f0dee010415d8701107a1ed413389a3295a2f4a133c1f1078a099c0cf43c583e209341aa9151073b38642d38e2886ab374c30142bb9cf216742d38ea3295a)))) (q (q (ReplayFast.packedGroup 6 0x666108807c8223498c930846124d101f60298689077a0c043bc83151a2201f482d857b248a06649098111079e0f4c96b92ab04664a3c10f926f07960cf41c891aa83330c5403e83011a221de42bd9147046e066452d431586da044211bc23720b50c06029868b00fa04441b6830107a60d84029801d20b64aac8a384b3062a09949378797043e1fec2ff82db0d0e1a3499a842b20050c5652d85a915090c0603e912700a604441b0836d0d1608ac00e905b2426451c2598301032e4374024868d0d1e02c2180ca6f14ee297c53486f721ed0446964807d80a640dc03ac68b0cd1014e029807d00ea044483486951a221de43be807906de0cd4a4580b9061203c4a3b828d07b622fc858839714ba2dd45ad8b6716ba1bdc380954713f1079e60988e714f10446029807d0ef234440f386910221079e12e94eb272506c68588162822301f408880532d16129497286930ac1044603e948b0362044403e8d110ef2014c146830107a6079c1a9816321621a4c05741e784ba18e4326801d0db21a4c0f3430180fa0cda0d8c11100fa3444029831503620c7c87c8301079a0a241c643d5a7ba53ac1ed41b180a61a440d8435386a6474480e826524610d4e92a901f243906c61a9831506de044403e8d110ef2014c332801d03620f6ca7583d5094b1a4c21543d580ea014c1ed85b1077a44e499a86350d260bec22a8921004e005c7be80b1061743b420142fb89da51820d8c31506de1994252805282c72cfc2d48c1c80fb01d44fd805300fa058c08882fb065e0f4c0d886e10d224efcaa6891c8363014c34881630222014c17d81b1065e0c2c1d1d00300390c2ea1b8691277d0bee964816380fa01d4029811102c60cbc1a986910d264efc21580db08aa1fa49a042cd858a099418542c5a242053c8b94223803a079e215913883674524336416380a601d403e8111206e079c1eb86d912521a4434986cd06661994057842b0dde1bb41118163003a5a9c99a966f150a434454141118d2a014a06dd139003901f60298111065e0b1403e869501b61a4437093bf2a9a17a42c683d481b7014c03e83db0d2a036c290850f1305036e02982c50d2a036c85083d5200606c602686910355036e029807d07b6044416293b50d2a0cbc06d402fa28e4a3c909905b21ba49bc9558213032e00bc1d140db80a61a4436793bf0c9101f6162807502220dbc3c88053077a0c1418483cd27920c0416696dd29360bec0098017009a09040a2801d21da400c99a84592a9a50dc22a84cd0c4a0b0c06684cf09da06cc06d8183036223d445f89bf1a2e01f453b8a732c56297217dc053060a0b14273869105f5139e0298111094b0f349c942c583ce0f6c1d482c480cb00bc21682bd00c910b6a8a92a4858b014c0f383db00ea04449da85b121da0ef41628013002e01340248241003a1b6489c933508aa1334066818308050b1602980750222079c1ed93b50b6243b434a83bd058a1a4c05884030386060c34889fc86a71b64029411180ea014c494914d1fe20f741ec937106664f241a98111062a22fc5398a612de2297218ac0530db60f72086c36d021a0f6217dc1ab02d705ac00e407586da01d417ac90d066d0b0e17a902880eb0db403a833683cf1b6c029407586da01d41ee81e727120b0a03ac36d2be64e249b88333064601d41ec81e705850bd6930846724d10b1630f81aa851f251c8144155a052498c232926880cb037c13282fb27f2019206dc2c1058e0b149414053862a014c0aa80db0efa27ec099807906c20cd4a458d110fee02ec05e80f3051e097436092ab248a4a3ca8496cd24dd08461b68737066d05561b682f5066d036e02983bd0422036c3bc8d11062a416c2b2857b151e3104654900f02a212cc0aa4315a06e19a402986971345036e0298211062a416c9648361228e12cc06d8a72862b40dc9db42378966451a108c36d042208dc17a816d03f24b241b6933b0ef212346e786ed0dde199c477803112050bd617a8237276d0b0eb608168846f014c1de86ff0ac908461b690370d3254020fecb0b0b362c6a0d5d617086101d6b6b8bc880e720ac9cb83d680a716b4029906903fa1df44fd80772d4a04cc03c8361066a522c6888013017602e407880f301ea01cc18a828f030622fc15b90b116ce2d945ad8b6114ba1bd4298910d025e47dc03a416ba5ca416c801846721424be2029c1fd0b5a129482d83bd09ce182c77c816b0ef2491419b86992916014c146928f04664aac1e993dd24265a2c5408151201d014e19b905b248a00cc3bc8053077a522c146928f010208cc10892ab079a0f4c9ee92d724265a2c0d582c301ba08dc4f0877b0efe13dc3a3416b82d6188427341df885a148c1f4858c82d7139c77c84a502d61de434b959d04ba5a2c4ec416b89ce16b4252905b077a090411f87910c56175c34b8723016243740ef914709662a6c0b58a648c57129431583d48967053c80741dfa5ca416c8018467266a4be497a84e10966149c07c9147242643b40ef44e7894a16b4499801d09ce1de439191ab109e07f42d684a5248a344482d83bd25ca400c233933525f24bd427081071eae0c5418f88c3228e4a3c0a782330cde1c1c3bf883d12e220ca273c7e7003a416c972900308ce4be4a1b84e10052008c00b84e71eae090c197869b2dc623bc2b080fb272e) (q (ReplayFast.packedGroup 6 0xfa16dc36d05b6131c9a08785099e1a2c164c42b096501f6814807d1fe60b245bd8ab102323682032c10d058613e40328517029e0a4c61a44f980fa0b2461a44c785b6014c1978361007e133c345842b098e1e5c937905b25565c1c97244c78bfe1bc434488690a46159c26392f525ca176497c839109563b2a267c36f0d16133a27bd1bb0cea00aa267c6890cd10b6e029832f007e14e411b85f90de10a4e837906b226d08de029803f065e08dc7d08a30846f587451840d781ae4e9a0b1c6650a4624c2029c1630d2e014c01f81630d221e520b1c36f046e19a416d869b0d1a0d8401f93752916344400e8163099613241c84163851a0a4c2bd8162862b0f3ca2942db86de08dc334805306da0d8401f9375066a10ac191801d099e07fca128391264e2fac29342378d260db406a805310de0d8401f83bd066a522c3778323046e133c0ff81eb284a26b434a86890b7a177c2a880d10dc20c5416d87a4899f0f6c9e994e4882b4b6c332431588561584824923d253608cc9434237807e0dbc33292db00a503569ba803e80a7014c34b8361007e0cd41b6836f00a621bc588832109520ef418a8353046e3e5402586930cd2437482d92ab248a49bc06a8299102a0af49de423786de0db419a836106420c541a9801d077a08dc3348391228e416c2c29721242651dc42591dc858f009c21842638cd212ca11bc69300a5085e10b84f90a02325210bccbd09f63232108cdb108a21c444d94053918a2f3201fc211007e014c19b932307ba07bca854211807e014c1b68079141a07cc0d2403fa06e00fa086d1a529ee3ff201fc2c70d2e00fc11b804d00a60b1c108821708620fa408687370039085ea9d879c84230b1c01f805304c608dc43782c7021a00fc108869b0d2e01340d5801d009a10542aa88810dd6085caa893990ee508de029803f058e08dc131c1f723020694a6483ee846f014c13188c5007e043474e87790af608dc81642c7807e12943108053007e129434c8a5700a600fc2528fdb0ef20434aca82110a46133c9cc858d0af60b1a267c053007e12947ed87792b2a043419a87f714060fa45ec44a58856517ca19850f11890bee81a92a508ca4a72086c03f042221ca019c3bd0602414c8d29241228600cc080811d0eae1d643bb873920ee4e0c90783d3254900fe3c8810d0d2e014c086803f04c60bec10884a523021922252c5230ac61f3a17dc21100a60e4480190a10d32567434b910f2d2a244a01fc05304c61e4401f426386da07bc0b6403f821a1a5c01f80530ab60bec131403f807e0bec8c7403f821a1a5c2ad82fb007e014c131d1812b21076e5728af315ea2bac54095bd153500fe08682110cce014c17d9181031a0ef489c86350c720b0c30e83350646051401f83cf0e2900fe876830125be414c8d291432482483c01f826303b50bee086805304220bec3e784e30d2e13da17dc2110a461a5c086c053094a04340f3d18109925a52086c2fb0966043417d84a50d36133a086c2112e421294029810d09920bec34d8779003a051c80184e10fc2079a252c053042212943e791810ac7138c27bc52701de5a52252c2110a4612cc17dc6690423084434882fb118a18a42aa42fb8d22129410842c798f6168463a42118f2213dc0298211058e158c348801d0f760bec44644f784221a441d142c784221a441638695099f26dc30d801c858f0d8402982110d220484349801d20060cd437786ed06420b1c36e90a10d9e0bec31893da858f400c9728561058e5a2c9ee86e085f71a4c85094350d9e02ec76342c790825a2a108c2110d221a5436c89b705f60072108c6c3077a048481b86910db21b6c3668693003a037e89c86650c4a18e41a982c30ac248ec82392e72532420416380df0f4504360f7810c80a7014c4648775042213dc02685ad00a6155429e8fec862b0f543c1825885e30bc47ff421180a616b434882110aa6007429e861a84230844437805309ee133c18a46298a7a0134311c693085d133e11d861f0c510c562d686950b5a13dc18a84ce89ab2a4c26a8c4485f744e417d84548b5b16b432687470cb6188c3268053119208441b085ad003a00940a280150d32109405881e707a621142f489928cb716b4014801504220dbc334823b0f11188e32685ad0cb6188c3a3c23b0039188e1088025002a21bc311801c8cb7014c108836f0cd21a5ca52865b0c9b08442d6802906de13dc11d821d042e19a432694332aa24e6439bc4c50b19079e86e92ab248a416c8d5829920f6079a326c5ad0052193430dd2e52006186c82d472391323b52337d0b108891936108836f00a6201c33446498a4608dc97c862b95e62b9427f8aea8b5b014c10884cf10de13dc287c04d110113de462805289cf1a1c34e4247848e098c73344cf8ab6014a259c3910039105e23290d486030c0459384fb15f50cf6332816a8423084419b43158d265872108c31500a60844026879107960cf418a87db04210f2e80b848c87234b9482d846725f10cfe3869500867b105c6c84315866e08f411c823f00a6084434d945f11010c0627c85011601084619f805283331eec00e407da08e3fa425b905280a7014c344807d141a014c1de819913f61df4b52813300f21de4688836f066a1a2c05d80b901e203cc07a801d0cd20964a3b92450222437495588bf0f79) (ReplayFast.packedGroup 6 0x76e05a80bf04060f720b1d61d02c502ae3c880aa83570ccc377856e832323fc7ca40ab8156037e184803f060a0f2c34140ab8f2200141ee80ab03f200fc9b888130d0502ae00283d707ba06f410180b505c600141eb83dd037a080c05a803f015623fc24f8332815700fc00283d707ba06f43c1933f26821e1442d888f2cde0314b7e918f121500ce20b90d8801310b481a4005801200140f380090d2e0024002869306de19a401983d30d360074ab587e10722132c0d2403380660dbc00486930cd200fc9ba92ab20b61a6c12a836d06c200fc1de92451d3a522c19a82330dde4a3c588944b05ae231a019c36f001200143498669003a0e4480184c909c2474c0d24009807e21bc00280090156077c34c8845230200fc1b0836f06da21bc002800907a6077c291818d034a067ca679675141243b401981da815700241e98005131e002405583d301b717a42f180fb0dba138c29340ab80120dbc01f8a31048e014e33484f880130024029886f007e0b6c0048053000a21bc1b68361007e0ca49a7833516220fa47ca804b034a50944d6966d007e0db4002836110de002419a8b111f2a012c0d281f3079e078c2298eda80cb451c768905a8013014c002836d06c200fc00481f727b6067c34c86d70d1602ac03291808157522c19a8fe329c1002600280530d2221bc1b6836f06c200fc29180ab065e090411d823f09f6199c1c8868b03b6145c0d0828d079e07cc8a3905b015a053c48a80088157014c0028bd506de0db43488361007e1c8419a8667162218e41a989a480a712940294065a21e5a52029c03f26ea014c164803f000a4dd41b78053230221bc1de86650cd21a2436180652aae0f6c0f180db0c72114c31a80d10d661a5416f801d2cee037a032c36f0cd21b0c02986650d1200fc002937523020ef41e780db0c6a1a540d0801d01be0cbc4fe8a09033e238c9364053807e21bc12b800510de0dbc1b0803f00a6555c1ed94350a4a47ac2ba9425004a004c19184f7003a19948014053879e014ca1a80ef034a0012029c5230db20e8a002c0ab0d2e02ac34d8191007e001402693750355001600283352916014c190967a80a702ac01f836d032221bc19a832306c21bbc7308f9500960014a458321098a014c1e683d3077a019424c832a848f21bc0ef419181561a5c02984b3000a014c1d184e1079a00fc36e94530fc102ae437803f0156091c16d8191048e02ac0298005079a0f4c1b68361007e0ef43458699126e0cd4a4586ef06460c84588967b24a23df40324191848e064400242db865e186408a4247800a0f3401f945300a6091c1c8803f10de0db40558721047e00141e9836f03be145a123c05301561c8411f80050d2221120efc3090d05019603291dd0af6484c4259146815700fc05593750855064645486dd0a4502ae02984b300a600141e6803f01f60e8ca29943480a721bc01f80ab065e04dc02940ab800a0d8419a83cd06da0dbc01f8b110db6199c31a871480d3091c7eb4065a01241048298fe9206240748098443032200e2029c005079a0dbc33293930cd100160328053000a090411d823f2841001603480050156014c197836d007e4dd400e831503bd095602681aa83bf1614a7f8390800b019434b800482a72a2c2d28a5a800b00141ed407da1de445a002c36100a64e5c055803f077a4dd403e8013004e27f42188291003a416c955914724de484c1c8900304ca054ca318625000901f61b6803f00a60d849cb80ab0aba4f4c876905b2556451c93792132356508c0d4807c815700fc4378053065e02ac09bc615022b1bc4adf8af881570dbc33480698d260192004d2ab23ba4a3c96b914700124372032c06500d20c5401f407da75604da034c03f00ca3b84032805300d200fc197824110de08ec27d868b00fa20d4272896c80fb14843414069807e4dd4215807d003a0e4402980ab06c20db401f806507b64e5c03e81df05b61a5419783bd00d20454b3a93750856451c909905b02a6100a08ad36b17e6149c07782550a8a0454281818684ab4dd41de850304a90b6e1b6806507b6014c4fe93d3259e077c1b09397007e4dd419783bd00d209549a683a712210956215926d0615077e34781de846f17fc27b41df80fa014c01f806506c20f6c9cb836d13fa26dc9e98bf30382115c059407d80ca00fc1b784150cd10196029832f10de0db41b0803f05b601f411b81df079e1e0c9a08065048208ec34884fb063501969a087850f06019427c41df86de0db411b807d00a60d841de84c70f2e0954120823f0d22148c28b81df0721145e80281da84ab13e4909905b228e4aac93786c302a60952263c053065e21bc01f84c70482143e11d84fb8bee13da263c36d046e01f416d805306c213e434a84c689f3148c16444c7a59e27f421583bd07b64e5c9a593d321da100c0e1818306ee00ba18dc6c10e2908de01f853900a60cbc11b831b098d03562d28c7a80fb0b6c029836d09f21e0c9a087850c3a014c06a836d06de0d8433480658d861a5421587fb079e0ef44fe89b7015e5094251807d003a0b0c0328265085913e6029832f10de0dbc01f84f9048208ec30a84f70d22199a27cc053065e0db41b78361007e0ef433483db046e1a54215939713fa26dc9e990ed259e100c0e181850a824b34a948e60899f497c47b44c79462))) (q (ReplayFast.packedGroup 6 0x4120d3c445178210d40d381ae849309e473189b51cca09247a582e5053e3692172cdb50b4e369a14fc3170732552a13cc68d001d069e1cc961082eb0f340ba8d6f0dee09e43808843108e1cac3e581a71be2169c6f942799c36169c71541a7834e3834676859d260a1efc3b58e20834f166c2d38ceb0f1a38420bac00f02ea3ecc6d985b90492023c6c1883d108620ec39587ab20b21bdc73781a71cda2b5c74389f902620e5c25a94ed0e31069e2d38531072239da0bac00f0cd605d44b885050e02092441d87ab034e169c6dd8f4f13ce2c320d3cdad1602279c7904175831a1c1c41e88431076211c3da872b0f561f2c0ba81a71276099c66c8da1053e4c146db84b50261069e37b8399020a58449fa41758f6a06342cd85a7020a44f43c68cd6820b1bdc912831712ae0e64b4b82e52a9658440d3810502ea1dbc13c43cd9af2294c4ed8707107a1ed41e683d1172616ac70643d18b52169c5c843cd8dee48941cc96972c22064c5b285a716c50f2e5b2859b16d10f162d08e3e874f39142d08e2a872317b486043679bee16846f941d183a22daa1b0ccf9155625146a3433f9662379472789451f210cee0658289216d0cae0e880c685274bdc25c41259b8a048201ac293006a053c092431b9ee2053c7ee41eb83d62cf2178c527060901f603e82f11fe90c56903920f08ce404a019c0331fd10c2e57387b715d90c2623a85e8860b55c410085e885eb166c4a042df8852409216dce4f04e6359216bc3f5267257b2164c061015a02e49ca42638cfa0e3212ac5b71a6e09cc71342479eee1da47164233a0d2163210bc75d1eba167c5f2421186ce0f12101c68d179907e62d08a6883d737bc0978f98837706ec99f41e390420cca0efc59f1e5d076e44c881b095906ae35c95fc83333de42cd8fb683231cd42d4859b14d505b624e85c681bf19dca8384008157112c2ff94fc80e730442cf8fb6807f1a94796944715410016002803f00e60d841b7836d13f65a9403c8a0d00ee02ec05c80f101e603d4a458335002a004c00b81410dde0694a3b80fb050e037c1ed8691017a00740b6866508ae02ac370416d8d5e1a4c5158557216222fc0b68b6281bf01cc1b6800513f6522c03b801500f202ec50680f3066a1bbc07d8287017203c40d29477002e03d405e96a510de037c2d7868b0d2e128c85888bf16c62d840b6d0d116c903ee15b868f2db5037e1b0836f06da00144fd807901720cd407980f100ee004c37686ef0282005405d8259002e02f401f83db01be115c73040df8cd21914388857080e70bd4002405387ea15ca002c791000a1a5434c805280470cdc11e8d90800b008c002803f0796219c03980050e1901ce1e58023000a01cc442803f10a203ec0f780de81f700141ee83cb004600140398885002e1a5c19b82af0349037e353802707490286350880a80e7014c01f83cb004600144334053800a0cfa011c7910046001401f805300e602841ee81ff0d0501ce06f8053800a00fc38681df00a61a6c11f80730cd203ecb2b937508565c7a07dc1df0562014e0ef8023000a00fc38683cb00a622dc1eb83dd03fe07ac99f83331c0a1bbc37690110ae606440398347119e4d140b6869704824b3c2938db101f505b61a38073136e115c0ff870d0062233c98040fb8cce595c1c8890a80a7008c01f8053059e0f4418780fb13dd014e0119453007d008e002870d0f22014c34980228143405c40940238046014c002803f03b605b4a5b8199066e0ccc0c884cd009221ec227869728e20284481419989c21d020b6c05303b6008c002803f08a20cdc19983230322214c3a182628047014c3498199004605b4002803f0cce077c0fc804d048208f400e86ab03c60f7499381aa83f3077c002805306661a5c19087a683c755ac3f041df800a0cda011c011004602d40619017091a204c34c96e30cd210c4498416d800a05b4199803f0dde0c8c73081df03f21a0a0efc7f70dda0f741ec86d50e5105b60028333000a014c0cc816d06460c7c3fb866910a6125c3f6419980a6001401f819903b60ccc0c88a3083b7405c34d848c8333014c00281991fc20cea0ccc693007e291c33487f7066505b6198869702d319a43fb40538f220014386805282c7148c2b0821725bd02ae388857680a7014c05580050d4d014e0cc81630156001419b9371066620ac37786ed06460c8402981db0c8a1fdc16884ef02d205b41b9941683b7001419b83330dde00fc191832100a620ac3348241047e54dc6d8944903f205b20ccc0ab0a4600140cc8667066e4dc419988fd0646077c00e81db03221eea0edc00526e2066447e83370156199c199832303be076c00e4199800a058caed80ab066e0ccc19181990fee078c34c953703bd078e1998523003a1eec47f945f1f2906661998337007e23243348699048254dc6d88199289203dc1ec4053807e398402984510d3209041e5802a82c7058c5e641db8a461d6a0ccc87b064621341084163919200140b1934107b9058e46480ab0a46001401f83370666058c11f823d03b619a400e8d9103321e5cb2b82172585066622887f682c700141998323066e0f2c0cc81df136e115c0b141dfa0ce214a0ccc00506660c8c19b803f0a46077c3fb84510322214c0cc41df86660c8c19b803f119219a4120885307ae01cc1088b9907b9) (q (ReplayFast.packedGroup 6 0x128c66841a988822d12050c0a10d2606a226fcd8f1d7e3a6c6ff83170df617b47a4954287b30f646ae41a98352041c21cd4ad17990f661ec8fc4820b003c60140a1814206a4083810507c352b4601410586da26c4a56810487b70bac60a431985de0ba467441d7801e50ea0d4c0a106da075c0d4831887b33f041ff8fbe878339546bd8e370872499218cc6890453003ca5041a983ae1a4c050836d03ae0f6c344800f0632137c29382290a4a14540d485ef045e0b9c58a83e11c3908a6050836d03ae0f6c344800f0632137c29382e70a42155428486eb0ab619941ec88fb140e281478086b5039a1c541cb8f1b045208ac1e087c510021ed42984527996e167c5ac41a98352396228fcbf90b3a2f5a0d4c1a91bd914565fc8bd717da2e7c6058b8b181e561424886f90ac906a67da81a91fa5137e26f8c2c83af075c28a94a08a1b3a9c75c8c711a1e363c75f8e9b1bfe14d4286451583ae0f6c33080a106da142410b450d845e149a284c5550a7a156c1838dcb263a170ca2d914f02c23f64a65891c83af02841b681d71362003c346819283af02841b6800f0d1a02841b6800f07b603fc2aa86eb04ee156c18383352c3a01346e584370486170c343802103ad137e6738d6919f22dd40d48d528947333c6658c2d18b601643cc43db866a090411d80a106da1a5c345800f0a42220410b41a982e25c3a06fc59d17f10286050833281af0ba4a5d40a18b6202841ba8005066a52b406b8691136e1a24349923701be0fc426f84a30b7a11fa06fd4ad06ea001434889b7246e037c5209347008a1434038845d0a3e11f206fd2cf295a16c41ba800503521a2434889fd04560f6c06f85950e2a1c4c1e784fd117d0f6e4db9237259e27f411580050da65b6436a847f281e0f6c1d78183117e037e06f8bd70b4e2f920d4c5b90a3617942dd81ff079e0e0438c40d78b6202841ba8335295a08ac00283bd0c4227f44db8661028a14248d5914701ae1a3460180df9362037a06bc101259e48dc86e8a4125ca00eca079213029a06a40cb80d68a1316e428485d90d3a060c28a8e3511491426284867b27c914262dc8509075e1c5a310c5b101420dd419a94ad11d6257c34b80050b7240542c7861d0c421a2c1f885d90306009c26f96ab2a1a12022d8c0870022021405a80bf06e623f4100807106ea3fc48668862814316c431580a08cb708ac1494631996e37547d88e3d1aa63ed41258273249918ae34980fe8acb17d41b140a18b620ccc1ba83bd066a1e5c115862b13fa19840a281890c621a341e58565014207ae72d8fb7182207ac10ac17122b5028605082152b0a19262cd86488c9b0ba458a46499c5a36f47b98f510a4e3db21e5c9b10795191e6069187180d18c62d880fe8c5716c4314c69701fd028653b8b3715a62aec58f80a11555176606580cd075e25e210acf5d196e37547d88f8517f2092c09782148b630ccc1ba8005297a16c22e3cbf1115916c61998375000a16c419a822b05260ccc1ba8005066a08ec120841f113d0d6e51c927106b516f605e93fe852750ec149942e8b6f0f3c99687168b63286ca5e88fb0b86171439683ad0e2a191c4c44585844e13320e1d4532022070c41c42db9fa2359416d8eb91c9e25ec6f2404b80c2012cad74435a01610d20ccc57f0332166c6ea8e3d0b0a3a9a271ce7d09c62c0a2d7c7151e3619122c9c1a7038110d62dc95a30b2506be18c8bc1035e111421a89c50e0516b67d88e3d1aa63ed417587988b0b354c4e28fb48aff38b46de8e8d1a7a3de4123897a8af716847e345739c5a15cc74644f99d1a13e45874577973e167c71e45259d72393c7e58f6d1bca14947e793cb0df60c5c8ae45739a7a3db47bc8a6d1eed14c62988573298a30222b9c531298a393c6f297131f55028618b817101410d861b08d0e87b3131c2bf83d8826b021c04280b5017e234410081348ac7252c360455d981616ac7a143d98d5a0f6447845319caa302c7d897131bd1149e18b867085b70b6c7e745259bca3f3c72792211ac9075e35d81d68a43295446889751256277c4b78a28812321d4431809110f1145e9288d948a27007429184570819140e2a2935e89f741b487d907289f336f47a88e2d128a3d9a24fc5b92bee1bbc24f44efa142400a1b0cce706c23572271cf391c3a36bc4a28f2286b7051c38c80cb06b510f621e8f908853514421444c7a62a4e7438a44b587760e6a256cad3167a2aac55d8ae3138a2cea19fc33f1d71127e5bc9014893b49b427e871a88cf396c59e8ec51bde3e644a28fc681c70a1c9a880e288a74d444ff8714889f09dc34341c5a4da4e540e2871888872dd42cf8d52867f0cfc7df443188425292216c5450ad210a69e98716882f16c43b64415830e070c0e2871688073bc40d243e98b9e599a1ecd4450e250c06180862a800f437c8618fe921b2435400390b487af040c88c400387da000a1e9d3d5019a5bea1e8c701107a2004a8394c51e82169c7b743cb879604b21e6c483074507460ec81d087971c04a83883d100253147d6859b1edd0b96a04859b216508463838211049238bc14fc5130b52166c5fb4249879616a42cf8d3082eb05d412441a78d6e023c78d8714820b1c0441e883b0f561fb43da8579001e19acb4d8ba9148604147674193834e50e2025c04b0591041691296970326) (ReplayFast.packedGroup 6 0x4b405084d5003504b600d80a10d3602ac29d8a230e4d02ae28f85ab03bd028600d869b014202ac5e640a1803602840ac800503fe441c769812c83ff006c34d80ab01fd0566347800e8157006c0508699295a1a3c34d80ab170650bca74962d0dee4c2418b883d1076200425840ab8d361a3c0078005119252b43b8843d00f62284453886306d622f2027c8d910d60dac476401b814202ac002848d02b2013c00d8c030036080c055848d009e02840ff830718ee290c200969b0cee1bdc984962b062e20ec7bd90e71a650c1e00285f705eb108c1248ef907ed092621186511dc907fe02787ed00370284055848d000a3b4c096801b009e085a096c5b92d5607fc2f9401b814202ac246801b0406013c183832b0e2a0e5c1f58b7d025a0924b268191062e552cb158f0b025e0bd2195c04f0d3e0a7e1f58b7d04920a7c37b80d6860f013c31442038156013c050810504050bb6b378281865e0d4a13cc2872a1e3442122c6b70bfe136a082c6b70e2a023c2ff848d000a402c44a85b9035e00a422383d50c9502ae02780a101561a240828a4f0d12003c2dc821683f719549d241eb84e649da055c0ab009e09e20d7c5ff255a038c140944b004a152a055c04f0142041c0558125801e085a055c68b0155013e050804f149e4e4c357941f0396049400283ad0caa1ac2092c0a1009e293c9c981cb0776033c78d86af0876155432286551241013ea56804e80e732fc6228c5b195a2514638404f80e6013ca504073814214940508125098e402c0278f13082a091403981af060e4c742aa855b1b961bac8a781fb03d61c542d78f1b0cd211b432541eb8d3e1afc0688a5914aa24ac4ce9001148906be2638f13082a091418683750ee206bca5e866903d64a5c17682e919f10bb60f5929705de0d02039c0a1201617dc03987130e2a16bc78d86510c96419c22a407381423c4c8058125009e1a7c35f80730d2e0c1c2ad931d229e07ec29080d080e7013c09284c71e2610541228073095a0bb45c58ce70656363a176c07305da15da1a0cd0f1d860ba44e642ed9766110c1cc94952bc25632122c30d185a333c62d8b5900b232dc13981712399049634480a10826159435b868b1f5e17fc0924159a7261abc32a83af1a25013e050855d09d2003c002848d083e013ca5681590d3e1c4c38a8397075e1754225824505da1bd46e085a516fd0bb617685c6848b1bdc0ac869f0b8e1c0441e883b10021eacb1683170682091432585eb0dda4f7c30741598b8e05641768dc10b3256c2176c961275a53a20acc6f70b8e1c0441e962d0dee05642cc85a529d24eb45b44159902e1bdca7485ef275a3e0c860857d1a91013e050855d09d2013c34f8715072e16ec17686f7062e1c0441e87b506fa165413981588b2b32ec2d28b54809f02842ae82ed01421574274800f000a123420f85950dee1c0441e88170b7652b4a74804f0bde19cc2cc82731841165665c85a516a5107e328841f0c025672274c0a10aba17fc35b8faf0d161654092c0050e261c541d781250baa136e22584e909b6192a092c125132d16f69848c3c8b7731442d28b428b2b1a2405085658d6e17fc0d3864b0b261a2c334844708da112ca5292ad01c60864688455d8826003c292c005091a10f6351860288271a2c20986890155104e35b8faf0e2a402c0028ed30bb502ae04785c50d6e4f9438a85ff0b5e069c1dd86690c960b5422380aa8143028434a8413087a028426ac69b2135104e26a843d0826028434d89db134626ec5298509a6124c4cb0d44d581421a6c4ec843d81421a5426a80a1087a1a6ca1d443d814210f4050869b0d32198426a85250a1215745c585ab1b5d142605086990a12078a2aec3750aa64974125855c8aa709743cb95d68a4b325c2ce94ad196d13560508413001e10f647e88dd000910e640d85e888271a3c05042df83aa1eca10ac5991ae5064e71d8e3326a62b2a094c3752591028605086ef064604a40c9848d042a0b7c79b87ed000a1a4c2ca8661079712fc1f884bb08f90b7e10a819301420b7c5e6848d000a3714a524125a7d6049216fc41301fd08560c9848d000a04a405086ef129a0c845de8f9d05be1cec3468693051a19841e586312b0a0c8c0c481450cc207ac10a8321051a00142e085ef087a13546738d690df614921e5c12903260b7c3468005091a028419086ef1f3a2ef41e541938142064c21c85530dde08a424b96a1104604122a9c0a1177a10e40078413042d10e6346819385be075c16f843905be1a240c9943a85bf104c16f80a08827208405042df977a03fa094c6970aa62f34050832305be0014190848d082604a22a9c0a106460b7c002848d177a1bbc19084130aa618a216fc69705be1a2c0eb42df81420c8c5de82df0d16003c290885320ce159216fc69101421a2c5de856506421bbc345800f0a423e7416f86670e41137e75c8c7109be3a322d8c69317991596007909a8a632a8c6ab8d4119ba37e46784215842a2cc2293c5990b46322a13ccbcd04f2300a292cce71ad233e4860880d2c351356ac2822f0c9110f626a8c2d18b609cc8be43cb879609241f5822f02590fae1f5859f0b52326a10acc091f56393c21e82148a2b0ba435086c9104e20a440b8803194a586c6bd42d984be2fbc16c40a181420cca26fc4df1a1d064e4d881928947))))) (q (q (q (ReplayFast.packedGroup 6 0x312a082d4bd000903b603a801b03ce017a04ec0750036017c34b8005013a063ca44409d80ea006c02f868d0d2e1a4c34d8005031e027435280958d361a5c00293751c06106404a855900c2130c105819f079e16dc35e8714813b0274a2086a4813b1bdc0768707107a20ec40b87ab0fde059c0828599013a3ea20c7c1f7115502766a58fa5194a3e9a02fc075000a017c1a0809d10264e4c3578655075e1ac2050c1ef06da4f841ee81a500920aba04ec09d003601d4050805f1e4a00149ba953b031e237434e418f8d6e023c38a8245239503b62de8cb9151a20ec3f780ec82cf0414098c31702610546aaa874f28ad04c67c38fb924562c82082c1931c7d017e04e805f1e4903b66589353194d017e04e80a100ea006c02f869507160254030939501af565cad78049024102564fe89d080bf4dd44d888c911fa017c34788db07fa1c0441e88011f99017e4d880950e0220f441d88010f561fbc07680d700be14c46728d5115524d4c6a240d799ee3934aa18e52812b26c4380883d107620043d587ef01ae03b402f8531012a168c6908d1f26a62a7202fc9b1097202541259543062e0d1402f87f5025e3e1a076c5271181035e4d8870110761fbc41e880101ae04c40768105042904c667885a319d5041607695bd0326550c70b40ed9c7e08bc8b540d7985e314204ec0a100ea001400d848f04ae04a404e83411da6402c41885c510e2041434e86af0caa215204ec01b00ea04a404e80d70d2a141206bc01b00ea0284094809d01ae00142478257136207dc07690890a360e2c34488310b86237c1cb8701107a20ec40087ab026205442cd816708d63734b1a8da282cf0c5caaa8343163204bc7bf41518f6a20040b3815119b1059e0b3846b236e36d20b3c3172aaa0d0c12a837c8263029c2cd8cb3191658d465840ed803601d4094809d0a09035e247825713621414344839d0e0220f440080d71b7246dc20540d79896166c627409d80ea006c24781f7000a1b0c06b868f0bb2069404e82b327b60eb40ed40d781421b0c33080750036123c12b812901ae099c07689b1261220f4400813102a2287c6938d251a4217b429941519a6a34c469b896b072104c617295431cc903b64d8818f0e0220f41728e650bda04c4860854f014d035e6b7968701ae33ac2d38cec81af123c12b89b103ee0ba406b95c70d3e13d441893e324e2170c2e2969528525abc12f80d101da495c8c291fb107e092c0a88acc8253232442440a180ea001400d80a10d3217dc32884231fb6123412486f10fe604a479241598e26566c38a8643039631f2094c6f11fb605643b0854a8143006c0508fdb1e49029e643859d1935028e6768e0d1c5656f471140a180ea23f400d81590d161a6434889b101420b941338505014614241aa40a3ad0e26a46438ca1183a30dc64d8c990bea124429a836281430934424407581421a5405086930146003ca69801b01421a4c03a81c701c9028e34480a1803601d4050816702ea028c09480a71f4504a6051801b00ea04a40b3817501423e8ca9d9375297a286479b8669066a27f403080a5282a0e84aa8417583e206940cf8b7906460cd415a89fc8253028400d80750146059c0b481291d4e1664758412982523e8a0b4c661003607c4b8588ab034a007426584c9141a1794a6b86aa82531984a9d9375297a286479b80a70d1a22d400e8459066a08ac3cb8129094616b41e0859907b1059e34b80a38142534c00d807503e254f4b8581a5033e039405182b510ee009c4bb41299cb637bc66881671faa35b4ac6937b2aa90286007868d001e006c05085ff0d6e069c325931f113a492416a86d707750286050801b1e4a52149ba89b10e0220f442387b50f9655b41f180948143003c00d80750d1a5c2c34780e480eb01d400d800f06ea02840948693134104a634a82f28143006c03a80a10252008c34d800f0331056e4f494708253006c050802300ea003c4d0402386ea0bcc701953b046251e401192eb02d10286092801b00ea003c1ba82310d32066203ac68900ea0dd409485ff0d6e069c0ef864b1f5e114444240758d12243c1ba80a10bfe1adc0d381c11f5e192c03a84470896008c0d7412d80e6119c1ba830d039e0d82050c90f01421a3479241298d160496330812881430dd4346868b0d1e4154330830d02ea143423b92968037006c0508125025a583c409868306da02e451641258142006cb0781250a8217249bf8a4f0e2e056c34983af0d22586437396b282b7006c096d5d3024b02840928813024a006c096832a824b04b409286890143006c05080050406113414f815b28821d143f64341875a56ca101c0a1003623f40dd800502b651043f690bf04050cae0dd87ec860f48dc19a415b825a006c050815b000a11345e6829f8b7e06ec1b9857482b7006c05088fd02b606ee002883528a616fc16e83af10363b842f3889303761bca101c5410b9258f438b82dd0d820d1c2758b0683ff326c2d08cae82b3514c1d7883505ba00142df881b1dc2179c4288893037615c2050c0a1003605649ba8c0283bf17fc35b81a72601070e1748d0e82b35c2c00d40a182b2006cae980a100364dd43f6412da6ea006a050c0a100364dd40e182168143006c41a869f03864dd414f401b8142006c0968c0280e701cc549412da95a006c05094a08037) (ReplayFast.packedGroup 6 0x5d49f5807480f727f44f481a500da0e84a0a809f08962f7c068407580f6003c2bf82db0af616846ae8fc50c9a391a036c9fd13d206941d09415013e1d9c325403180e6003c00d80230d260c3401f802d2a76003419a86ef093e3cdc2a88697006219a404e807a806354ec207887b014a01b4306402d80461a6c006801b004600fc03a802d000a103c1a0848d01021bbc376832f10f623bc4f48cdb03e600c400040818d2e27f4002840f06820ccc04083e9266e094c082886d11a6121a040c34101021af40808717114a0f3c8174105881e0fa499b8253267a21b4469847e805b006c01f800d00ea12340028023081e0d0401641018b9e16249aa80d081db46ac97892f5087e4bf2040c7130e2a17342c49355130500b600283350dde21ec1f489e9014a107443681f3099a1254068400d80461a6c011801b001a00b40f7836d27c21a5c0ad402d807e003403980230d2600b4115806502d252b40078151094615cc26f85a107b1019634b8022805b01cc007801b007e54ec0118693066a127c79b869709be15fc0a885a107b232fa006c0730036008c349803f00ea0d6c00696770f2e1a4c34b86612dd226dc002845f095215e48a383cb251e49bc8d592f50116084c080806528b64bc40768081005a1624a184081a6aa068c264924680cb4bf438996d9087e4bc201ed33728d1003600d803f00461a4c039807506b61a4c34b8661095215e40c68337066a0c841a488c32dd249bc94792450102084c05085cd001a4bd4261858b034500368a3803d2356040407692f108ba50b400b83df25ca1c7400687530fc604741bd80652e064be2076c3e729f21362050c6ef0e26163c8ec871680eb01cc0118693007e003c083812c80e71a34011c073007e006c01180a102ad01ce00d8023014201cc0b380750262006c01180a1007e07c424f94cd034901d600d802301421a3c039c07500e6003c0b38f18813b003c955928f048e15ec17781c280f70c346678c2d18b601640f54073803600fc01180750d12059c345807b0b2619a40d385ff03c254ec03981492ade013c3258473061a26941a982ed0de20274051ccdb2b2d02762c4871280f7198418689a5255601ec3cb926f2592099482d8161142901ee19a8337248a0d24130926e80eb006c011803f03e2127cb5581a5221e0cd2039c17d2ddd013e35d86b901a1008e01f801b00e61a3c04e80a3003600fc039868f053a008c00280ed1e32006c01f80730d1e0a7401181250682051403a8021002202d4b50807b04b201c4377804f2cde0ac4198407580e61a3c051801b007e0a74011800501da01d409283410d2a064c35e82fd0e0e20f4421872b038e26944f5869f000a1b2436382e1020a13d410f88410ff60adca148484838f205c34f829d000a03b4317900d134a06bc4f586c905c20d4ca1482b704da1c14abf81e8835f08e411e832f07ed03b6a9d80ec80470494051801b00e61a3c34a80230263003c78c41258146006c01f80730d1e0a7403a86950cc2049400288fd01da04c40c9c7130e2a173417e8899079e5812098c0050d2a2fbc4d2810525560c0c3039481139d0416937826104ca4b24922905b056a503c0d240ed91b6108420885370055028e039868f007e006c88380a3062610d47698004814700fc88385b900e61a3c00d80a3000a07dc418851d0a161c8a051c01b007e127ca3c40758d3201ce01f801b00ea01cc2e4808f013901ce03a803f003603b40518167020e04141ba800f09f20cfc271836100e6102411792b5246a26dc91b4105800a12344d783410d3a256435786552a562152051c03f00ea1adc9f294ad1e3200fc03a86b727ca006c07694ad1f5e1a2408283410e2a23cc1cb80a31b2e4c2441e87b506fe05bc4cf40a3ad0e028c2d0854c820b1adc2ff8375061a069c2c9864b0cd211ccb3789a481db006c01f8fdb01da041c78c40ed80ea1a2c2fb803f001e001424682f480eb03b401f8075295a3c62076c01b007e01d408280ed0d1202740b389a5032626c4380883b0f5620f440081310e0a0f4411781998b46168468e419393621c0441e8801073a063c8db8a1719d61024676418f878a38920b3d4ad007d03b6082801b007e01d4330869d0ff203b4a5691ab134a059c38289b10e0220f44d2883b0f56200409889b90b461684aa18d1c826326c429881312a8627b20b3cd6f01460f9409785a71c1d04c60988dd6820b006c03a8fdb0d161a444d28d97137207a428489ea813b1cfc2e4851680eb041c01fc03f00ea027408281671f45054662d815119f1059e00d809d03ce01d20a8ce5b1caa145472c4129822a0cd204ec09d007e534a076d4d92dde051204ec01b007e01d409489a0812b166c7b6405f891e07dc4188ed30a3a146c285872313064f6c38c86bb061d00fe03a801b00be1a5c34d803f03de0db40ad93e0807f01d400d805f000a00fc0c78f27020a01d201fc09d00ea006c02f868d0d2e1a6c0768151012a00fc5509187045e283a01fc6f70e0220f40b38aa10bde430440b81ff0afa00fa0a8c0ed013a01d402f86970d1a1a6c082819303321bdc383883d108620ec40088050f5605440d78aa10bde46dc6a690c0835f34dcafd8f6e8333064c383840b107a08bc4009187298a39420c9c6f70e0220f43da881702ce0c5c01f8f2d03fe16041c141679166)) (q (ReplayFast.packedGroup 6 0x2492007c00b0f22596a006c6f12a4e114a005c00d202e0c7c005800f00360ccc19a806707260e340bd83b3005e0d6411c88890a860fd40298081284a5814156402f801a0c7c033838d0766002c007801b066601ac9ba958f2c7e405c0d08605016e00bc37581ab0d124ab406888870cc252cc183956f034a15ac0af80e9013d00be0069017063e002c007801b066601ac0d080b70c0a019c1c683b3072605ec48383351c160ddc378933700e6094c09588d3012a0124a128689061a1984017406fa966148a033c00b001e006c006831f066601ac19a963f202e08640dc806706b2527c13f82a30552222401389010a860fd41f680530ade50940af85d100be1b0405082ff0745019e007800d0016006c18f833300d606e419a8219202e019c0d086eb0a86151405b88bb11a6484402280950ad25094037409582ca07b444382ad2c1e582ca9280e480df06741c4871680d7514c8a9954080cf0c7c19990170de227fc41a81b9034217e4908805f03da0ab4b06405f833a0e2438a401b80160034007831f2c7e405c9b8948b06ea00140dd8f5326920ea48e493cf296608640bd87150ba20ab446985071032555caad951f2daa159c23f400f80160034007801b0b9247247668359291608e418f9017045a18f4015401b801a017c033801b04521a3c007405f801a003c13f801b00be241c114405f801e00349b8831f293e09fc0058375000a4d241d491b92cea061498694130a05003e006805f012a241c055800f00360f8202fc00d012a241c18f806b071a0ecc85b83930016405c01f91e5261a522c4c281290a1e185430c80fd030a009c8f2805f2e0201bc15640fd9382271c2b840ab801a0c7c035838d07660e4c04a89070016405c1bb8605015615040c090bf02e61bc403985f926e2522c12992cf26fe17242a0830d0cc215c4a12802e81570c7c80b80b7007d01ae006806b2c7602aca4c948a81571a24035409d8ace192a035c00b001a0c7c04e838900d615042e485970de21a14752406b801a0254483801b045202740558711043e002c006831f202e02dc03585ff260101ae006831f001618141429017013a0ecc05582ad012a241c00d948b016e27f412188d300d60394330848709063f642b6816481cb199c04f40b78bf204a2055c09d001a02ac9a5948a8157087c005800d063e405c14280ab0bfe1adc11b8985260102ae006831f00161814142809d012a405c05586eb0a8a22ec4c2948b0cc2234c022809f090e120c224951d076a03e40b2409f803a027c80140ab801a405c18f800b012a4dc404e860507121bc42b8856f0bf204e4a12815f0cc204aca45804d013e117c09d409fa8c612ca04ec85f00190256006809500ce3b3204ac00d063e4dc41ba9349075202dc8e44081864e15ba02fd30d23ca15c200dc00b04420032005c00d063e002c7a983a9003658fc7c4805f10b20a9c9ed405f801a0c7c005801b0752017c0d082630e29017e006831f0016006c1d4963f1ea6001480b805f27b6170c165872c8037003418f800b1ea6006c15580808037003400583a91e19002e006831f202e006c005833502fe0e4c10d8cdb07ee0efc8eb93f70d0a52cc1fc400b8016027c0078c03295a006a005c00d202e002c040823d003608e41df831f0b724a042c782ab0056126c04a400b813e003c00d800d013a002c6019333202e16e438b83b3044e1782050c6d301fa0e0204fc68f0d1a027604e800b17990276083801a8017006c00593eb0101002e34b868b03ae1a2c040823f0482003480b801b063e4d340c0885304761ff447585b90d22163c24d800b012b0e346e483b480174d2c005402d88de00b47624081a9160032016c46f0385008e79f8fab09223f3a00dc01b0d36006c3478023001e534a00dc023001a006c0da800d0046006c01680438d1a0682016c023001a4dc41ba831f003658fc016833513fa05240d089b71c16010c2a5830700e650c4022804e80e717fc35b81c1267a192a027c661148201ca021c9fd063e58fc80b8081086e04ac02780430349013e0f6804f089e1552040c04d0ab5008e006801b005a008c3a8868d001e3eac006869b0ea21a34007937106ea242404a4023801a006c18f833500460ad43e881f10349008e0068023003500b634b800d202e0c7c77c95b7110200b4792407585363c74ac6402d801a006c18f8335047e008e9b880e506e9006e011801b0d3600b2032c6bd115d00b6006948b00ca00fc10c868d0059008e00d869300361a6c0114073803a11640b5840d01ea5042011c00d2916008c01f8661136e10dc0268045148205aa011c6970037006c011800d291601cc3489393007e1a249a54073801a382c18f806513fa26dc01f8219086e00b40e080730cd100b618f802d292101ce2ff86f11cd6152a032c00d063e17dc11d86f10d16524419d930c8047008c00dc68f003500b619d89108047008c345801a80470034a458023202e00b201fc31f072642dc488402d845603fc016829280631aac240801c805b156c2458a072c39008e766800c8037003c055400d803600fc0118693001a172485f802d00624dcc03280a08063006c01f8157001900b601f8499001b006c011803f001a00b4032869b00610196a9d800526e607bc20789e910f500c6039801b007e00b40118693001e00c4115967700ca) (q (ReplayFast.packedGroup 6 0x3c035800b00a601f43f6405380ce001c007804113fa01ac005879112b6060c808805280cf002c18e8041001e001c345806b0f22564c2a086970422019a035c00b063a219429c806b2861023e04e966a811317fc35b930080e700ac0398432810b5944216835e81031e44040400f80161e44007800700fa1fb4040c95b0b7e5bea03ec5c9018a27dc9c4406780160c7429085fb00e6220a007c00f0016019c0034073ae0a04f40c383b906bd019e18e8335293e14e451883ed0d1e00f2007c00700160c74524800f043a019c121806b809a28c2033c0070a72002c18e8a490f22020202dc637130d014e1088216808f17fc04786f0805f038c14640238112021405a80c12d9100360358a40800f002c0069523000e1a6c0038693000e01cc006800b0f220c741868023008e014c03e84970a92003c017805b016e021ca3d84fd03060ee438d835f0c820154b7384830161016e007802300161e440398007008e1bac0298067040a1c7c02480af0152025405c805b21d902de10280b6805f01cc03e85490046002c3c88047040a0c7401780af117e51ec27e818307721c6c31b835e815f003c011800b0f2201cc02386eb040a1c7c02480a90172016c87685a506a100be007802300161e440398007008e014c0338c0300161e44115809500e61bac003868d040a02bc876805b03920ee4017871a815f19a4115800b0f2211cc02a864b005f1a7c017864708022ea4adc8676812b07e41a8407d80161e4403980070046011c029813b00cf0c34375853d0ab652f421396a50cd2554404a92ab20b6505483d404780161e440118205000e011c029866124263f9c34687df0bde003c115810a80a71a5c003404780161e440118205061a001c039800d063a14ec29f855b297a062421296a50cca2f9c00e80b707de1632011c00700e6002c18e810700461a3434b804705060cd44db811c808f01cc003800b020e256c3c896fb0b861bac011892f0d2e016c20a831d0ab652f4b52801d0cd23d5c2c681b70bbe011c1134023820e001c03980230d2e04ea011c00b0f22256c00396fb0b860c74af6855b297a23542138665003a01dc39b400780ce2f34005879100ce081418e802300e6001c19a8239047a1bac29d853f13560624042805280cf002c18e802300e6001c3758791020e256c20a805b01fe0cd411c823d0a7e26ac04280b50ab608045fe80468047008c03380af1799019e003807d004601cc375853b00ce0404462961d0ab5019e005800700fa4e4c1dc86af149e27c401187910ab6003c9c4961d00ce07ea058c9fb01f902be0398107027501f60068073000e023c34e80238046002c3c8820500e61bac00792cf048201f4475808700a501f60118f2500e61b94058853b0a7e062429e800b0f22008c10286eb023e214c029c0b5017e01c402d8047917e43b443140238faa001c348900b00e6002c3c8853d0a7e286c0118853016a0bc2011c0530016041c348800d0f220c34337400780e6002c18e8007293e0cd40118bcd047208f4005831d0a7a14fc40782d7267202d434a823d00160c7433080af0a52491c7d04023800e041c07f800b00e61bac4ad805b063a0cd411c823d293e4e241488791067214f429f880f2672156c34a82b5016a030415880470cc20804803807d0b0621aa003c007179a008c00380730a76196c020409f808a027a05bd2ab228e4a3c8ee921321ba22fc06c829503a22d7a020c11f0015008e00380730dd6002c18e8023132e2f32011c023000e3c92011c00b0f22001c039853d0a7e008c00788b910a5008e039853f0a7a1a2c372800b063a0cd411d8853267202fc06088cc800f01cc005831d020e001c09881390669001e005810700e604a49399673063a57b44f8800d0dd6256c02d812d0f2214fc02996fb0ab60ff4098800f04565484b0e967106be2814297851b008e0e5c38881cd000e010401180b701be024c2ce8d52804733140119266808311144b980410e0220f440086131cea024c5d541318d2204a60838073025204c409dc00f027326dc4a4412d92b6041c3758791063a09dc34386bb2df604b419a41318252002c03986eb12b6016c00687912df6161c34e831d0d0e231435d812d8e222802094c10711aa03fa080c6af0caa0562047c08f0b0e227205bcd2d1e863d1c64b8e7d07fe3872001c955000501ce039869b016d01ce0058073016e040418e86f10bfe52d4a6d800f023a15544fe824300220114026869300160c74a6d86f101fa04a424384832dbe18ec09283b90e365b4c1af41298de218ccaa7933d08fe1fb409283b90b9e1c6a092c14310da0edc1af411d820e256c497900b0d36129c1218011009201342c24101816e01cc00793370d360402085d607180504064db8243008a0134349804e81fb0074334861a81d31954491801c816f02dc2aa8bcc81cb01dc19e40b7820e155407f40af80160c74330809f09060392055c5a9167d02861f68306813f27ec035c071017a03d40354095840a44bc90940818aae1864b2d407380160c743788617001d01aeaf6847c80cf59fc3af88570bd1014e05787550bd1011e023932b248500be5aa8b59230e2d4a006c00d00160c741558334801b002c18e800d0f520ec4a99810b06be0a9400dc5ff176e1462006c9cb00160c7400686eb001e0864a8793510196) (ReplayFast.packedGroup 6 0x6e7ed896880330b3c02e400fa98a2f42006c2ef07b5002e23a85e0800f1bfc001c00b063a001c5088003001e003480b83b12a66548c0bd801906b209f444883a109ee0fd41f687ad0d32006c02a811e80370ec417c83cc80330ec492481a0801b003c0058007142200343c8942a801b00ac34d800d0036000c005831d12020b8c003802b001e28449c4965b0bf600642a0967d0e7e17242e588e3296a094c3a4932f13d20d34104871b01f200c200cc061010a01241dc813f0081003600582e3000e2844b2d800d285254340d2400d8016001c508802b0d260c74006804f001e0b8cb2d800312721e7c02f89b7008a4e2400c834b13965054b73805b0e36011c66d80a513d24b641c284cc8033002c0038a1100561a4c18e800d009e003c171965b000624e43cf805f136e0114186833906be0e5c1dc83b72ace049400c81050b12094401695d508fd0066a87818d00f6019400c90dd20b6451c947926f255600dc1328786805b0ff4115830d0c4a063439e806d09e6073400c8073005a4a8494e90c3206a12bc95240738e0e20f4400861312e63972022d3af0161003600582e3000e003c508831d2cb624e400689fd00c2021402483b9008350541af402b801e002c0038a11008200ac00f80bf2a6a50ac0a187d680570104015800b05c6000c0038a112712596c0d7823d074217fc14e4041800e54ec022802b008208e411e88808057003c001800b000e284418e8791005650ac027807d00be01cc4f893930772047c4db9237136e50aca9580d10d5e293c0518a1d0b1250c4504936501f203a4370407d80160c74b3e873f0b9219fc38d893f265d01ce005800714220c74015800f0082000c3c8942b00be028c0bc807d1412082405d950f00e501f6005800714220104015831d0006003c3c8942b00be10dc039c0470d39017e18e959311d60cd2027c3351fb64faa00dc00b0f22000c508831d0026151400d965a8063553ca368030808b003c792402b8016003c18e80071e4a0cd47ed8088801f000c0058a11125e003c80b83b108360b8c38a86b70fa20c92007c00f000e000c805800b125e256ca9d8870801f0034001900b001624bc4ad8007001e01044fe802b010e4e5411383128057336c9ac824300420342007c11f00fa26dc4fe80730d3a293c96d85b90a9625dc66d9430801b000c003800b063a56dc2fb86990d2e1d84020823b001d000e005800714220c74020800d0006405c1d895230f520b8ca97841b06ae1ccc0d0400380061a6c027800b0f22001c0018693008a1984006804114220c744db89fd007a00ac02f8541010a032c06683b90ba624f202fc54b00be032c06683b90b9e24f202fc54b0af2559c0a1858904a212a44f98713076e1b04b6c80bd09ca03b42019247046500ae4fe93eb00c20124a0a805f01960334015405fad22559a027c0030d26003413a80410016011418e800d00061a6c4fe800712b654ec3498a11028627cc1db894e808b1a5c001402b87721b041af849d2365000e0208003008a00ac34a89fc805701140058791000e010400680030056284418e8695014602044db81792a564fac01e8307143a16242a087132bda1b341e640458d22000a015c31d12b61a5434889b713fa00f4a9d80a30102162443f40038082017c11c823d00161e4402780450cc200340038a11285600ac14e935b011e000a015c0070016284402787912856010402f8239047a0114330831d0056234c1fa8a25012a1cfc04f83cc812b001c0058a11009e1e44a15805f008208e418e88d3047a00ac1fa80450cc20184a1483cc810b4e54ab3405f808a003434e404f808a0034020800b000e0c7434e823d04720ad4a9d81a3009e25dc01381130079013e51183f6808b010411d823f000e002c18e95b70c2e1d84007c0812a76003a006c0410016001c508831d001a405c1d895332c7e548c3d4827f050a0b8c478817b2a5e106c30288d30bf622443309211008a017ca59804e80bf548c1d8805f010a556a027d64104120254289400d8d121a34347804e800701040058a11063a10cc00180e5001a027c1ca408f808208e411e80072a762202027c0070016010403e87910d161984508831d136e27f4047953b27d6028c1838179143a013cb3e816d0256144c5048209012b03e4243408f800e0104345808993fa0206051806100920b2203ec68d0d1e1a2c4fe895b2a76028c4bb85b927ca1aec0ee407393fa4fac030897701ad01ae0cc8d230b4e34ca033cd5b0b4234ea02ccc230b423072016c02d00b1014e4d480a6808f1a34023401bab2650c2003c00b063a1fc4003400f8bfa0fda003c00b001e405c00395332a460ec418e948b0432014c1af952f05a6240400d8289047a22eca21802a80a754cc8f285c924d5003e029800f000e002c18e80672cfa1724199834f0c7d019e03387ed00a6002c003831d1336514a029c0530d2a0104029823d001e001c005831d00d61134039967d0b9254d43684073800e003c035844d0016014c0208239047a08fc0338081063a240403980b5018601c434d8307012d01ae0058791000e003c0298041047208f411f808901020814115831d120219a4909807d228e3f9c3ef8073230e04d2033d375000d014e02080070016003c02992db149e1abc2e4808f0dd617dca18804d14621fb2029c041000e)))) (q (q (ReplayFast.packedGroup 6 0x1840d29645020e082485880bb04b20d4c0674019800a0dd4008865300420cd4191814506421bb4071948b00564cd431c86350032007401f80630e2a01142ee94ef06a6015470a835080c7138429191d30992069201fc6530d1a1a1c34781632cf60d4a00cc011005618d431c9335000a0dd43298021066a0c8c0a280e3291654ec312801d020e402c5bc871500c211540cf801901d6005c0578861014a0b0c0048353007e1a6c04e8055821a06cc654812f188100feacb82910ac2042402d92e710224b72015c00506ea00443298021066a1bb437780e32a7600ac00e91390a463e5c25d83fa8057001401083350646038ca45953b003a44e45bc80af033d008600283750e1201f419789fb000a0dd4008864f00420814015801d007e3bb4876403fa95a0014102864f13f64d9c2ad804d07da10bc2aa869b0d1a1bac29f9415086e132c262803f031200cc32580930d3e29bc5318a7514e6296c8008a5c80570014010820506ea0044327807d065e27ec9b3801d005643b40a281472b9e0404b90933d227100ae00282050c9e27ec1159367005626dc9d78351006644e405684f5225e3f9cab48055010900ae002864f13f64d9c11e943d0d3600aa019c635103a3d5a015c2050a4601b47f38314804300141ba80110c9e01f419789fb26ce00aca5685550ab63bb429e86eb009a008421784cb098a12fc254869b0bc217a41829571282a090c21b8bcb014600740e68ea101a6083401f8f5712420eec34f8063018600cc17d815504ca3fcc80480d92061018eb24803305f60afc02d82950162499c031904b2012026c7fe405ba25240c40a7917a805700141ba80110c9e01f419789fb26ce189400e8417020e402c7ab805b010e10541bb8e0b2bfe1ee4815802b030a034498682910d360404917954f011e44e438a88a321da535414781fd01920b04109866d27da25743c040c9a0624a24231928480b7402c7ab81070c9e00744fd9367000a016c4fe89b7275e152c89c954f286213d438a871300920e5c1c288bf21da035a02dc01d13f64d9c002823d0d3650f404790ed00b501d61738074811f066c9cd808e80fb00141ba87092916001419a86ef06460324102807d285201e4b5280bb017203cc09080fb030609e445f90b109ba2d9203ec0c9066a0c8c0a28011118a001410290ed00fa0d42064c105000a522c064900d01b5032619a88c50646051400283750022193ca459367019a037c18680ed072e03bc27a80af21da0322077d48b000a17a4ab8848881db0014186900b118a522cad992490e2e09e42e2869d044e17a442d83530361037e805800506ea041c327801d26ce1a6c347842b2b06037c1e985c5077602ec17840dfa01656cc38a87170c6a171489c87d301de034206dc7151e361c4a058c0b11825035e06f8a74819f025453c408f8fd644e2010c00512ca036c7509320803f033ca014011811e54ec04780bf202e001406083bb003e051400880770042097405a82010121033605a80bf040203041dd801f028a02468768090807b152c01e40ada40e482c2319012811f023c19780ed015a033434984ce819b023c19789fb01da02b4066801c812b308c60f8c13182e251460a408f918a02b40768095000a0dd4349842b01c603fc34a8693000a0334191831f0e121b640479138819b035c36c80cc812b03fca45811d023e50a403c813300ee5a9405d80b901e603d407880150026097c1438183012a42c40888b5b167e092c5b7411f81fe00141ba80ed015a1a4c384842b0db2096c89c411d8d2a03b2089d4d708b64284513410b8d021822082c0792da2250a081c69b0949039697180cb01c9040600982c681ff02b400e40fd944a1282076c0ad0cc603a6002870906e9039607b8310819b13bc06b408fa9ae116c22c808f0bc2033400b82c92acd035e5f3913881930d4c05bca7914fe589454840ad819200141ba870901ae187434b80050e12196434c830d05b2096c345948b016e148c05680e3a852588403c40ad86a644e40568a80816f0cd4191948b000a0c3416c825b020e029c4bb8061019e067ca148837039a44e41a98493016d035e064800506ea1c2420b861d01ad037e52e962514c5035e34c87090cb20b64002868b2916035c06f8079017602e425a40df840a0c34876835302a5035e083855b014e02ec750807921da0642064c00506ea1c2432c91de814f029c25a40c394f229fc0638a90816f320c62e80c7183102c660b8399182902be1c288fa815b31ec6198c5d09a6311a054ca7b14fe29f452d82df1515024e7eb809308ca3f7a053c0cd0b8a025a052c68f0d1a02b2051c4f10e99027e04f82e72701027e61282eb198502765488a7905d629fa04bc5630e25025627d8fdf08c2024e0ca91bd032a425487f408fa9ae0fc422c83f30b1d022675785a11d1501ce0398d330b522daa03ec5a503f10156305801d05de182c28091c10d9601542038827153e20048db868d00f9021654c8ad705d2101c8e04081a0e6040c14c912480fb2c2c2d08b2480f7101423489e280a356ac412805080e71684873406d8a46182c215805506024b7a032c0cf05ba1154325405f8f961efa02ec09312a1016e12792a914d1015657b830a808f31cc5384045844a230a020c31d162100de9c38002806352c4001402d8192000a015c911030d) (q (ReplayFast.packedGroup 6 0x95c04940d5920a033c068800304ae32ac6218c6f06e2024c54888fb13ce17142e18c59063e3ef40f2843881a30d9400140c9877a4d8c64a83390e121c341b880c90b3a32d2064ca91020e17240ab913f0e8a32f41028b57194611c408c907c813b027400e40c5a6ea1a5404982f2813b032400180cb18ea02748f480c501262c142d08c7a818b031434c8c18818b0274001933b188e1a4440f8c7f0122001462e89350d16320204ec61d013a0314066c70900050316001836501260cbc47080c481972f54194861f0e1103265a380d5168e041c2cf8c78818b04dc00e409d8e16000a02ac055013902fe953874f2aa901ce0018073206e37da039cc51077a00dc0038e47017e01cc9b38e4080e71894039802c817f031405f4073819235d47208c51017e092c1b78072819339043488e3f0e121a4c7098d750cbe314470389e30ffe1f0431693751c610316001802d0e1a4dd49c78092817f027c1b88ac9005a4dd47228df705de35d4718812f0296390412582d90ee245bc00c8011295a4f5a040cc1d01022a1205bd4572986480a04cc5e30113177c7814083abb2000a03fc5c90e2d01d61b2929680e7154c92d406b8d420bbc3a54067acea49c4ae7859080b3020c26884ab0fc9010e0038a9280771c4ca228714805b00b401d80cf00ea1a4c044402d805a016403382730076010c39882e7019a274a033c03b00ce01d4349806a805b00ec01680590522019c0d080750d260e9a01dc02d00b20a4403381a1019e01d401d836700e60bac04c86970c4e063a01dc0cf00ce01d402c803b018a1a5c3ec83ab1cb900ee0218067062e01d402c82eb07321cc41e1827304e209bc3e287c70f9220043cd87b50f161ebc39586972d2e02dc05f822f12a223a413596250c1e525401d80e109ae1b8c2f8807f0685019e3468074808701d402c8291005a00dc0218067019203346ed82eb0196035c70f827b01a1035e34b807481a31a346cc40cd8d2601d2064c037019e0332062c0cf031502369d8954280eb000c02c80cf040e26941738f2500ea08ac117870523d2365c06483c30f8a1ed434580d080eb01640678207134a0b9c792802d270e365c06483c300ea1f14136879b0f6a0a8404694a9018a5a5c0b781a281a3033c1038059052200b40d081e924420312067d0370005030648f9542817f3eec2d08f68816f32ec2d08ca0813331442d08c4a80e700b402c8291034238a42d08e4280d73dd42d08fc280cf35c42d08d7480b3000c386836f00060264b429387057602fc0338059005a01ac021807307321f0c3e2868d073e0bbcb8880b710021a5c69790cf0456021a04cc0c1017e1a6c04c40cd9b0216846c340cb986e168461d409993d62694347869903d21c142f7820705de032c6cb95750131032e4f589a5040e0bbc34c87050d1e07a42f783392aea183c11580c90f861f1c401961b010e26e2064c02d072e0e6444580c58a9a16843e640c380ca0822060cf250d36283a05fc6950d2601aa05bcd570b4234da039cced0b4233c2016cbcd005a1a5c33b402d98ee2f3434d8073045e16c476782e90d1a100458a90cf2d3655d40168ba8811f023cab4406f800601bc38440b1a4d24a941329052815b2acc55884ff1571020618d808107ad02a6905901308ca483a048c0910005026ea3985b5294502464de801d0122382418f809b0e1e17dc1b28093022a021a04dc70d1e0a320c1b28d9d05b2092c00e8699000a39a46418d19061a0b9c92a40918136367400e80910d323462048c0051cd2320c173971101223c1204dc01d06ca026c38540a5813e028e1b28092813f1c34001409b8c3a517204cc35d0c1d024e1b880008123207c00e4071813e3adc63482e91a0d018ea02931b0bc1010623c96a480674b5c04d814b06ca024404c8063006601c400984288067052c04c80930cba11cc6c98041012202e40a080250a8a1bc4019860881370d9496b865701260266a6091348127052c03c80770172004c0a08091a31a053489a408f9802074c04c8eae810f000c384948b00060cdc19a8371064610a4043808f0dde0dbc32b86530c9e000400e804112a603142b894e305ee18e40e285d30e2a0e5c00c807d041201e429590ed012227a4b5188b10602002402a80b681230bb45448a7d015205c452d408f86420c8c1b7837110f64ce405a80bf018254ec100807111360eec048408786461bbc0018371010e0e9400040878cae111c3fb404ba95a15542ad853f009502162b3882c8093012415a824280fb02ec05c83ba80df196400e406d85064cda031c145028e004c05c96e080ab01540318a9880cb06f40df401181960042031c2ef05ce2aa2030c06105de0ba467f40619a760b9c745405585d20b9c570404587ea282a01fc47f0bc213b4af640338cf21c5200cd4ef059e004605c8310800300141ba8011103e008400880192a7623142aa843b0ab652b4197853d0a7e0134081842f2dce10dc26284cb034a068c03094b3293617840fa80650146000200cc00506ea006419794ff0e1200141ba80110ca6006419789fb004254ec022801d006644e401f806e808b194c4fd8005003a00cc89c803f0a465c842648dcb070a069201fc0af034a282415a94e680570ac4186401981d2008419a832306421bbc071948b000a0064252869b0d1a259425f84cb0aa2) (ReplayFast.packedGroup 6 0x8148768021009601440088ab912362cd2028cb2b12362ad2008c04b002208ac001870900824e1c00a87710e1a0dbc10290ed0042005c23a83fd0cae004c907801f009f52f4016404b80061c34008832f07da0134115870900824e1c00a877106de08148768021002e11d41fe865705b25724009808f1fce00b4a5e801f0162414c8a193c901ba048c0cb90d8803f184c404878f0d5202b412580b70d8a09a2008c0030e1201049c380150ee21c341b7820521da008400b865705b20d4c0019387002a1c341b7948b0026007c00883c7295a00b2021c2ef2e2100e648089530c6a0214389403780061c341b793870026068425a403380064e1c38690ed066a0c8c214401780061c349c38001002b4dd4016401380061b0c04d809f06e20d9402580510106033432f86530002007416c960f23320814009912f0066013c90791e723f247b415e8015141a5a948549207096e1c9200ac0a928b20c52009c003019a027c1b2804b0136004ca4580368027000c04f8365019a194c16c804b06e2026c028820500260d4c001809f06ca0dc4066865f0002194c028804b01362834a4595d301a222fa009c003013e0dc404d8051040a0d94066865f0002583c32982d90106007402580130066284cb688a0d00ee01e4b5286892916005400b80d300fa574c068828b08ae492c85491e7237e00e48fa40338106000c066865f003a027c1b2837101361b7c01b90fd01520c7c02140138006027c1b28371019a194c041805101363f9c5d6801314be298c125805f0d2a019a009c003013e0dc404d805106ca033432982d90cbe0004025806f029a522cae9803701a20d4c506807700f21a2400a801301a601f41458429006645ec841916d0072455a037c003013e0d94066865305b2012c037911d04c24482037c003013e0d94066804b0136522c01b912c80cf019c52e8a9903aa2a8a033c1d1052e2d7a028c69100061c2434486950d26000c04f836506e2026c32f86d90d9a000407180c528ca3fdc1118713034201f402190970186067a025c09f0006012c19783ed26c60134aec8622809f1b64066404b80064d8c04f832f00060dc44fd804300de5b0c89c40438006027c1b283710002583c1fa936708ad00de36a8715059e00ea014c02900e6041c56380370b362b0a01bc0370126000a01bc02900e6041c5638037158652f42ce8ac0806f00a403981070b362b1a014c0290b4a2982014c029159e168c3468ac0805300dc0148acc806f000c01b881f159500de001804315a2168c560869b152e019c400882700964e3c01b404b8a021b2c1748020805300a42cc8ac680531894335800310f200a4562873f00fe17249d18397012e1a549b18a970dfa1c2c433865900422af40258aca805301ec027802910f201445608881012101462a385d7005a1ec401b869300a101ee2eb808d159601ec560802d0a7648b203dc07b006e10c4048c5a7158502362eb84bd0059013e02786970b462b02028c05115a1013e565804f152e1a6c34a8ac115a213fc35085a7125a2464561404f8522175c43c887b009e00b203acf010ab5019e8db802080c71c342df83650132178202fc2e7045e0302025c08d2b1900de01b8af10d16007201bc05f155e012c010806f01222f6c54d80032b8220a4401961b006e007202fc05f0097012c00e405f804201bc0488bdb15360ba4001801d00be2bbc3278369061a01d202fcbdb1536008403780912b8220bc3e58827102e000c6529581157e09b49c288cb15a9012e037809100061a8401bc81f15dd006e82991a5029e450a002c021270e00dc2d5804b000a006c5a48b4102ba2d3403380a306d5012e00581071691002eae488c52a76380ca56855b065e39ac46e85550e12018cacb804b086e27f4375865f001605dc260871109cd00de01b88e519220274ae48c8f0bda041c5a488c50ab608ac46e870914ae0ff43088c1b0cbe0c2462f8809000e073402f409d806e324404e800500362d240ae811301465afc6444037a06e4e3c386801b014605745a4402180422a2c0168599014900860108a85020e0322010c021006e2a344359375297a3cdc19a8a87066608ac0518a930dea5824a8240c98b362a22010c02115050296a568a88813700141b7865f0e15010e9b38002806f010c01b95c9014900de9ba8037150a169c2cd8a8301362a2201bd02d0086032c0a940218042168c5454021820e16745444007806e001c668802101274dd405181e28043008401640378042024c63780371886001c66880cf0192510401640cf8042001c6688093019e31bc65e8a9103b200dc6218771195604bc4a28c5901b21ee418f95c922c21c2410296410412438432b94b32bda03e4050847e81b3024c63780371886033c5488021197a32ac4a28c590f7204bc3b881d922c25904a5685d521c632d2067c00729623342049c007206e334201bc007270e3342010c00301b200c401b890504ae024c0108905019e00c412b809316ae447c9c788ab0a22171410085a901e2328c79b8419007d036608380d919690086010870c81af041c4bb40d5865a1f72068c7dd2775024e04f80cf120a03446218107196a000c12b8cab0a6a035c0f8809301aa4e3c384865d0e5e02bc6648cc30dd21d9418b95ff18b1035e0838cb501ae22ac06cc59d1929035e0688003120a))) (q (ReplayFast.packedGroup 6 0x25b4347806100a200dc73d400da68e217487640098026000c0088031013e1c2401180b5004e198c0838007065e006400780bb00120dbc1b2841500fa029ca298045002a0fb491b800d11ba0c3200ac47f2852503c45f400d8046000c04f836f06ca01f405d803b016a009c0028019000e0cbc11580310e12012c00983fd00820fb491b9649003a2374038867d0042184c40487a1063233dc6fe805d1c3500260028019013e001c1978003002200c4384804b06de0d9400980090082187c02683ed085e48dc32b84750aaa005cab8802b0a7e3a3c05a88d311ba086410d807d002a592400e8021173a00345c6402180b60b341bc9008803b0b3481a4015808600a2004c0110062041c2ad81910032027c003832f000600440188709020e008c05e80fd001e0024a1480eb21d9003eb6880f921d900260128397004602d40138011013e001c00180310e12156c002801904560dbc0838013004200548768035039a03dc5d18bcf079200243e2801d1002195c0074015a81e4d1c00a4027813e001c197800300621c241b295c90c2a04540004021804e0bbc010402797ee166c5f140258022027c00380030e120cbca2980a30cae006a010c7931749001600c8003002200c43848021000a43b4b6885e88033027c003832f00060044018870906de0d943b88429021e514c41a8025004e1bc4aa782350c2a042a002c0110062008401180b504ae00440188021004603e4003809f281e000c384832f020e028cae48657008a11fc00c94bd0009006603680188047027c001801100620d9401194530ec65502011c017000e000c0088031013e1c2430e832f06de0d9408380a30ee201b432b801900365b4428590ed00ca022410095ff122d006e2f4940f007d006602683ed0f4e0c1a00bc09f00060044018870906de4dd42ad80a3083211d40058304800f231400180110062027c384836f06ca004c19a86ef06420c8c18f80870852035ca7180a32b92006423d9429008200b402f8067005e008c05a80bb01e21d940038033003600a2003c007004200547738071002e102427d81a88047027c001801100621c2419a831f06ca0c8c06b86ef0852538c051801908f650a401185e88067005485888bf16e611045af40238006027c1b7803100ca068c100401b917e010a00cc003013e00440188709066a1bbc1b283230852538c051831f00960dbc00c80890a3a00cc01083530006027c384836f2906083c38a40198022000c018809f0e120cd4191831f01ae0d94043804b06de004c00d830d0032008c38a88f905a200cc3b28927004200a403480428037027c001801100621c2419a86ef06ca0c8c21494e30146117c18f80d7010e0c84025836f0bae004c027806b00a612a434d868d005e132c053847f0572282c1a983df000e008402b801b224244748a08ff309a20e1a02bc05b0116006c03780e71dce045c08d807320523ff482390512012015c02c405380061c2402583530022041c0294073858a084c093406fa306053c81a4059835a0162021ca6314be29d40218a7080d70fc446b847e80cf027c001801100620dbc1b280130bd21a340d18ea1014d013e00180110062027c384833506420c7c1b283230852017c01780d700960d4c0d1804e80bf0c7c19082b70d1e0a2a028c2ef05ce169c695404f810242c4055404b8006027c1b2801100620b64806938f106a0002008c00329620042016c013005a57fc2d9403785d233f2016c0130b6600641688714803f57fc18f80130e2e1c541c7839b293a0352008c0110ab600b200bcc1b05d6317a00ad1f9230605348964011802e000c384847500820ff49c3865705b25724386836f002600543b88011003e43b40e6806501ca0824b2080bb01d600dc025804f00a2001c02f831f291657e4347822b0baa4f5c3098713072e202434f87cb00ce3af4ac68d6680cf02dc6c694c719c9017e009800700061c342af82810141014600193870e1a0dbc38480170cae005400880410ee2007c87680652c82082405d80eb009e00dc00980e505b25724028803b0abe0284347867d065e42c4176809480a3000c9c3870d06de1c2400b8657002a00440208771003e43b40329641041202ec075804f0026572416c847501ca00dc02581cd07fa0c7ca4595f90d1e08ac2ea86130e262024400869f0f96209c028805f00ce02dc75587bf1aad019e63387bf1845017e66e80c71b0d01462cc89a72ab214b2027c013119a293425a404b8096013a01bc69b0d1a00da027c0071f1e3f246f1812f04960b147fc404b8096329c7c38f8d1b863a4c78f824b05de13fc929404b80963ee479d84ff0035012e0258cb91bae3aa4097824b05de45ba025c01b09fe323c6d38e75059a092c1779022803f000c9c380170e1211d432b82d92b921c341b780210096007c5908b2b156a2b74125806b165a1a3457e84ff24d1007e00f80030e12005c32b8b23009e168c57f404f809e005a00fc04b00420ff4001870d06de4e1c901801f155a0bbcaba401f80960ff490187ff0f821eac2f680210022005c001870908ea4e1c32b82d90026092c05f802929161d44115801f24d1012e01080030e124e1c00b86572b921c341b7801315722c9c5708b2f166a092c02f8aa90d36168c580401180064e1c00a87710e12005c020865705b25724386836f0026) (q (ReplayFast.packedGroup 3 0x561778b1c801f003400480110062000c00095c9000e08ac0838047001e53145da400f800a001c11580030062027c1b78365002620243c7826904962ae4aba8aac8003003400180110062027c384836f06ca004c00080630cc6405c013400d8032027c003832f00060044018870906ca4e3c0008039016500260018011020e027c0038023017a02d401380310e12006400780130cc6002400f800d002e0054a0785e8802b001400c80030e12012c00a801c802f02e405a855500ea3a3c10d40158046006404f800700060044018870921da03ac00980b5004e198c083832f017a03f4007800506de028423f8035008a) (ReplayFast.packedGroup 2 0x60044083809f000e0cbc00680012b92001434d94bd223e1a344fe89b70b7e00f2002c003013e004401880012b920034003832f06de0d940838005160a54ec00580a100da006c02480af03490016001809f002200c4000800d000a0dbc08380130012003c02a801510fa2b6446e859b15ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38668 : (runProg 6 (evenMask 217) (s38668,get4 s38668 0) p38668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h54 h64 h74 h84 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s38668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,Z6764,(R u1 Z4 1)⟩,⟨Z805,Z4598,Z7454,Z805⟩,⟨Z1720,Z5039,Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z5521,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4006,Z6912,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z4756 u84 84),Z7654,Z1062⟩,⟨Z1867,(R Z5134 u84 84),Z1867,Z1867⟩,⟨Z2758,Z5609,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R Z4176 u84 84),(R (R (R Z7064 u44 44) u74 74) u108 108),(R u1 Z389 1)⟩,⟨Z1217,Z4856,Z1217,Z1217⟩,⟨Z2047,Z5238,Z2047,Z2047⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5695,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4434,Z7240,Z644⟩,⟨(R (R Z1471 u30 30) u61 61),Z4958,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5433,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3500,Z5792,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z6806,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4636,Z7501,(R u65 Z851 65)⟩,⟨Z1753,(R Z5065 u84 84),Z1753,Z1753⟩,⟨(R u118 Z2605 118),Z5543,(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨Z289,(R Z4052 u84 84),Z6938,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z4776,(R (R Z7719 u44 44) u108 108),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,(R Z5153 u84 84),Z1919,Z1919⟩,⟨Z2826,Z5627,Z2826,Z2826⟩⟩,⟨⟨(R Z464 u26 26),Z4226,(R (R (R Z7103 u44 44) u74 74) u108 108),(R Z464 u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4883,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2076,Z5260,Z2076,Z2076⟩,⟨Z3319,Z5722,Z3319,Z3319⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4474,(R (R Z7279 u44 44) u108 108),(R (R Z702 u94 94) u110 110)⟩,⟨Z1574,Z4979,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5454,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3534,Z5820,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R (R Z6852 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u90 Z910 90),Z4680,(R (R Z7557 u44 44) u108 108),(R u90 Z910 90)⟩,⟨Z1788,(R Z5098 u84 84),Z1788,Z1788⟩,⟨Z2658,Z5567,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z4096,Z6983,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z4815,(R (R Z7757 u28 28) u52 52),(R u7 Z1141 7)⟩,⟨Z1957,(R Z5179 u84 84),Z1957,Z1957⟩,⟨Z2874,Z5647,Z2874,Z2874⟩⟩,⟨⟨Z540,Z4340,(R (R (R Z7159 u44 44) u74 74) u108 108),Z540⟩,⟨(R Z1363 u28 28),(R Z4906 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2121 121),Z5278,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,Z5743,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4508,(R Z7305 u52 52),(R u71 Z742 71)⟩,⟨(R (R Z1627 u28 28) u30 30),Z4997,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2434,Z5474,Z2434,Z2434⟩,⟨Z3613,Z5845,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R Z6884 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z4737,(R (R Z7608 u44 44) u108 108),Z971⟩,⟨Z1819,(R Z5117 u84 84),Z1819,Z1819⟩,⟨(R Z2714 u84 84),Z5589,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4144 u84 84),(R Z7037 u74 74),(R u7 Z341 7)⟩,⟨Z1182,Z4835,(R Z7810 u52 52),Z1182⟩,⟨(R u71 Z2010 71),Z5217,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u128 128),Z5672,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z589,Z4392,(R (R Z7198 u44 44) u108 108),Z589⟩,⟨(R u90 Z1421 90),Z4925,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2209,Z5299,Z2209,Z2209⟩,⟨Z3427,Z5769,Z3427,Z3427⟩⟩,⟨⟨Z785,Z4554,Z7399,Z785⟩,⟨(R u1 Z1663 1),Z5017,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5495,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3663,Z6720,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R (R Z6775 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z809,Z4608,Z7469,Z809⟩,⟨Z1729,Z5045,Z1729,Z1729⟩,⟨Z2556,Z5529,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4018,Z6920,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z4760 u84 84),(R (R Z7669 u44 44) u108 108),Z1072⟩,⟨Z1871,(R Z5139 u84 84),Z1871,Z1871⟩,⟨(R u126 (R u118 Z2800 118) 126),Z5613,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4184 u84 84),(R (R Z7072 u28 28) u74 74),(R u1 Z405 1)⟩,⟨Z1228,Z4862,Z1228,Z1228⟩,⟨Z2058,Z5242,Z2058,Z2058⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z5703,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z650,Z4446,(R (R (R Z7253 u28 28) u44 44) u108 108),Z650⟩,⟨Z1487,Z4963,Z1487,Z1487⟩,⟨Z2334,Z5437,Z2334,Z2334⟩,⟨Z3509,Z5798,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R (R Z6814 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z859,Z4644,(R (R Z7508 u44 44) u108 108),Z859⟩,⟨Z1758,(R Z5069 u84 84),Z1758,Z1758⟩,⟨(R Z2634 u52 52),Z5547,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z294,Z4065,(R (R Z6942 u44 44) u108 108),Z294⟩,⟨Z1108,Z4781,(R (R Z7727 u44 44) u108 108),Z1108⟩,⟨Z1924,(R Z5161 u84 84),Z1924,Z1924⟩,⟨Z2838,Z5632,Z2838,Z2838⟩⟩,⟨⟨Z497,Z4244,(R (R (R Z7114 u44 44) u74 74) u108 108),Z497⟩,⟨(R u121 Z1277 121),Z4887,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2080,Z5264,Z2080,Z2080⟩,⟨Z3333,Z5727,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),Z4484,(R (R Z7287 u44 44) u108 108),(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),Z4984,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5459,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3550,Z5825,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z6861 u52 52),(R u65 Z67 65)⟩,⟨Z922,Z4696,Z7569,Z922⟩,⟨Z1796,(R Z5104 u84 84),Z1796,Z1796⟩,⟨(R Z2664 u123 123),Z5572,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z329 71),Z4108,(R Z6995 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z4819,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u7 Z1149 7)⟩,⟨(R u118 Z1966 118),(R Z5184 u84 84),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5655,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z545,Z4354,(R (R (R Z7169 u44 44) u74 74) u108 108),Z545⟩,⟨Z1369,(R Z4910 u84 84),Z1369,Z1369⟩,⟨(R u121 Z2128 121),Z5285,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z5754,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),Z4524,Z7313,(R u71 Z749 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5002,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2439 127),Z5478,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3617,Z5854,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z164,(R Z3979 u84 84),(R Z6892 u74 74),Z164⟩,⟨(R (R Z992 u28 28) u52 52),Z4741,(R (R Z7623 u44 44) u108 108),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5121 u84 84),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2718 u84 84),Z5595,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4152 u84 84),(R (R Z7043 u28 28) u74 74),(R u71 Z361 71)⟩,⟨Z1195,Z4841,(R Z7821 u52 52),Z1195⟩,⟨(R u71 Z2018 71),Z5222,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5678,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4396,Z7204,(R (R Z596 u74 74) u108 108)⟩,⟨Z1427,Z4929,Z1427,Z1427⟩,⟨Z2228,Z5305,Z2228,Z2228⟩,⟨Z3437,Z5775,Z3437,Z3437⟩⟩,⟨⟨Z791,Z4562,Z7412,Z791⟩,⟨(R u65 Z1689 65),Z5023,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5501,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3696,(R (R Z6727 u44 44) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z6783 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4616,(R (R Z7483 u44 44) u108 108),(R u1 Z817 1)⟩,⟨Z1740,Z5054,Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),Z5534,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z266,Z4026,Z6924,Z266⟩,⟨Z1076,(R Z4765 u84 84),(R Z7688 u28 28),Z1076⟩,⟨Z1879,(R Z5143 u84 84),Z1879,Z1879⟩,⟨(R u126 (R u118 Z2809 118) 126),Z5618,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4202,(R Z7076 u74 74),(R u65 Z430 65)⟩,⟨(R Z1233 u84 84),Z4869,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2067,Z5248,Z2067,Z2067⟩,⟨(R u127 Z3257 127),Z5711,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z654,Z4452,(R Z7263 u52 52),Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z4968,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5443,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3519,Z5805,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R (R Z6825 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z880,Z4655,(R (R Z7518 u44 44) u108 108),Z880⟩,⟨Z1762,(R Z5089 u84 84),Z1762,Z1762⟩,⟨Z2642,Z5552,Z2642,Z2642⟩⟩,⟨⟨Z298,Z4075,(R (R Z6955 u44 44) u108 108),Z298⟩,⟨(R u118 Z1115 118),Z4802,(R Z7742 u28 28),(R u118 Z1115 118)⟩,⟨(R u46 Z1929 46),(R Z5166 u84 84),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2857,Z5636,Z2857,Z2857⟩⟩,⟨⟨Z509,Z4320,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z509⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4892,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),Z5269,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,Z5732,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4488,Z7294,(R u7 Z720 7)⟩,⟨(R u127 Z1592 127),Z4988,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2402,Z5465,Z2402,Z2402⟩,⟨Z3579,Z5830,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3895,(R (R Z6870 u44 44) u108 108),Z88⟩,⟨Z938,Z4702,Z7581,Z938⟩,⟨Z1805,(R Z5108 u84 84),Z1805,Z1805⟩,⟨Z2695,Z5577,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z333 71),Z4116,(R (R Z7012 u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z4823,(R (R Z7778 u44 44) u108 108),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z5190 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u118 Z2908 118),Z5661,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z551,Z4360,Z7176,Z551⟩,⟨Z1378,(R Z4914 u84 84),Z1378,Z1378⟩,⟨(R (R Z2160 u44 44) u58 58),Z5289,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3390,Z5759,Z3390,Z3390⟩⟩,⟨⟨Z770,Z4532,Z7334,Z770⟩,⟨Z1640,Z5007,Z1640,Z1640⟩,⟨(R u127 Z2444 127),Z5484,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3642,Z5860,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3990,(R Z6896 u74 74),(R Z188 u84 84)⟩,⟨Z1028,Z4746,(R Z7632 u52 52),Z1028⟩,⟨Z1850,(R Z5125 u84 84),Z1850,Z1850⟩,⟨(R (R Z2740 u54 54) u61 61),Z5600,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4160 u84 84),(R Z7053 u74 74),(R u71 Z365 71)⟩,⟨Z1201,Z4845,(R (R (R Z7828 u44 44) u52 52) u108 108),Z1201⟩,⟨(R u71 Z2023 71),Z5228,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5684,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z609,Z4410,(R Z7217 u28 28),Z609⟩,⟨(R u90 Z1436 90),Z4933,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5421,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3447,Z5780,Z3447,Z3447⟩⟩,⟨⟨Z797,Z4571,Z7423,Z797⟩,⟨(R u65 Z1698 65),Z5030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z5510,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R (R Z6738 u28 28) u74 74),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,Z6795,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4630,(R Z7491 u28 28),(R u65 Z843 65)⟩,⟨Z1749,(R Z5061 u84 84),Z1749,Z1749⟩,⟨Z2596,Z5538,Z2596,Z2596⟩⟩,⟨⟨Z270,Z4038,Z6932,Z270⟩,⟨Z1088,Z4771,(R (R Z7708 u44 44) u108 108),Z1088⟩,⟨Z1905,(R Z5148 u84 84),Z1905,Z1905⟩,⟨(R u126 (R u118 Z2816 118) 126),Z5622,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z453,Z4214,(R Z7083 u74 74),Z453⟩,⟨(R u57 Z1250 57),Z4878,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2071,Z5255,Z2071,Z2071⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5715,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u46 Z665 46),Z4460,(R Z7270 u52 52),(R u46 Z665 46)⟩,⟨Z1554,Z4973,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5447,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3527,Z5814,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z6837 u52 52),(R u1 Z41 1)⟩,⟨(R u90 Z895 90),Z4666,Z7532,(R u90 Z895 90)⟩,⟨Z1773,(R Z5094 u84 84),Z1773,Z1773⟩,⟨Z2649,Z5559,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),Z4084,Z6973,(R u71 Z320 71)⟩,⟨Z1129,Z4810,(R (R (R Z7750 u28 28) u44 44) u108 108),Z1129⟩,⟨Z1951,(R Z5172 u84 84),Z1951,Z1951⟩,⟨(R u127 Z2865 127),Z5641,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z523,Z4330,(R Z7147 u74 74),Z523⟩,⟨Z1341,Z4898,Z1341,Z1341⟩,⟨(R u121 Z2112 121),Z5273,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3355,Z5736,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),Z4498,Z7299,(R u71 Z733 71)⟩,⟨(R u127 Z1598 127),Z4993,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2430 127),Z5469,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3594,Z5838,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R (R Z6878 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),Z4724,Z7587,(R Z964 u84 84)⟩,⟨Z1815,(R Z5112 u84 84),Z1815,Z1815⟩,⟨Z2703,Z5582,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z337 7),(R Z4132 u84 84),(R (R Z7027 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z4830,(R (R Z7799 u44 44) u108 108),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5212,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u118 Z2916 118),Z5666,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4374,Z7185,(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1390 u123 123),(R Z4919 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z5294,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3417,Z5764,Z3417,Z3417⟩⟩,⟨⟨Z777,Z4542,Z7367,Z777⟩,⟨(R (R Z1655 u94 94) u128 128),Z5013,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2463,Z5490,Z2463,Z2463⟩,⟨Z3649,Z6715,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3996,Z6905,(R Z192 u84 84)⟩,⟨Z1046,(R Z4751 u84 84),(R Z7641 u52 52),Z1046⟩,⟨Z1860,(R Z5130 u84 84),Z1860,Z1860⟩,⟨(R u118 Z2746 118),Z5604,(R u118 Z2746 118),(R u118 Z2746 118)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4170 u84 84),(R Z7059 u74 74),(R u71 Z369 71)⟩,⟨Z1206,Z4851,(R (R (R Z7844 u44 44) u52 52) u108 108),Z1206⟩,⟨Z2041,Z5233,Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z5689,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z629,Z4426,Z7232,Z629⟩,⟨Z1461,Z4954,Z1461,Z1461⟩,⟨Z2295,Z5428,Z2295,Z2295⟩,⟨Z3472,Z5786,Z3472,Z3472⟩⟩,⟨⟨Z801,Z4584,(R (R Z7440 u44 44) u108 108),Z801⟩,⟨(R u65 Z1704 65),Z5034,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z5515,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3757,Z6751,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z6765,(R u1 Z5 1)⟩,⟨Z806,Z4602,(R (R Z7457 u44 44) u108 108),Z806⟩,⟨Z1723,Z5040,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z5522,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,(R (R Z6913 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z4757 u84 84),Z7659,Z1064⟩,⟨(R Z1868 u108 108),(R Z5135 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2761,Z5610,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R Z4178 u84 84),(R Z7068 u74 74),(R u1 Z392 1)⟩,⟨Z1222,Z4857,Z1222,Z1222⟩,⟨Z2048,Z5239,Z2048,Z2048⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5696,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z646,Z4438,(R (R Z7244 u44 44) u108 108),Z646⟩,⟨(R (R Z1472 u30 30) u61 61),Z4959,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z5434,Z2310,Z2310⟩,⟨Z3501,Z5793,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z6807,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4638,Z7503,(R u65 Z853 65)⟩,⟨Z1754,(R Z5066 u84 84),Z1754,Z1754⟩,⟨(R Z2610 u122 122),Z5544,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z290,Z4056,Z6939,Z290⟩,⟨Z1103,Z4777,(R Z7721 u52 52),Z1103⟩,⟨Z1920,(R Z5154 u84 84),Z1920,Z1920⟩,⟨Z2828,Z5628,Z2828,Z2828⟩⟩,⟨⟨(R Z466 u26 26),Z4230,(R (R Z7105 u52 52) u74 74),(R Z466 u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4884,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2077,Z5261,Z2077,Z2077⟩,⟨Z3321,Z5723,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4476,(R Z7281 u52 52),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1578 u63 63),Z4980,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5456,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3545,Z5821,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,Z6857,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z4682,(R Z7559 u52 52),(R Z913 u84 84)⟩,⟨Z1790,(R Z5099 u84 84),Z1790,Z1790⟩,⟨(R Z2660 u123 123),Z5568,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R (R Z6988 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z4816,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z1143 7)⟩,⟨(R u118 Z1960 118),(R Z5180 u84 84),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2878,Z5648,Z2878,Z2878⟩⟩,⟨⟨Z541,Z4342,(R (R (R Z7163 u44 44) u74 74) u108 108),Z541⟩,⟨(R Z1364 u28 28),(R Z4907 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2123 121),Z5279,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,Z5745,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4514,Z7308,(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z4998,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),Z5475,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3614,Z5847,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3976,(R Z6887 u74 74),Z161⟩,⟨Z973,Z4738,(R (R Z7614 u44 44) u108 108),Z973⟩,⟨Z1822,(R Z5118 u84 84),Z1822,Z1822⟩,⟨(R Z2715 u84 84),Z5590,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4146 u84 84),(R Z7038 u74 74),(R u7 Z342 7)⟩,⟨Z1187,Z4836,(R (R Z7812 u44 44) u108 108),Z1187⟩,⟨(R u71 Z2012 71),Z5218,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z5673,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z593 u74 74),Z4393,(R Z7200 u52 52),(R Z593 u74 74)⟩,⟨(R u90 Z1423 90),Z4926,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2210 u44 44),Z5300,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3428,Z5770,Z3428,Z3428⟩⟩,⟨⟨Z787,Z4556,Z7400,Z787⟩,⟨(R u1 Z1666 1),Z5018,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5496,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3670,Z6723,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,Z6779,(R u1 Z17 1)⟩,⟨Z810,Z4610,(R (R Z7470 u44 44) u108 108),Z810⟩,⟨Z1732,Z5049,Z1732,Z1732⟩,⟨Z2560,Z5530,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4020,Z6921,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R Z4761 u84 84),(R Z7671 u52 52),Z1073⟩,⟨Z1873,(R Z5140 u84 84),Z1873,Z1873⟩,⟨(R u126 (R u118 Z2803 118) 126),Z5614,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4194,(R Z7073 u74 74),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z4864,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2061,Z5243,Z2061,Z2061⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z5705,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z651,Z4448,(R (R Z7255 u28 28) u52 52),Z651⟩,⟨Z1490,Z4964,Z1490,Z1490⟩,⟨Z2336,Z5439,Z2336,Z2336⟩,⟨Z3510,Z5800,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z6816 u52 52),(R u65 Z34 65)⟩,⟨Z864,Z4650,(R Z7510 u52 52),Z864⟩,⟨Z1759,(R Z5070 u84 84),Z1759,Z1759⟩,⟨(R Z2635 u52 52),Z5548,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z295,Z4068,Z6947,Z295⟩,⟨(R u118 Z1109 118),Z4782,(R (R (R Z7728 u44 44) u52 52) u108 108),(R u118 Z1109 118)⟩,⟨Z1925,(R Z5162 u84 84),Z1925,Z1925⟩,⟨(R Z2850 u63 63),Z5633,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z499,Z4248,(R (R Z7118 u28 28) u74 74),Z499⟩,⟨(R u121 Z1279 121),Z4889,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z5265,Z2081,Z2081⟩,⟨Z3335,Z5728,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),Z4485,(R (R (R Z7288 u44 44) u52 52) u108 108),(R u7 Z713 7)⟩,⟨(R u127 Z1586 127),Z4985,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5460,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3572,Z5826,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z6865 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z926,Z4698,Z7572,Z926⟩,⟨Z1797,(R Z5105 u84 84),Z1797,Z1797⟩,⟨(R Z2665 u123 123),Z5573,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),Z4110,(R Z6996 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z4820,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 Z1158 71)⟩,⟨(R u118 Z1969 118),(R Z5185 u84 84),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5656,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z546,Z4355,Z7173,Z546⟩,⟨Z1372,(R Z4911 u84 84),Z1372,Z1372⟩,⟨Z2131,Z5286,Z2131,Z2131⟩,⟨Z3385,Z5755,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),Z4526,Z7320,(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5004,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z5481,Z2440,Z2440⟩,⟨Z3619,Z5855,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z178,(R Z3980 u84 84),(R Z6893 u74 74),Z178⟩,⟨(R (R Z996 u28 28) u52 52),Z4743,(R Z7625 u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5122 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2719,Z5596,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),(R Z4154 u84 84),(R Z7044 u74 74),(R u71 Z362 71)⟩,⟨Z1197,Z4842,(R (R Z7823 u44 44) u108 108),Z1197⟩,⟨(R u71 Z2019 71),Z5224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z5680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4400,Z7208,(R Z597 u108 108)⟩,⟨Z1430,Z4930,Z1430,Z1430⟩,⟨Z2230,Z5307,Z2230,Z2230⟩,⟨Z3441,Z5776,Z3441,Z3441⟩⟩,⟨⟨Z794,Z4564,Z7416,Z794⟩,⟨(R u65 Z1692 65),Z5026,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z5503,Z2507,Z2507⟩,⟨Z3706,(R Z6729 u52 52),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R (R Z6789 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4624,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u1 Z823 1)⟩,⟨Z1741,(R Z5058 u84 84),Z1741,Z1741⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5535,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z267,Z4030,Z6925,Z267⟩,⟨Z1077,(R Z4766 u84 84),(R Z7690 u28 28),Z1077⟩,⟨Z1893,(R Z5144 u84 84),Z1893,Z1893⟩,⟨(R u126 (R u118 Z2812 118) 126),Z5619,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4204,(R Z7077 u74 74),(R u65 Z431 65)⟩,⟨(R Z1234 u84 84),Z4874,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2068,Z5250,Z2068,Z2068⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5712,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u46 Z656 46),Z4454,Z7266,(R u46 Z656 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4969,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5444,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,Z5807,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z6829 u28 28),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),Z4658,(R Z7520 u52 52),(R Z885 u26 26)⟩,⟨Z1763,(R Z5090 u84 84),Z1763,Z1763⟩,⟨Z2643,Z5553,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),Z4076,(R Z6957 u52 52),(R u7 Z317 7)⟩,⟨(R u118 Z1118 118),Z4806,(R Z7743 u28 28),(R u118 Z1118 118)⟩,⟨Z1931,(R Z5168 u84 84),Z1931,Z1931⟩,⟨(R u127 Z2859 127),Z5638,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z512,Z4322,(R (R (R Z7135 u28 28) u52 52) u74 74),Z512⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z4894,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z5270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z5733,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z4490,Z7295,(R u7 Z722 7)⟩,⟨(R u127 Z1594 127),Z4989,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2423,Z5466,Z2423,Z2423⟩,⟨Z3589,Z5832,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R (R Z6874 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4710,Z7583,Z940⟩,⟨Z1808,(R Z5109 u84 84),Z1808,Z1808⟩,⟨Z2697,Z5578,Z2697,Z2697⟩⟩,⟨⟨Z334,(R Z4122 u84 84),(R Z7014 u52 52),Z334⟩,⟨(R u71 Z1167 71),Z4824,(R Z7780 u52 52),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5209,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,Z5663,Z2910,Z2910⟩⟩,⟨⟨Z557,Z4362,Z7177,Z557⟩,⟨Z1379,(R Z4915 u84 84),Z1379,Z1379⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5290,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3412,Z5761,Z3412,Z3412⟩⟩,⟨⟨Z771,Z4534,(R Z7353 u28 28),Z771⟩,⟨Z1649,Z5008,Z1649,Z1649⟩,⟨(R u127 Z2446 127),Z5485,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3644,Z5864,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z189,Z3991,(R (R (R Z6897 u44 44) u74 74) u108 108),Z189⟩,⟨Z1032,Z4747,(R Z7633 u28 28),Z1032⟩,⟨Z1854,(R Z5127 u84 84),Z1854,Z1854⟩,⟨(R (R Z2741 u54 54) u61 61),Z5601,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4162 u84 84),(R Z7054 u74 74),(R u71 Z366 71)⟩,⟨Z1202,Z4846,(R (R Z7829 u44 44) u108 108),Z1202⟩,⟨Z2024,Z5229,Z2024,Z2024⟩,⟨(R u57 Z3020 57),Z5685,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z4412,(R (R Z7223 u44 44) u108 108),Z620⟩,⟨Z1439,Z4934,Z1439,Z1439⟩,⟨(R (R Z2239 u108 108) u123 123),Z5423,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3469,Z5781,Z3469,Z3469⟩⟩,⟨⟨Z798,Z4578,Z7427,Z798⟩,⟨(R u65 Z1700 65),Z5031,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2516 57),Z5511,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3738,(R (R (R Z6744 u44 44) u74 74) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R Z6796 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4631,Z7494,(R u65 Z845 65)⟩,⟨Z1750,(R Z5062 u84 84),Z1750,Z1750⟩,⟨(R u118 Z2598 118),Z5539,(R u118 Z2598 118),(R u118 Z2598 118)⟩⟩,⟨⟨Z271,Z4042,Z6933,Z271⟩,⟨(R (R Z1098 u30 30) u54 54),Z4772,(R Z7710 u52 52),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1908,(R Z5149 u84 84),Z1908,Z1908⟩,⟨(R u126 (R u118 Z2818 118) 126),Z5623,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z455,Z4216,(R Z7084 u74 74),Z455⟩,⟨(R u57 Z1251 57),Z4879,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2073,Z5256,Z2073,Z2073⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5717,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z680,Z4462,(R (R Z7274 u44 44) u108 108),Z680⟩,⟨Z1555,Z4975,Z1555,Z1555⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5450,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3528,Z5817,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z6838,(R u1 Z42 1)⟩,⟨(R u90 Z899 90),Z4668,(R (R Z7542 u44 44) u108 108),(R u90 Z899 90)⟩,⟨Z1779,(R Z5095 u84 84),Z1779,Z1779⟩,⟨Z2651,Z5560,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),Z4086,Z6976,(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z4811,(R (R Z7752 u28 28) u52 52),(R u7 Z1132 7)⟩,⟨(R u118 Z1953 118),(R Z5174 u84 84),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u127 Z2866 127),Z5643,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z529,Z4332,(R (R (R Z7148 u44 44) u74 74) u108 108),Z529⟩,⟨Z1355,Z4899,Z1355,Z1355⟩,⟨(R u121 Z2115 121),Z5274,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,Z5738,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),Z4502,Z7300,(R u71 Z736 71)⟩,⟨Z1600,Z4994,Z1600,Z1600⟩,⟨Z2431,Z5470,Z2431,Z2431⟩,⟨Z3596,Z5839,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R (R (R Z6879 u44 44) u52 52) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R Z4733 u84 84),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z966 u84 84)⟩,⟨Z1816,(R Z5113 u84 84),Z1816,Z1816⟩,⟨Z2704,Z5584,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z338 7),(R Z4138 u84 84),(R Z7029 u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z4831,(R Z7801 u52 52),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z5214,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u118 Z2917 118),Z5668,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨Z577,Z4382,(R Z7186 u52 52),Z577⟩,⟨(R Z1391 u123 123),Z4922,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),Z5295,(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122)⟩,⟨Z3422,Z5765,Z3422,Z3422⟩⟩,⟨⟨Z779,Z4544,(R (R Z7373 u44 44) u108 108),Z779⟩,⟨(R (R Z1656 u94 94) u128 128),Z5014,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u46 Z2469 46),Z5491,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3651,Z6716,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3998,Z6906,Z194⟩,⟨Z1051,(R Z4753 u84 84),(R Z7646 u28 28),Z1051⟩,⟨Z1863,(R Z5131 u84 84),Z1863,Z1863⟩,⟨(R u118 Z2748 118),Z5605,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4171 u84 84),(R Z7060 u74 74),(R u71 Z370 71)⟩,⟨Z1207,Z4852,(R (R Z7845 u44 44) u108 108),Z1207⟩,⟨Z2042,Z5235,Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z5690,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,Z4428,(R (R Z7234 u44 44) u108 108),Z631⟩,⟨Z1464,Z4955,Z1464,Z1464⟩,⟨(R u46 Z2297 46),Z5429,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3488,Z5789,Z3488,Z3488⟩⟩,⟨⟨Z802,Z4590,(R Z7442 u52 52),Z802⟩,⟨Z1706,Z5036,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z5517,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R Z6754 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z6767,(R u1 Z6 1)⟩,⟨Z807,Z4603,Z7461,Z807⟩,⟨Z1724,Z5043,Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z5524,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,Z6918,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R Z4758 u84 84),(R (R Z7663 u44 44) u108 108),Z1067⟩,⟨(R Z1869 u108 108),(R Z5136 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,Z5611,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R Z4180 u84 84),(R Z7069 u74 74),(R u1 Z398 1)⟩,⟨Z1223,Z4860,Z1223,Z1223⟩,⟨Z2052,Z5240,Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5699,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4440,(R Z7246 u52 52),Z647⟩,⟨Z1484,Z4960,Z1484,Z1484⟩,⟨(R Z2321 u61 61),Z5435,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z5794,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z6808 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4640,Z7505,(R u65 Z854 65)⟩,⟨Z1755,(R Z5067 u84 84),Z1755,Z1755⟩,⟨Z2613,Z5545,Z2613,Z2613⟩⟩,⟨⟨Z291,Z4062,Z6940,Z291⟩,⟨Z1105,Z4778,(R (R Z7723 u44 44) u108 108),Z1105⟩,⟨Z1921,(R Z5157 u84 84),Z1921,Z1921⟩,⟨Z2829,Z5629,Z2829,Z2829⟩⟩,⟨⟨Z493,Z4235,(R Z7107 u74 74),Z493⟩,⟨(R u121 Z1274 121),Z4885,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,Z5262,Z2078,Z2078⟩,⟨Z3326,Z5725,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4478,(R (R Z7283 u44 44) u108 108),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1580,Z4981,Z1580,Z1580⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5457,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3546,Z5823,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,Z6858,(R u65 Z64 65)⟩,⟨Z917,Z4688,(R (R (R Z7562 u44 44) u52 52) u108 108),Z917⟩,⟨Z1793,(R Z5100 u84 84),Z1793,Z1793⟩,⟨(R Z2661 u123 123),Z5569,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R Z6990 u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z4817,(R (R Z7761 u28 28) u52 52),(R u7 Z1146 7)⟩,⟨(R u118 Z1962 118),(R Z5181 u84 84),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2888,Z5650,Z2888,Z2888⟩⟩,⟨⟨Z543,Z4346,(R (R (R Z7167 u44 44) u74 74) u108 108),Z543⟩,⟨(R Z1365 u28 28),(R Z4908 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2125 121),Z5282,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,Z5747,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4516,Z7309,(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z4999,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),Z5476,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3615,Z5848,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,(R Z3977 u84 84),(R Z6888 u74 74),Z162⟩,⟨Z976,Z4739,(R Z7616 u52 52),Z976⟩,⟨Z1825,(R Z5119 u84 84),Z1825,Z1825⟩,⟨(R Z2716 u84 84),Z5591,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4148 u84 84),(R Z7040 u74 74),(R u7 Z343 7)⟩,⟨Z1189,Z4838,(R (R (R Z7813 u44 44) u52 52) u108 108),Z1189⟩,⟨(R u71 Z2013 71),Z5219,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z5674,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4394,Z7202,(R (R Z594 u74 74) u108 108)⟩,⟨(R u90 Z1424 90),Z4927,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2212 u44 44),Z5301,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3430,Z5771,Z3430,Z3430⟩⟩,⟨⟨Z788,Z4558,Z7404,Z788⟩,⟨(R u1 Z1668 1),Z5019,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5497,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3689,Z6725,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,Z6780,(R u1 Z18 1)⟩,⟨Z811,Z4612,(R Z7472 u52 52),Z811⟩,⟨Z1735,Z5051,Z1735,Z1735⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5532,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z4022,(R Z6922 u28 28),Z247⟩,⟨Z1074,(R Z4762 u84 84),(R (R Z7674 u44 44) u108 108),Z1074⟩,⟨Z1874,(R Z5141 u84 84),Z1874,Z1874⟩,⟨(R u126 (R u118 Z2806 118) 126),Z5615,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4196,(R Z7074 u74 74),(R u65 Z427 65)⟩,⟨(R Z1230 u84 84),Z4865,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2062,Z5244,Z2062,Z2062⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z5709,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z652,Z4450,(R (R Z7261 u44 44) u108 108),Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z4966,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2339,Z5440,Z2339,Z2339⟩,⟨Z3512,Z5802,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z6818,Z35⟩,⟨Z868,Z4652,(R Z7512 u28 28),Z868⟩,⟨Z1760,(R Z5071 u84 84),Z1760,Z1760⟩,⟨(R Z2637 u52 52),Z5549,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z296,Z4072,Z6948,Z296⟩,⟨(R u118 Z1112 118),Z4800,(R (R Z7729 u44 44) u108 108),(R u118 Z1112 118)⟩,⟨(R u46 Z1926 46),(R Z5163 u84 84),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 Z2853 127),Z5634,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z500,Z4316,(R (R (R Z7124 u44 44) u74 74) u108 108),Z500⟩,⟨(R u121 Z1280 121),Z4890,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z5266,Z2082,Z2082⟩,⟨Z3337,Z5729,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4486,(R (R Z7289 u44 44) u108 108),(R u7 Z716 7)⟩,⟨(R u127 Z1588 127),Z4986,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u46 Z2370 46),Z5461,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3574,Z5828,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z6867 u52 52),(R u65 Z71 65)⟩,⟨Z932,Z4699,(R Z7576 u52 52),Z932⟩,⟨Z1799,(R Z5106 u84 84),Z1799,Z1799⟩,⟨Z2693,Z5574,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z331 71),Z4112,(R (R (R Z6997 u28 28) u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z4821,(R (R Z7768 u28 28) u52 52),(R u71 Z1161 71)⟩,⟨(R Z1972 u110 110),(R Z5187 u84 84),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u118 Z2905 118),Z5657,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z547,Z4356,Z7174,Z547⟩,⟨Z1373,(R Z4912 u84 84),Z1373,Z1373⟩,⟨Z2136,Z5287,Z2136,Z2136⟩,⟨Z3386,Z5757,Z3386,Z3386⟩⟩,⟨⟨Z758,Z4528,Z7332,Z758⟩,⟨Z1637,Z5005,Z1637,Z1637⟩,⟨(R u127 Z2441 127),Z5482,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3620,Z5857,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z182,Z3982,(R Z6894 u74 74),Z182⟩,⟨Z1023,Z4744,(R (R Z7627 u44 44) u108 108),Z1023⟩,⟨Z1847,(R Z5123 u84 84),Z1847,Z1847⟩,⟨Z2735,Z5598,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R Z4156 u84 84),(R (R (R Z7049 u44 44) u74 74) u108 108),(R u71 Z363 71)⟩,⟨Z1199,Z4843,(R Z7825 u52 52),Z1199⟩,⟨(R u71 Z2021 71),Z5225,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z5681,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4403,(R (R Z7211 u44 44) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u90 Z1432 90),Z4931,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2233,Z5310,Z2233,Z2233⟩,⟨Z3445,Z5777,Z3445,Z3445⟩⟩,⟨⟨Z795,Z4566,(R (R Z7419 u44 44) u108 108),Z795⟩,⟨(R u65 Z1694 65),Z5027,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z5504,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z6732 u74 74),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z6791 u52 52),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4626,(R (R Z7485 u44 44) u108 108),(R u1 Z827 1)⟩,⟨Z1743,(R Z5059 u84 84),Z1743,Z1743⟩,⟨Z2590,Z5536,Z2590,Z2590⟩⟩,⟨⟨Z268,Z4034,Z6927,Z268⟩,⟨Z1079,Z4769,(R (R (R Z7693 u28 28) u44 44) u108 108),Z1079⟩,⟨Z1899,(R Z5145 u84 84),Z1899,Z1899⟩,⟨(R u126 (R u118 Z2813 118) 126),Z5620,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R Z436 u74 74),Z4206,(R (R (R Z7078 u44 44) u74 74) u108 108),(R Z436 u74 74)⟩,⟨Z1235,Z4876,Z1235,Z1235⟩,⟨Z2069,Z5251,Z2069,Z2069⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5713,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4456,Z7267,Z657⟩,⟨(R Z1499 u125 125),Z4971,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5445,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,Z5808,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R (R Z6835 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z887,Z4660,(R (R (R Z7527 u28 28) u44 44) u108 108),Z887⟩,⟨Z1764,(R Z5091 u84 84),Z1764,Z1764⟩,⟨Z2645,Z5556,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z318 71),Z4078,(R (R Z6967 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u118 Z1121 118),Z4807,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u118 Z1121 118)⟩,⟨(R u46 Z1935 46),(R Z5169 u84 84),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u127 Z2860 127),Z5639,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z514,Z4326,(R (R (R Z7141 u44 44) u74 74) u108 108),Z514⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z4895,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z5271,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z5734,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z4492,Z7296,(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),Z4991,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2428,Z5467,Z2428,Z2428⟩,⟨Z3591,Z5833,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3903 u84 84),Z6875,(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z4716,(R (R Z7584 u44 44) u108 108),Z941⟩,⟨Z1813,(R Z5110 u84 84),Z1813,Z1813⟩,⟨Z2698,Z5579,Z2698,Z2698⟩⟩,⟨⟨(R u7 Z335 7),(R Z4124 u84 84),(R (R Z7018 u44 44) u108 108),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z4826,(R (R Z7787 u44 44) u108 108),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z5210,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2911,Z5664,Z2911,Z2911⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4364,Z7179,(R (R Z569 u28 28) u44 44)⟩,⟨Z1384,(R Z4917 u84 84),Z1384,Z1384⟩,⟨(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),Z5292,(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122)⟩,⟨Z3413,Z5762,Z3413,Z3413⟩⟩,⟨⟨Z774,Z4535,(R (R (R Z7358 u28 28) u44 44) u108 108),Z774⟩,⟨(R Z1653 u94 94),Z5009,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2449,Z5486,Z2449,Z2449⟩,⟨Z3645,Z5866,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3992,Z6901,(R Z190 u84 84)⟩,⟨Z1041,Z4748,Z7634,Z1041⟩,⟨Z1856,(R Z5128 u84 84),Z1856,Z1856⟩,⟨(R (R Z2743 u54 54) u61 61),Z5602,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4164 u84 84),(R Z7055 u74 74),(R u71 Z367 71)⟩,⟨Z1203,Z4847,(R (R (R Z7838 u44 44) u52 52) u108 108),Z1203⟩,⟨Z2030,Z5231,Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z5687,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z4416,(R Z7225 u52 52),Z621⟩,⟨(R Z1445 u84 84),Z4935,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5424,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3470,Z5783,Z3470,Z3470⟩⟩,⟨⟨Z799,Z4580,(R (R Z7430 u44 44) u108 108),Z799⟩,⟨(R u65 Z1701 65),Z5032,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z5512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3742,(R (R Z6746 u52 52) u74 74),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R (R Z6802 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4632,(R (R Z7497 u44 44) u108 108),(R u65 Z847 65)⟩,⟨Z1751,(R Z5063 u84 84),Z1751,Z1751⟩,⟨(R u118 Z2599 118),Z5540,(R u118 Z2599 118),(R u118 Z2599 118)⟩⟩,⟨⟨Z287,Z4044,Z6934,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z4773,(R (R Z7714 u44 44) u108 108),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1911,(R Z5150 u84 84),Z1911,Z1911⟩,⟨(R u118 Z2821 118),Z5625,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R Z461 u26 26),Z4218,(R (R (R Z7091 u44 44) u74 74) u108 108),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4880,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2074,Z5258,Z2074,Z2074⟩,⟨Z3317,Z5718,Z3317,Z3317⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4464,(R Z7276 u52 52),(R (R Z699 u74 74) u94 94)⟩,⟨Z1556,Z4976,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5451,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3530,Z5818,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R (R (R Z6844 u28 28) u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u90 Z907 90),Z4674,(R Z7544 u52 52),(R u90 Z907 90)⟩,⟨Z1782,(R Z5096 u84 84),Z1782,Z1782⟩,⟨Z2652,Z5564,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4088,(R (R Z6978 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z4813,(R Z7754 u28 28),(R u7 Z1135 7)⟩,⟨Z1954,(R Z5175 u84 84),Z1954,Z1954⟩,⟨(R u127 Z2868 127),Z5644,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z535,Z4334,(R (R (R Z7154 u44 44) u74 74) u108 108),Z535⟩,⟨Z1358,Z4901,Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5275,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z5740,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4504,Z7302,(R u71 Z739 71)⟩,⟨Z1606,Z4995,Z1606,Z1606⟩,⟨Z2432,Z5471,Z2432,Z2432⟩,⟨Z3610,Z5840,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R (R Z6880 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),Z4734,(R (R Z7595 u28 28) u52 52),(R Z967 u84 84)⟩,⟨Z1817,(R Z5115 u84 84),Z1817,Z1817⟩,⟨Z2706,Z5587,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z339 7),(R Z4140 u84 84),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z4832,(R (R Z7804 u44 44) u108 108),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z5215,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u118 Z2920 118),Z5669,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨Z578,Z4384,(R Z7192 u28 28),Z578⟩,⟨(R Z1392 u123 123),Z4923,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2189,Z5296,Z2189,Z2189⟩,⟨Z3424,Z5766,Z3424,Z3424⟩⟩,⟨⟨Z780,Z4546,(R (R (R Z7393 u44 44) u52 52) u108 108),Z780⟩,⟨(R (R Z1658 u94 94) u128 128),Z5015,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5492,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3653,Z6717,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4000,Z6909,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z4754 u84 84),(R (R (R Z7648 u28 28) u44 44) u108 108),Z1054⟩,⟨(R Z1865 u108 108),(R Z5132 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 Z2749 118),Z5606,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨Z386,(R Z4172 u84 84),(R Z7061 u74 74),Z386⟩,⟨Z1210,Z4853,(R (R (R Z7849 u44 44) u52 52) u108 108),Z1210⟩,⟨Z2043,Z5236,Z2043,Z2043⟩,⟨(R u57 Z3034 57),Z5691,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,Z4430,(R Z7236 u52 52),Z632⟩,⟨(R (R Z1469 u30 30) u61 61),Z4956,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z5431,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3489,Z5790,Z3489,Z3489⟩⟩,⟨⟨Z803,Z4592,(R Z7446 u28 28),Z803⟩,⟨Z1712,Z5037,Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z5518,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R (R Z6760 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,Z6770,(R u1 Z7 1)⟩,⟨Z808,Z4606,(R (R Z7464 u44 44) u108 108),Z808⟩,⟨Z1726,Z5044,Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z5525,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4014,Z6919,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z4759 u84 84),(R Z7665 u52 52),Z1070⟩,⟨(R Z1870 u108 108),(R Z5138 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2771 u125 125),Z5612,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4182 u84 84),(R Z7070 u74 74),(R u1 Z402 1)⟩,⟨Z1224,Z4861,Z1224,Z1224⟩,⟨Z2057,Z5241,Z2057,Z2057⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5702,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z649,Z4442,Z7247,Z649⟩,⟨Z1485,Z4962,Z1485,Z1485⟩,⟨Z2332,Z5436,Z2332,Z2332⟩,⟨Z3505,Z5796,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z6811,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4642,Z7506,(R u65 Z856 65)⟩,⟨Z1756,(R Z5068 u84 84),Z1756,Z1756⟩,⟨Z2632,Z5546,Z2632,Z2632⟩⟩,⟨⟨Z293,Z4064,Z6941,Z293⟩,⟨(R u118 Z1106 118),Z4780,(R Z7725 u52 52),(R u118 Z1106 118)⟩,⟨Z1923,(R Z5159 u84 84),Z1923,Z1923⟩,⟨Z2837,Z5630,Z2837,Z2837⟩⟩,⟨⟨Z496,Z4242,(R Z7109 u74 74),Z496⟩,⟨(R u121 Z1276 121),Z4886,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2079,Z5263,Z2079,Z2079⟩,⟨Z3327,Z5726,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z707 7),Z4482,(R Z7285 u52 52),(R u7 Z707 7)⟩,⟨Z1582,Z4983,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5458,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3547,Z5824,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R (R Z6859 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z919,Z4695,Z7567,Z919⟩,⟨Z1794,(R Z5103 u84 84),Z1794,Z1794⟩,⟨(R Z2663 u123 123),Z5570,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z4103,(R Z6993 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z4818,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u7 Z1148 7)⟩,⟨Z1963,(R Z5183 u84 84),Z1963,Z1963⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5653,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z544,Z4348,(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),Z544⟩,⟨(R Z1366 u28 28),(R Z4909 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2126 121),Z5283,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z5748,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),Z4518,Z7311,(R u71 Z748 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5000,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2438,Z5477,Z2438,Z2438⟩,⟨Z3616,Z5850,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,(R Z3978 u84 84),(R Z6889 u74 74),Z163⟩,⟨Z982,Z4740,(R (R Z7619 u44 44) u108 108),Z982⟩,⟨Z1831,(R Z5120 u84 84),Z1831,Z1831⟩,⟨(R Z2717 u84 84),Z5592,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4150 u84 84),(R Z7041 u74 74),(R u7 Z344 7)⟩,⟨Z1193,Z4839,(R (R Z7814 u44 44) u108 108),Z1193⟩,⟨(R u71 Z2016 71),Z5220,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z5677,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4395,Z7203,(R (R Z595 u74 74) u108 108)⟩,⟨Z1426,Z4928,Z1426,Z1426⟩,⟨Z2226,Z5304,Z2226,Z2226⟩,⟨Z3434,Z5772,Z3434,Z3434⟩⟩,⟨⟨Z790,Z4560,(R (R Z7407 u44 44) u108 108),Z790⟩,⟨(R u1 Z1672 1),Z5021,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5499,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3691,Z6726,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,Z6782,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4614,(R (R Z7479 u44 44) u108 108),(R u1 Z814 1)⟩,⟨Z1739,Z5052,Z1739,Z1739⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5533,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z263,Z4024,Z6923,Z263⟩,⟨Z1075,(R Z4764 u84 84),(R (R (R Z7683 u44 44) u52 52) u108 108),Z1075⟩,⟨Z1877,(R Z5142 u84 84),Z1877,Z1877⟩,⟨(R u126 (R u118 Z2807 118) 126),Z5617,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4200,(R Z7075 u74 74),(R u65 Z428 65)⟩,⟨(R Z1231 u84 84),Z4866,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2064,Z5245,Z2064,Z2064⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z5710,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z653,Z4451,Z7262,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z4967,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5441,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3515,Z5804,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,Z6820,(R u1 Z36 1)⟩,⟨Z877,Z4654,Z7513,Z877⟩,⟨Z1761,(R Z5088 u84 84),Z1761,Z1761⟩,⟨Z2640,Z5551,Z2640,Z2640⟩⟩,⟨⟨Z297,Z4073,Z6950,Z297⟩,⟨Z1114,Z4801,(R (R (R Z7737 u28 28) u44 44) u108 108),Z1114⟩,⟨Z1928,(R Z5165 u84 84),Z1928,Z1928⟩,⟨(R u127 Z2856 127),Z5635,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z503,Z4318,(R (R Z7126 u52 52) u74 74),Z503⟩,⟨(R u90 Z1316 90),Z4891,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2083,Z5268,Z2083,Z2083⟩,⟨Z3339,Z5730,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),Z4487,Z7293,(R u7 Z719 7)⟩,⟨(R u127 Z1589 127),Z4987,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,Z5462,Z2401,Z2401⟩,⟨Z3575,Z5829,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3881,Z6869,(R Z87 u74 74)⟩,⟨Z935,Z4700,(R Z7578 u28 28),Z935⟩,⟨Z1802,(R Z5107 u84 84),Z1802,Z1802⟩,⟨Z2694,Z5575,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R (R Z7005 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z4822,(R (R Z7772 u44 44) u108 108),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5188 u84 84),Z1977,Z1977⟩,⟨(R u118 Z2907 118),Z5660,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z548,Z4358,Z7175,Z548⟩,⟨Z1375,(R Z4913 u84 84),Z1375,Z1375⟩,⟨(R u46 Z2141 46),Z5288,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3388,Z5758,Z3388,Z3388⟩⟩,⟨⟨Z764,Z4530,(R Z7333 u28 28),Z764⟩,⟨Z1638,Z5006,Z1638,Z1638⟩,⟨(R u127 Z2443 127),Z5483,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3632,Z5858,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z3989,(R Z6895 u74 74),Z185⟩,⟨Z1025,Z4745,(R (R (R Z7628 u44 44) u52 52) u108 108),Z1025⟩,⟨Z1848,(R Z5124 u84 84),Z1848,Z1848⟩,⟨Z2738,Z5599,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z364 71),(R Z4158 u84 84),(R (R Z7051 u52 52) u74 74),(R u71 Z364 71)⟩,⟨Z1200,Z4844,(R (R Z7827 u44 44) u108 108),Z1200⟩,⟨(R u71 Z2022 71),Z5227,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z5683,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4408,Z7216,Z599⟩,⟨(R u90 Z1433 90),Z4932,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5420,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3446,Z5779,Z3446,Z3446⟩⟩,⟨⟨Z796,Z4570,(R Z7421 u52 52),Z796⟩,⟨(R u65 Z1695 65),Z5029,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z5506,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,(R Z6733 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z6794,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4628,Z7489,(R u65 Z840 65)⟩,⟨Z1746,(R Z5060 u84 84),Z1746,Z1746⟩,⟨(R u118 Z2593 118),Z5537,(R u118 Z2593 118),(R u118 Z2593 118)⟩⟩,⟨⟨Z269,Z4036,(R (R Z6928 u44 44) u108 108),Z269⟩,⟨Z1082,Z4770,(R (R Z7695 u28 28) u52 52),Z1082⟩,⟨Z1902,(R Z5146 u84 84),Z1902,Z1902⟩,⟨(R u126 (R u118 Z2815 118) 126),Z5621,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z444,Z4208,(R (R Z7080 u52 52) u74 74),Z444⟩,⟨(R u57 Z1248 57),Z4877,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,Z5252,Z2070,Z2070⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5714,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,Z4458,(R (R Z7268 u44 44) u108 108),Z663⟩,⟨Z1553,Z4972,Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z5446,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z5811,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,Z6836,(R u1 Z40 1)⟩,⟨(R Z888 u26 26),Z4662,(R (R Z7529 u28 28) u52 52),(R Z888 u26 26)⟩,⟨Z1770,(R Z5092 u84 84),Z1770,Z1770⟩,⟨Z2646,Z5557,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z319 71),Z4080,(R Z6969 u52 52),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z4809,(R (R Z7746 u28 28) u52 52),(R Z1123 u94 94)⟩,⟨Z1937,(R Z5170 u84 84),Z1937,Z1937⟩,⟨(R u127 Z2862 127),Z5640,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z515,Z4328,(R Z7146 u74 74),Z515⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z4896,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2105,Z5272,Z2105,Z2105⟩,⟨Z3353,Z5735,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z4494,Z7298,(R u7 Z725 7)⟩,⟨(R u127 Z1597 127),Z4992,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2429,Z5468,Z2429,Z2429⟩,⟨Z3593,Z5835,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R Z6876 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4722,(R Z7586 u52 52),Z943⟩,⟨Z1814,(R Z5111 u84 84),Z1814,Z1814⟩,⟨Z2700,Z5581,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),(R Z4130 u84 84),(R Z7025 u52 52),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z4828,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5211,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,Z5665,Z2914,Z2914⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4372,(R (R Z7184 u44 44) u108 108),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1389 u123 123),(R Z4918 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5293,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3415,Z5763,Z3415,Z3415⟩⟩,⟨⟨Z775,Z4540,(R (R Z7366 u44 44) u108 108),Z775⟩,⟨(R (R Z1654 u94 94) u128 128),Z5010,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2454,Z5488,Z2454,Z2454⟩,⟨Z3647,(R Z6713 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3994,Z6903,(R Z191 u84 84)⟩,⟨Z1044,Z4749,(R (R Z7639 u44 44) u108 108),Z1044⟩,⟨Z1857,(R Z5129 u84 84),Z1857,Z1857⟩,⟨(R (R Z2744 u54 54) u61 61),Z5603,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4166 u84 84),(R Z7056 u74 74),(R u71 Z368 71)⟩,⟨Z1205,Z4849,(R (R Z7843 u44 44) u108 108),Z1205⟩,⟨Z2036,Z5232,Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z5688,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,Z4422,Z7227,Z628⟩,⟨Z1447,Z4953,Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z5425,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3471,Z5784,Z3471,Z3471⟩⟩,⟨⟨Z800,Z4582,Z7437,Z800⟩,⟨(R u65 Z1703 65),Z5033,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z5514,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z6748,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R Z6804 u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4634,(R Z7499 u52 52),(R u65 Z849 65)⟩,⟨Z1752,(R Z5064 u84 84),Z1752,Z1752⟩,⟨Z2602,Z5542,Z2602,Z2602⟩⟩,⟨⟨Z288,(R Z4050 u84 84),Z6937,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z4774,(R Z7716 u52 52),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1914,(R Z5151 u84 84),Z1914,Z1914⟩,⟨Z2825,Z5626,Z2825,Z2825⟩⟩,⟨⟨Z462,Z4224,(R Z7095 u74 74),Z462⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4881,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2075,Z5259,Z2075,Z2075⟩,⟨Z3318,Z5719,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4470,Z7278,(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1559,Z4977,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5452,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3531,Z5819,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R (R Z6846 u28 28) u52 52),(R u1 Z44 1)⟩,⟨(R u90 Z908 90),Z4675,(R (R Z7548 u44 44) u108 108),(R u90 Z908 90)⟩,⟨Z1787,(R Z5097 u84 84),Z1787,Z1787⟩,⟨Z2655,Z5566,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4092,(R Z6980 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z4814,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 Z1137 7)⟩,⟨(R u118 Z1956 118),(R Z5176 u84 84),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2869 127),Z5645,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z538,Z4338,(R Z7158 u74 74),Z538⟩,⟨(R Z1362 u28 28),(R Z4904 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2119 121),Z5277,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z5741,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),Z4506,(R (R Z7303 u44 44) u108 108),(R u71 Z740 71)⟩,⟨Z1614,Z4996,Z1614,Z1614⟩,⟨(R u127 Z2433 127),Z5473,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3611,Z5841,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R Z6883 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),Z4736,(R Z7603 u52 52),(R Z968 u84 84)⟩,⟨Z1818,(R Z5116 u84 84),Z1818,Z1818⟩,⟨Z2709,Z5588,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z340 7),(R Z4142 u84 84),(R (R Z7033 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1177,Z4834,(R (R Z7808 u44 44) u108 108),Z1177⟩,⟨(R u71 Z2007 71),Z5216,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2923,Z5670,Z2923,Z2923⟩⟩,⟨⟨Z580,Z4390,Z7195,Z580⟩,⟨(R Z1393 u123 123),Z4924,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2207,Z5298,Z2207,Z2207⟩,⟨Z3425,Z5768,Z3425,Z3425⟩⟩,⟨⟨Z784,Z4548,Z7398,Z784⟩,⟨Z1659,Z5016,Z1659,Z1659⟩,⟨Z2489,Z5494,Z2489,Z2489⟩,⟨Z3658,Z6719,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,Z6911,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z4755 u84 84),(R (R Z7650 u28 28) u52 52),Z1058⟩,⟨(R Z1866 u108 108),(R Z5133 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2757,Z5608,Z2757,Z2757⟩⟩,⟨⟨Z387,(R Z4174 u84 84),(R Z7063 u74 74),Z387⟩,⟨Z1212,Z4854,(R (R (R Z7851 u44 44) u52 52) u108 108),Z1212⟩,⟨Z2044,Z5237,Z2044,Z2044⟩,⟨Z3071,Z5693,Z3071,Z3071⟩⟩,⟨⟨Z635,Z4432,(R Z7238 u28 28),Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z4957,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z5432,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3498,Z5791,Z3498,Z3498⟩⟩,⟨⟨Z804,Z4594,(R (R (R Z7449 u28 28) u44 44) u108 108),Z804⟩,⟨Z1713,Z5038,Z1713,Z1713⟩,⟨(R u121 Z2544 121),Z5519,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3775,(R Z6762 u52 52),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38668 ok38668)
