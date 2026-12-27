import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s35634 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704907143184412) (lf 7453232285785140805654) (lf 90117)) (node (lf 1008911880453062800) (lf 1026932871938015256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 40136939708425) (lf 7527136375461634375738) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 101165137092630) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 1116992772206690358) (lf 7231889376796291186720) (lf 221195)) (node (lf 8633913991695749628042) (lf 7527136358968959959068) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395977) (lf 8486421113790339317824) (lf 53331750395977) (lf 53331750395977)) (node (lf 761917) (lf 6493974564656153624584) (lf 761917) (lf 761917))) (node (node (lf 1204243) (lf 119855827861588) (lf 891806189405847594) (lf 1204243)) (node (lf 12550856883) (lf 7896026213243641315372) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388745191374922) (lf 9150566955237920948296) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3424567) (lf 6493929530858903093260) (lf 3424567) (lf 3424567))) (node (node (lf 6862900449933387776138) (lf 1053928081825431576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221944865) (lf 8634112148975479734316) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772442787) (lf 1080989262411497556) (lf 15772442787) (lf 15772442787)) (node (lf 3539301) (lf 828747003763834900) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 1008892087498440732) (lf 6125039693076896153626) (lf 1597575)) (node (lf 6778363941) (lf 1080983764853276696) (lf 6778363941) (lf 6778363941)) (node (lf 14027399305) (lf 8633977048683239768122) (lf 14027399305) (lf 14027399305)) (node (lf 16175161519) (lf 909820591069544490) (lf 16175161519) (lf 16175161519))) (node (node (lf 95117487743109) (lf 1053944576715079738) (lf 7453376406470775062560) (lf 95117487743109)) (node (lf 95119232770189) (lf 8633977032190565351452) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653896) (lf 8855401031261475225664) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 46730922074131) (lf 1053959969877868630) (lf 891820483057057854) (lf 46730922074131)) (node (lf 34638307581975) (lf 9150422824656682041388) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 963882476215369804) (lf 6241869853) (lf 6241869853)) (node (lf 3440961) (lf 6272613637970259607564) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663781805736230924) (lf 864791188308672536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 8486367065097252634678) (lf 14161584323) (lf 14161584323)) (node (lf 129757741613220) (lf 9150621006130030886998) (lf 129757741613220) (lf 129757741613220)) (node (lf 3252619) (lf 738671706910261268) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 918828891312324652) (lf 828753601236353050) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1117024657037197336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 8855401027962940342330) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 958547) (lf 5682263782215928414216) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 1080969472745799744) (lf 882806693040783396) (lf 1187979)) (node (lf 4228243499) (lf 1035913683047972892) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879364) (lf 9150611986836148224064) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3277079) (lf 7453277314084833198088) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279848181766) (lf 1035951068658057312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 8633977040986658373676) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843415) (lf 8412724216084984234060) (lf 1843415) (lf 1843415)) (node (lf 3211601) (lf 7305658327697637818380) (lf 3211601) (lf 3211601))) (node (node (lf 2214846487) (lf 963872580610506776) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 8633995060882726027318) (lf 125907571876035) (lf 125907571876035)) (node (lf 843849) (lf 9150666044325327929434) (lf 843849) (lf 843849)) (node (lf 3383707) (lf 936830091722735636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 918834388870463542) (lf 909811792090742810) (lf 581639)) (node (lf 58827831894059) (lf 8264961085922410414108) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301325) (lf 9150620990736868098106) (lf 121510062301325) (lf 121510062301325)) (node (lf 958549) (lf 828744803935240200) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 1080973871060746312) (lf 7674638259462424887334) (lf 3288473609)) (node (lf 106114751766673) (lf 9150593952646429409308) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134423) (lf 963880277192114248) (lf 14430134423) (lf 14430134423)) (node (lf 3244321) (lf 5682263784414951669772) (lf 3244321) (lf 3244321))) (node (node (lf 1261025489527668744) (lf 1117019160754192486) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4094124061) (lf 1080958476085788716) (lf 4094124061) (lf 4094124061)) (node (lf 15101304993) (lf 1035945568885194836) (lf 15101304993) (lf 15101304993)) (node (lf 3473755) (lf 7305793435686459179020) (lf 3473755) (lf 3473755))) (node (node (lf 35736342700049) (lf 1053947873035026456) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687883331) (lf 9150566945342316298294) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355992207901063921738) (lf 9150666049822886068324) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 9328820248) (lf 6493974572352735019030) (lf 9328820248) (lf 9328820248))))) (node (node (node (node (lf 155659) (lf 837755301926486044) (lf 792716001950433302) (lf 155659)) (node (lf 6644097059) (lf 123151745450008) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 8412580091001303466042) (lf 5436416069) (lf 5436416069)) (node (lf 15906726117) (lf 909811794976522266) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269899) (lf 900822189384204346) (lf 7231916398394055458848) (lf 1269899)) (node (lf 33538124898341) (lf 8412580074508629049372) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901350691461298487368) (lf 981890277923520576) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3162371) (lf 7305631303900850290696) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 125353386082388) (lf 7453376411968333201450) (lf 5570256915)) (node (lf 12550824083) (lf 8855256905078282829868) (lf 12550824083) (lf 12550824083)) (node (lf 14832853203) (lf 8855446071655795523656) (lf 14832853203) (lf 14832853203)) (node (lf 3440955) (lf 6051225687487578062860) (lf 3440955) (lf 3440955))) (node (node (lf 8043618172539877081226) (lf 864785690750451736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187618913386528) (lf 9150638997438796218412) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6778806341) (lf 1117019159478976596) (lf 6778806341) (lf 6778806341)) (node (lf 3457387) (lf 7453178241490100633620) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 1035913685262712860) (lf 720660606935629850) (lf 1335443)) (node (lf 11611185285) (lf 1053965465221333016) (lf 11611185285) (lf 11611185285)) (node (lf 58829040083011) (lf 8265060181606887161914) (lf 58829040083011) (lf 58829040083011)) (node (lf 1925295) (lf 5460866824533992112136) (lf 1925295) (lf 1925295))) (node (node (lf 112710479093893) (lf 900825487650652224) (lf 6494001601647080685604) (lf 112710479093893)) (node (lf 130304007577741) (lf 7896125283639350624284) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898621072) (lf 8486484164185122619456) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3326221) (lf 7305658325498614562824) (lf 3326221) (lf 3326221))) (node (node (lf 46731190509573) (lf 1117010364661170262) (lf 936857579513495614) (lf 46731190509573)) (node (lf 101717107957927) (lf 7896071249239915102252) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 1035940071327039564) (lf 6241820749) (lf 6241820749)) (node (lf 3178821) (lf 7231844329804901122060) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 963870381587218456) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 7527172402059630149686) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 8412724223781565628506) (lf 15504007335) (lf 15504007335)) (node (lf 3449251) (lf 747678906165018644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 1026915282369413164) (lf 7453232287984164061210) (lf 13221568645)) (node (lf 2617548809) (lf 7527046286976412385308) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921869) (lf 9150566947541339553850) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 6493920521460625080328) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 918844284206678088) (lf 936838887815757860) (lf 1302667)) (node (lf 1450159) (lf 8265105201110486532124) (lf 1450159) (lf 1450159)) (node (lf 12544308438262509764628) (lf 8855491103254022799424) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3522841) (lf 909828288926007304) (lf 3522841) (lf 3522841))) (node (node (lf 118209782210711) (lf 1117015861950873696) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 7896125292435443646508) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761439) (lf 9150593979034708475980) (lf 1761439) (lf 1761439)) (node (lf 3391829) (lf 765688906628022284) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 1035930175722176536) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1035927976699134006) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121000009) (lf 9150612004428334268512) (lf 8121000009) (lf 8121000009)) (node (lf 85770966892568) (lf 7674755343157132083220) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1630343) (lf 981884783385329718) (lf 6272631663363885400096) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 9150404801462079504412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 7527172407557188288576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 7453160220494521352200) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 112159514853452) (lf 909818389160509478) (lf 5436219409)) (node (lf 864788446912544912) (lf 9150611967044938924060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950551) (lf 1035937872303784008) (lf 16711950551) (lf 16711950551)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 1117024658043895920) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8855401020266358947884) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1008926169741606996) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 6124994653782087483412) (lf 3375457) (lf 3375457))) (node (node (lf 87046200935750735069642768) (lf 109956800512024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 9150593966940080570422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 9150666053121420951658) (lf 15906726059) (lf 15906726059)) (node (lf 123154362794008) (lf 7453205264187376533526) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1106053) (lf 900805696709787676) (lf 101165136592918) (lf 1106053)) (node (lf 15235063971) (lf 136347495596056) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 9150449853951027707962) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177933) (lf 101165808132128) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217707533) (lf 963872584167505978) (lf 101165807681568) (lf 42334217707533)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 1053947873035190336) (lf 123709085556937) (lf 123709085556937)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 131950455947348) (lf 882802288551772208) (lf 14161191059)) (node (lf 12416491669) (lf 7527109346167288709164) (lf 12416491669) (lf 12416491669)) (node (lf 14698569883) (lf 8855464086054305038408) (lf 14698569883) (lf 14698569883)) (node (lf 3162431) (lf 828747003226963980) (lf 3162431) (lf 3162431))) (node (node (lf 33537319477275) (lf 963864884028997656) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953452704) (lf 8264979114614571089974) (lf 12953452704) (lf 12953452704)) (node (lf 130307497681093) (lf 8486484176279750525014) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408241) (lf 6272613642368306118676) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 1080949681804935196) (lf 7674566195271317061658) (lf 1089541)) (node (lf 1026915284114751620) (lf 1053967664244621336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 981886979388637242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7583965233) (lf 6124949611188743929864) (lf 7583965233) (lf 7583965233))) (node (node (lf 7526974222789667537028) (lf 963875882433953856) (lf 7453232293481722200100) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 8486421093999130017820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 8412724209487914467392) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 828755799051681800) (lf 3260687) (lf 3260687))) (node (node (lf 10537312389) (lf 1035947770391609434) (lf 10537312389) (lf 10537312389)) (node (lf 101167352135830) (lf 8486367059599694495788) (lf 101167352135830) (lf 101167352135830)) (node (lf 14832853197) (lf 8043744298613848326220) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 6272631652368769122316) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 1035927976698888216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 8486403093894271664182) (lf 1613893) (lf 1613893)) (node (lf 7584145509) (lf 8486529214475047567450) (lf 7584145509) (lf 7584145509)) (node (lf 3219847) (lf 7453250299084138692628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 765696603209416730) (lf 11074183301)) (node (lf 319497) (lf 8486276978811053899804) (lf 319497) (lf 319497)) (node (lf 44535388872717) (lf 8855446063959214129210) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 981894678989979720) (lf 828755801064947750) (lf 1433759)) (node (lf 1450033) (lf 8265123215508996046876) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 7896125307828606435400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277083) (lf 909801896486092808) (lf 3277083) (lf 3277083))) (node (node (lf 963870386419851398) (lf 1053967666459263076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 102816351084699) (lf 8633995055385167888428) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556802080) (lf 9150611993433217990732) (lf 193520556802080) (lf 193520556802080)) (node (lf 3539285) (lf 792710504392294412) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 900825483422728216) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991345) (lf 8855491120846208843872) (lf 991345) (lf 991345)) (node (lf 100064886702104) (lf 6272586621870053474326) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 79791760533807327459983364) (lf 1026920779659116598) (lf 6494001599448057430048) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 837755298235498524) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898083468) (lf 8486403099391829803072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 206716307161204) (lf 6272586614173472079880) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940557) (lf 1026932874555457612) (lf 7674755353052736733222) (lf 14026940557)) (node (lf 1080969475564880016) (lf 8855491083462813499420) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15034138824) (lf 8412679177889687191624) (lf 15034138824) (lf 15034138824)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 864776894657298456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 8412724198492798189612) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 1117012562409111636) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 675621312126959636) (lf 3490145) (lf 3490145))) (node (node (lf 123705863938193) (lf 1026930672914726936) (lf 123705863938193) (lf 123705863938193)) (node (lf 963880284776317062) (lf 9150611981338590085174) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 747672313188892680) (lf 1941613) (lf 1941613)) (node (lf 126452897726488) (lf 738672806421889046) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1597573) (lf 963856091224653852) (lf 7453367393773962166294) (lf 1597573)) (node (lf 12013887651) (lf 1080981565829988376) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 8043681238323460374586) (lf 13490512009) (lf 13490512009)) (node (lf 15906480301) (lf 792724802137096230) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 1008908580441292858) (lf 936836688792502304) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 8043681221830785957916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178579089) (lf 8265105220901695832128) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211529) (lf 7305649318299359805448) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 981902375571374166) (lf 891820490707484740) (lf 12013756563)) (node (lf 12349374612) (lf 8412553061706957799468) (lf 12349374612) (lf 12349374612)) (node (lf 1810525) (lf 9150620998433449492552) (lf 1810525) (lf 1810525)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 33537319477269) (lf 1035922479140667416) (lf 33537319477269) (lf 33537319477269)) (node (lf 6644342851) (lf 7527136373262611120182) (lf 6644342851) (lf 6644342851)) (node (lf 129757741859012) (lf 8486529212276024311894) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391859) (lf 7231844334202947633172) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 837764098019508268) (lf 738675005445144602) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1080990361923141656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 1080966172667183162) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507057660081) (lf 7231754255613330292744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253969) (lf 1026926277217255488) (lf 765702100767555620) (lf 253969)) (node (lf 3288719403) (lf 963856087936303132) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 828759097586614280) (lf 3195157) (lf 3195157))) (node (node (lf 47830836387863) (lf 1117012563415990362) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 900814489111822380) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 8412697194487219961932) (lf 14832738461) (lf 14832738461)) (node (lf 3342667) (lf 6272640659568023879692) (lf 3342667) (lf 3342667))) (node (node (lf 990878240020267148) (lf 864793387331960856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 918834385179476022) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145481) (lf 8855473103149164445786) (lf 7584145481) (lf 7584145481)) (node (lf 3441021) (lf 7674638249566820237332) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1105927) (lf 864791193341919286) (lf 7453277323980437848090) (lf 1105927)) (node (lf 401417) (lf 7084369465202851627036) (lf 401417) (lf 401417)) (node (lf 121509793849541) (lf 8855464078357723643962) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 6051207670890045292552) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1026930672914726923) (lf 792724798043455526) (lf 2214731789)) (node (lf 7583834161) (lf 8412724189696705167388) (lf 7583834161) (lf 7583834161)) (node (lf 1761479) (lf 8486421118188385828936) (lf 1761479) (lf 1761479)) (node (lf 3440925) (lf 7453376393276635529224) (lf 3440925) (lf 3440925))) (node (node (lf 18143619768329) (lf 1117018061242564708) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 1008900880974118956) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101304993) (lf 8855491109851092566092) (lf 15101304993) (lf 15101304993)) (node (lf 3490135) (lf 909828289194442764) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293663) (lf 981890277923356696) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 8855473108646722584676) (lf 59930565173323) (lf 59930565173323)) (node (lf 109960223064088) (lf 7674539171474529533974) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 109960357789828) (lf 1053942377423388726) (lf 7453232291282698944544) (lf 109960357789828)) (node (lf 6862972516324592599178) (lf 8486340029205837201436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 918839882737614912) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 7453178234893030866952) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 1117004866834595916) (lf 7453277332776530870314) (lf 11879587985)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 16644833480) (lf 8412697192288196706376) (lf 16644833480) (lf 16644833480)) (node (lf 3457325) (lf 5682272791614206427148) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 963856087935844376) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 8486529189186280128556) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 1080987063388209236) (lf 15772475619) (lf 15772475619)) (node (lf 3391845) (lf 6051225691885624573972) (lf 3391845) (lf 3391845))) (node (node (lf 1008894837821505680) (lf 1117002666804314136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035945575395639430) (lf 8855491097756464660534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742765) (lf 891787500862357512) (lf 7315742765) (lf 7315742765)) (node (lf 131950455947288) (lf 6494001593950499291158) (lf 131950455947288) (lf 131950455947288)))))) (node (node (node (node (node (lf 155653) (lf 819740903148535836) (lf 7674593214670058078230) (lf 155653)) (node (lf 1335331) (lf 1053954470104891416) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 864793388674187322) (lf 5436416071) (lf 5436416071)) (node (lf 7315693613) (lf 909809595953266710) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 1116992772475125814) (lf 7453250305681208459296) (lf 352267)) (node (lf 1417261) (lf 864776895999770652) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8855355995265201438784) (lf 62128917192781) (lf 62128917192781)) (node (lf 14020074998952721350716) (lf 828750301493461000) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1543675923) (lf 119856096297044) (lf 909820588183765034) (lf 1543675923)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 12765696388745191374874) (lf 8412724213885960978504) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3522871) (lf 7231799293808627335180) (lf 3522871) (lf 3522871))) (node (node (lf 8043492070650799079562) (lf 1080949679992307736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047702576) (lf 8855473077860397006892) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8634112179769926238370) (lf 1117018059967332436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359083) (lf 693635710636474388) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 1008892087766876188) (lf 6272613645666841002010) (lf 1204363)) (node (lf 11611185315) (lf 1117012562409111576) (lf 11611185315) (lf 11611185315)) (node (lf 936859236700815496) (lf 8855337977568157040698) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1974503) (lf 101166881873968) (lf 1974503) (lf 1974503))) (node (node (lf 95118293082253) (lf 1080966174479351866) (lf 7674737335355692335136) (lf 95118293082253)) (node (lf 130303739125925) (lf 8855337961075482624028) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229187940496) (lf 9150548936441364922432) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509587) (lf 1080981567373705302) (lf 909834881834975294) (lf 46731190509587)) (node (lf 11437512784544503578662) (lf 7379562415175108132908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 981896874993287244) (lf 6510321749) (lf 6510321749)) (node (lf 3506497) (lf 6493974566855176880140) (lf 3506497) (lf 3506497))) (node (node (lf 88521223397525) (lf 900819985864507416) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8633941017687197483062) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8855491115348650704982) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 7453223277486374420500) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 94567328809004) (lf 747682204699901978) (lf 9463472261)) (node (lf 1035927981531652230) (lf 6862963500321660567580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 9150548933142830039098) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 5903624711100845686792) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 1080969473014235200) (lf 882795691482005540) (lf 1187975)) (node (lf 4228243495) (lf 1080949679992766492) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 8634112159970596012096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3293463) (lf 101164197068808) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279781031942) (lf 1053965467436007520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 8855337969871575646252) (lf 1531963) (lf 1531963)) (node (lf 1843359) (lf 8486511192379956658252) (lf 1843359) (lf 1843359)) (node (lf 3244369) (lf 7453232280287582666764) (lf 3244369) (lf 3244369))) (node (node (lf 4228128799) (lf 981886979388424216) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 9150503894947532996662) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121098341) (lf 8486529217773582450784) (lf 8121098341) (lf 8121098341)) (node (lf 85771235328007) (lf 7453367392674450538516) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1122439) (lf 100064618512438) (lf 936833390257618970) (lf 1122439)) (node (lf 58827831861283) (lf 8412535038512355262492) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323533) (lf 8855491099955487916090) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 675614715057192968) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1117002667811340360) (lf 891813892429758502) (lf 5435957257)) (node (lf 132504104607917) (lf 8486529180390187106332) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 981894675970031688) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277089) (lf 5903624713299868942348) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 1080992562758418538) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 1116987273641623596) (lf 4362575917) (lf 4362575917)) (node (lf 123709890896033) (lf 1053959967663112276) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490139) (lf 7674755338759085572108) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293657) (lf 1080969471201902616) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687948871) (lf 8412724203990356328502) (lf 56630687948871) (lf 56630687948871)) (node (lf 13355992207901063921706) (lf 8855491124144743727206) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 117656804573208) (lf 828750302432985110) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 286739) (lf 864776899422322716) (lf 7305703369191469744150) (lf 286739)) (node (lf 11208532131) (lf 125351037141016) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8486367067296275890234) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 747685507328426016) (lf 15906726093) (lf 15906726093))) (node (node (lf 1400971) (lf 918836587625283642) (lf 7305703374689027883040) (lf 1400971)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 1008911876090396736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7453205256490795139080) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 125353654517844) (lf 7674755355251759988778) (lf 10134659219)) (node (lf 12416606373) (lf 9150404810258172526636) (lf 12416606373) (lf 12416606373)) (node (lf 14832853195) (lf 9150593976835685220424) (lf 14832853195) (lf 14832853195)) (node (lf 3473723) (lf 6125012663782550487052) (lf 3473723) (lf 3473723))) (node (node (lf 1286173) (lf 900814488306286616) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 9150666019036560490540) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 1080992560946430036) (lf 7315693637) (lf 7315693637)) (node (lf 3506539) (lf 7674539170375017906196) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 1035913685531148316) (lf 7231844337501482516506) (lf 1597587)) (node (lf 15369347237) (lf 1080987063388209176) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 8412634134196832010298) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892527) (lf 5534653800828964536328) (lf 1892527) (lf 1892527))) (node (node (lf 112711552835717) (lf 918839886428602432) (lf 828753601907441700) (lf 112711552835717)) (node (lf 130303739076749) (lf 8043699236229295472668) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 8634058116775067467840) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 7453232278088559411208) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 1008926172627337306) (lf 936859778536783934) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 8043645201829859950636) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1053954470104957004) (lf 6241820701) (lf 6241820701)) (node (lf 3195205) (lf 7305631306099873546252) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 981884780365135896) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 8043681236124437119030) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 8486511200076538052698) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506553) (lf 7305658332095684329492) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 1035922481624170540) (lf 7674593216869081333786) (lf 10000375941)) (node (lf 319525) (lf 774704903452196892) (lf 319525) (lf 319525)) (node (lf 59928551710789) (lf 8412724206189379584058) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 828743704423596040) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 918844284475113544) (lf 7305793448880598712356) (lf 1433739)) (node (lf 11745452199) (lf 8412679153700431380508) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 9150639008433912496192) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 936849886690279432) (lf 3162395) (lf 3162395))) (node (node (lf 819742003734659206) (lf 1117015862219309152) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558541550665770) (lf 8265060173910305767468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123159933796510) (lf 8486529206778466173004) (lf 123159933796510) (lf 123159933796510)) (node (lf 3424597) (lf 7231889365801174908940) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 1053944574500093976) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 1053942375477051446) (lf 125907840311429) (lf 125907840311429)) (node (lf 991333) (lf 8634112177562782056544) (lf 991333) (lf 991333)) (node (lf 85771235328024) (lf 5903651740395191353366) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1122313) (lf 981884783653765174) (lf 6493992592248802672672) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 7084387479601361141788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 900825484228100160) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798647) (lf 7674521149379438624776) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 981896878281670732) (lf 7305793449980110340134) (lf 9731940489)) (node (lf 1080969475564880044) (lf 8634112140179386712092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711868617) (lf 1053952271081701448) (lf 16711868617) (lf 16711868617)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1117024658312331376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 9150548925446248644652) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 1026940568519524436) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 6272568606372032331796) (lf 3408225) (lf 3408225))) (node (node (lf 106113677910173) (lf 963880277192015896) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007083520195) (lf 8486529194683838267446) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442795) (lf 675614718748180488) (lf 15772442795) (lf 15772442795)) (node (lf 123154631229464) (lf 6125057705276382412822) (lf 123154631229464) (lf 123154631229464))))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 909828289865531414) (lf 1138821)) (node (lf 11476983971) (lf 1008923970718318616) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 7527172404258653405242) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 792723702222815268) (lf 16175177901) (lf 16175177901))) (node (node (lf 42333143932933) (lf 981886982677020730) (lf 909828290536620064) (lf 42333143932933)) (node (lf 33538124849165) (lf 7527172387765978988572) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579145) (lf 1080969471202066496) (lf 132505178579145) (lf 132505178579145)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 131950724382804) (lf 909823886718648368) (lf 10403111059)) (node (lf 12349489316) (lf 837764094328520748) (lf 12349489316) (lf 12349489316)) (node (lf 14698504347) (lf 9150611991234194735176) (lf 14698504347) (lf 14698504347)) (node (lf 3211583) (lf 693631312589963276) (lf 3211583) (lf 3211583))) (node (node (lf 15944730714125) (lf 981879282806915096) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115221553312) (lf 8855274924974350483510) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307497681061) (lf 8634058128869695373398) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457393) (lf 6493974571253223391252) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 1116978478555529244) (lf 6125057707475405668378) (lf 872488965)) (node (lf 1368103) (lf 1080989262411497496) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 1008908577555513402) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792527724592) (lf 6272523563778688778248) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 7527046280383705464964) (lf 981890281211904064) (lf 7674593222366639472676) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 8633995046589074866204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 8486511185782886891584) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 765686707604766728) (lf 3293455) (lf 3293455))) (node (node (lf 85771907383428) (lf 1053962168901124186) (lf 85771907383428) (lf 85771907383428)) (node (lf 828762948696850582) (lf 8855301941074556616748) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853149) (lf 8855401037858544992332) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 6493992581253686394892) (lf 3260743) (lf 3260743))) (node (node (lf 720662262378037388) (lf 1053942375476805656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412128323) (lf 8633977046484216512566) (lf 46734412128323) (lf 46734412128323)) (node (lf 8121016421) (lf 8634103167064992415834) (lf 8121016421) (lf 8121016421)) (node (lf 3375485) (lf 792714902438805524) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 837769595309211702) (lf 7453250302382673575962) (lf 13221666949)) (node (lf 3288637449) (lf 8633850931400998748188) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939107644646129676) (lf 9150593969139103825978) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 7674512142180183867400) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 783713206245867654) (lf 1008916276754251848) (lf 765703200279183398) (lf 783713206245867654)) (node (lf 4362477613) (lf 8412697168098940895260) (lf 4362477613) (lf 4362477613)) (node (lf 1761491) (lf 8043699260418551283784) (lf 1761491) (lf 1761491)) (node (lf 3293467) (lf 7305793433487435923464) (lf 3293467) (lf 3293467))) (node (node (lf 7896026205551422750854) (lf 1080989263955099748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550815914) (lf 8855355984270085161004) (lf 12550815914) (lf 12550815914)) (node (lf 1585320401323032608) (lf 8634112166567665778764) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359063) (lf 7231916387398939181068) (lf 3359063) (lf 3359063))) (node (node (lf 1302683) (lf 918839882200645656) (lf 1302683) (lf 1302683)) (node (lf 1026930679425286276) (lf 8412679167994082541622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 925769) (lf 9150639026026098540640) (lf 925769) (lf 925769)) (node (lf 102263641554968) (lf 6493947550754970746902) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 79174032212100) (lf 1026920779927552054) (lf 828753601639006240) (lf 79174032212100)) (node (lf 129205167038635) (lf 8043618171436002656284) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 8633977051981774651456) (lf 5436465227) (lf 5436465227)) (node (lf 2039992) (lf 828747002958528520) (lf 2039992) (lf 2039992))) (node (node (lf 10805715081) (lf 1035940073541779532) (lf 828759099868315690) (lf 10805715081)) (node (lf 1080969475564863632) (lf 9150638988642703196188) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16644833494) (lf 8486466154184659615816) (lf 16644833494) (lf 16644833494)) (node (lf 3375405) (lf 7305577262904345001996) (lf 3375405) (lf 3375405))) (node (node (lf 87421711769747) (lf 900805692213133336) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 8634085127377715462188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772459235) (lf 1026943867054456916) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454621) (lf 1035937872303685656) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 8634112154473037873206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194667) (lf 792708309060026376) (lf 7584194667) (lf 7584194667)) (node (lf 126453166161944) (lf 7453223278585886048278) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 1138823) (lf 963856091493089308) (lf 7674728322658879438870) (lf 1138823)) (node (lf 15235113123) (lf 1117010363385823256) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 8265042167208377647162) (lf 14027399365) (lf 14027399365)) (node (lf 8855504637150434525356) (lf 792727000757698602) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000833945388945089052676) (lf 1026922978682372154) (lf 7305793446681575456800) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 8265042150715703230492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353737) (lf 8412679173491640680512) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227913) (lf 7453223270889304653832) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 909834889216999492) (lf 14161240211)) (node (lf 1499191) (lf 8486340038001930223660) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 8855491107652069310536) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 7674539165976971395084) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 1053936877918584856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 864791189650931766) (lf 5033746499) (lf 5033746499)) (node (lf 129757741858980) (lf 8855464093750886432854) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424627) (lf 7305631310497920057364) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 7453223280784909303834) (lf 1409392645)) (node (lf 127005875298467) (lf 1117019159478976536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053954476615417994) (lf 1116994970223018042) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506990543024) (lf 7305541231908302716936) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 385041) (lf 1026926277485690944) (lf 7453250307880231714852) (lf 385041)) (node (lf 3288719399) (lf 981870486714220572) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8486529200181396406336) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 792708305369038856) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 1117012563684425818) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 8043681230626878980140) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197264028) (lf 8634058123372137234508) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3457357) (lf 6494001588452941152268) (lf 3457357) (lf 3457357))) (node (node (lf 990879889489035404) (lf 900822184887795736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 8265060179407863906358) (lf 55531042086981) (lf 55531042086981)) (node (lf 925799) (lf 9150621008329054142554) (lf 925799) (lf 925799)) (node (lf 3473789) (lf 909828289731313684) (lf 3473789) (lf 3473789)))) (node (node (node (lf 73735) (lf 900819990092513334) (lf 882806692369694746) (lf 73735)) (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 9150611983537613340730) (lf 121510062301381) (lf 121510062301381)) (node (lf 15168323762) (lf 6124994647185017716744) (lf 15168323762) (lf 15168323762))) (node (node (lf 3288473613) (lf 1026930675532202056) (lf 7231916401692590342182) (lf 3288473613)) (node (lf 106114751783085) (lf 8486511165991677591580) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761431) (lf 8633995070778330677320) (lf 1761431) (lf 1761431)) (node (lf 3522845) (lf 7674737322161552801800) (lf 3522845) (lf 3522845))) (node (node (lf 18143619751945) (lf 1053968765970890854) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 1026915279752036396) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843409) (lf 9150639015030982262860) (lf 1843409) (lf 1843409)) (node (lf 3359067) (lf 936849886958714892) (lf 3359067) (lf 3359067))) (node (node (lf 35736342732825) (lf 1008911876090232856) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 9150548930943806783542) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930565173291) (lf 9150621013826612281444) (lf 59930565173291) (lf 59930565173291)) (node (lf 112159246352408) (lf 6051252714582900473878) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 109960827576454) (lf 1053942377691824182) (lf 7674593220167616217120) (lf 109960827576454)) (node (lf 8633859947400709554314) (lf 8855274910680699322396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 8043699256020504772672) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007709) (lf 6051252706886319079432) (lf 1007709) (lf 1007709))) (node (node (lf 14027071633) (lf 1117004867103031372) (lf 909828291207708714) (lf 14027071633)) (node (lf 1532083) (lf 7379517379178834346028) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 8486484168583169130568) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861))) (node (node (lf 120407060603027) (lf 981870486713761816) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8634103141776224976940) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1117015860944044116) (lf 15504007363) (lf 15504007363)) (node (lf 3424613) (lf 6125012668180596998164) (lf 3424613) (lf 3424613))) (node (node (lf 1008911880453079196) (lf 112155823800344) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 9150639002936354357302) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 909801899371872264) (lf 7584194661) (lf 7584194661)) (node (lf 131950724382744) (lf 828753600967917590) (lf 131950724382744) (lf 131950724382744)))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 6494019608349008805910) (lf 286725)) (node (lf 2885984291) (lf 1080976068271767576) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 7896071256936496496698) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 765696606900404250) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 864793392365174842) (lf 7674611234566125731872) (lf 614411)) (node (lf 26941055131685) (lf 7896071240443822080028) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 9150503900445091135552) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941725) (lf 720650711330979848) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 123154362794068) (lf 936842186350641194) (lf 1812111379)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388745191309338) (lf 8486511190180933402696) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3359035) (lf 7453160222693544607756) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 1116978477548142616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187619047702560) (lf 9150620983040286703660) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876069) (lf 1053968763756265556) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 7231817312605183361044) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 1026906486007955484) (lf 6493974574551758274586) (lf 1335435)) (node (lf 125905692565667) (lf 1026943867054456856) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 1974447) (lf 96764875489328) (lf 1974447) (lf 1974447))) (node (node (lf 112710479126669) (lf 1116994971229945914) (lf 7674755349754201849888) (lf 112710479126669)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823225868432) (lf 8265123235300205346880) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3260685) (lf 747672309095251976) (lf 3260685) (lf 3260685))) (node (node (lf 46731190542357) (lf 1080981567642140758) (lf 936856480001851454) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 7527136367765052981292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 1008918473160163404) (lf 6510321741) (lf 6510321741)) (node (lf 3522881) (lf 828750301761896460) (lf 3522881) (lf 3522881))) (node (node (lf 86322065875085) (lf 918834384642424856) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 8855301946572114755638) (lf 13624729795) (lf 13624729795)) (node (lf 6912794663) (lf 9150639020528540401750) (lf 6912794663) (lf 6912794663)) (node (lf 3408249) (lf 6272640663966070390804) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 981879286095626284) (lf 7231871359099246788634) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 7084324429206577840156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8265123232001670463546) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 6124985639985762959368) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 891802890870964260) (lf 1302673)) (node (lf 11879702699) (lf 1116978477548601372) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 8855473088855513284672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326231) (lf 882806691161735176) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488019) (lf 1080987064931844192) (lf 100615985488019) (lf 100615985488019)) (node (lf 33539064422427) (lf 9150485875051465343020) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794263) (lf 8634085144969901506636) (lf 1794263) (lf 1794263)) (node (lf 3342673) (lf 6494019602851450667020) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 1008908577555300376) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1008906378532257846) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584129097) (lf 8634103170363527299168) (lf 7584129097) (lf 7584129097)) (node (lf 85770966892555) (lf 7674728321559367811092) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1237127) (lf 100064886947894) (lf 7674755346455666966554) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 8633895967397272535068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 9150639005135377612858) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 7231799291609604079624) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1117002668079775816) (lf 909828290939273254) (lf 3288604689)) (node (lf 132503030833297) (lf 8634103132980131954716) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430036119) (lf 1008916274136907848) (lf 14430036119) (lf 14430036119)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 1117021359509012586) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362575901) (lf 8486466138791496826924) (lf 4362575901) (lf 4362575901)) (node (lf 15101206689) (lf 1080981565829988436) (lf 15101206689) (lf 15101206689)) (node (lf 3539291) (lf 5682272796012252938260) (lf 3539291) (lf 3539291))) (node (node (lf 53330676293649) (lf 1116998268757737496) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 8486511180285328752694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992207901063725098) (lf 9150639029324633423974) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 119855827861528) (lf 720658407912374294) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 548883) (lf 864776899690758172) (lf 7453277321781414592534) (lf 548883)) (node (lf 11476967587) (lf 128649974677528) (lf 11476967587) (lf 11476967587)) (node (lf 4899512329) (lf 8633941019886220738618) (lf 4899512329) (lf 4899512329)) (node (lf 15906726061) (lf 792721503199559712) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 918836587893719098) (lf 7453277327278972731424) (lf 1663115)) (node (lf 33538124898317) (lf 8633941003393546321948) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901283135817486237712) (lf 1026926274868314176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227907) (lf 7674566185375712411656) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 126452897726548) (lf 101166881423408) (lf 10403094675)) (node (lf 12416606357) (lf 7084387488397454164012) (lf 12416606357) (lf 12416606357)) (node (lf 14832853147) (lf 8486529204579442917448) (lf 14832853147) (lf 14832853147)) (node (lf 3506491) (lf 6272586616372495335436) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236565) (lf 918828887084204056) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953518256) (lf 7084387493895012302902) (lf 12953518256) (lf 12953518256)) (node (lf 6778560549) (lf 1117021358502264916) (lf 6778560549) (lf 6778560549)) (node (lf 3539307) (lf 6051252713483388846100) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 1053928083772227612) (lf 7305631313796454940698) (lf 1597603)) (node (lf 125905692565637) (lf 1117015860944044056) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8486421110491804434490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957100691630) (lf 5682227753418909384712) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 112711552966797) (lf 105562176651328) (lf 747687702258040868) (lf 112711552966797)) (node (lf 792728653582860428) (lf 8265060165114212745244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 8855419045659984740416) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 7674593206973476683784) (lf 3211535) (lf 3211535))) (node (node (lf 10182981046451145187332) (lf 1026940571136852058) (lf 7674737355146901635140) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 8265006130714777223212) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1080976068271833164) (lf 6241755165) (lf 6241755165)) (node (lf 3162439) (lf 7453205258689818394636) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 1008906378532012056) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 8265042165009354391606) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 8634085152666482901082) (lf 15503777959) (lf 15503777959)) (node (lf 3539321) (lf 7453232284685629177876) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 1053936880133685292) (lf 6494019610548032061466) (lf 11074117765)) (node (lf 3288653833) (lf 8264916049926136627228) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 8486511182484352008250) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 7231790284410349322248) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 109960223162440) (lf 7674728330355460833316) (lf 1302663)) (node (lf 1433771) (lf 8855401011470265925660) (lf 1433771) (lf 1433771)) (node (lf 1540295949585891398) (lf 9150666030031676768320) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3195163) (lf 882780298319216648) (lf 3195163) (lf 3195163))) (node (node (lf 963857191810515078) (lf 1035953267681312868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558541550665754) (lf 8412634126500250615852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8634103159368411021388) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 7453250294686092181516) (lf 3473749) (lf 3473749))) (node (node (lf 10805829783) (lf 1080966172666970136) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878649893058) (lf 1080963973643927606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 827465) (lf 8855473106447699329120) (lf 827465) (lf 827465)) (node (lf 94567060045848) (lf 6051225692985136201750) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1677860873) (lf 1008906381149601846) (lf 7453223284083444187168) (lf 1677860873)) (node (lf 102816082665643) (lf 7379535384781250838556) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 8043681241621995257920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986667575) (lf 5903651732698609958920) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 1008918476045942860) (lf 7674728331454972461094) (lf 10805715085)) (node (lf 1080961229026328720) (lf 8855473069064303984668) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950537) (lf 1080973869248577608) (lf 16711950537) (lf 16711950537)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 774704900767711256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 8412697176895033917484) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 1053962166686400596) (lf 7181492323) (lf 7181492323)) (node (lf 3440993) (lf 6493929535256949604372) (lf 3440993) (lf 3440993))) (node (node (lf 123705863954589) (lf 981894675969933336) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 8634103147273783115830) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 675614719150833672) (lf 15772246187) (lf 15772246187)) (node (lf 125353386082328) (lf 6272631657866327261206) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1204357) (lf 85770967351324) (lf 882787994900611094) (lf 1204357)) (node (lf 12013854883) (lf 1026938369496236056) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 900822185693216826) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 792723702625468452) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217674757) (lf 1008908577555300359) (lf 882793492458749984) (lf 42334217674757)) (node (lf 90673421238059478307651620) (lf 900805693018800156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353741) (lf 1116998268757901376) (lf 132506252353741) (lf 132506252353741)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 136348502523988) (lf 7453376415266868084784) (lf 12013723795)) (node (lf 12349489300) (lf 7896044227642150830124) (lf 12349489300) (lf 12349489300)) (node (lf 120410684874907) (lf 8634112164368642523208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 7231817308207136849932) (lf 3244351) (lf 3244351))) (node (node (lf 33537051025429) (lf 1008900880973791256) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 9150422830154240180278) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 8855419057754612645974) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 828750302298767380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 6272631660065350516762) (lf 1409359877)) (node (lf 3691307043) (lf 1117018059967332376) (lf 3691307043) (lf 3691307043)) (node (lf 129207314784459) (lf 1026922976333430842) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177905) (lf 6493884492663606050824) (lf 16175177905) (lf 16175177905))) (node (node (lf 7527046286980976582794) (lf 1008911878707740736) (lf 6494019616045590200356) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 8855355975473992138780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 8634085138372831739968) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 7305676339897124077576) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 1080983766396960858) (lf 1237015) (lf 1237015)) (node (lf 101167352037526) (lf 9150449846254446313516) (lf 101167352037526) (lf 101167352037526)) (node (lf 15101305037) (lf 9150548943038434689100) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 738667308863750156) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084564) (lf 1080963973643681816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 8855337975369133785142) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 8855464095949909688410) (lf 843877) (lf 843877)) (node (lf 3391869) (lf 7231916391796985692180) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 837769595577647158) (lf 7674611231267590848538) (lf 13221798021)) (node (lf 401445) (lf 8855211860285916020764) (lf 401445) (lf 401445)) (node (lf 100344827939109294114897932) (lf 8486529196882861523002) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 5682272789415183171592) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1026930672914726919) (lf 7453250308979743342630) (lf 1187857)) (node (lf 7583703085) (lf 8486484144393913319452) (lf 7583703085) (lf 7583703085)) (node (lf 14430134471) (lf 8265060189303468556360) (lf 14430134471) (lf 14430134471)) (node (lf 3326235) (lf 7453367386077380771848) (lf 3326235) (lf 3326235))) (node (node (lf 18143619768341) (lf 1080989264223535204) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550815898) (lf 9150503889449974857772) (lf 12550815898) (lf 12550815898)) (node (lf 1585320401323032608) (lf 8855473095452583051340) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408215) (lf 7453277316283856453644) (lf 3408215) (lf 3408215))) (node (node (lf 1302679) (lf 105558753935384) (lf 1302679) (lf 1302679)) (node (lf 1026932878448541828) (lf 8486466144289054965814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 991305) (lf 9150666047623862812768) (lf 991305) (lf 991305)) (node (lf 102263909990424) (lf 693636810148102166) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 900799099506311300) (lf 1035927978913873974) (lf 747685503234785312) (lf 900799099506311300)) (node (lf 129205167055019) (lf 8264979100320919928860) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 8855337980866691924032) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 693629113566707720) (lf 1007723) (lf 1007723))) (node (node (lf 11879456905) (lf 1053954472051294284) (lf 792726997066711082) (lf 11879456905)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 16644751560) (lf 8855401035659521736776) (lf 16644751560) (lf 16644751560)) (node (lf 3391789) (lf 7453151215494289850380) (lf 3391789) (lf 3391789))) (node (node (lf 102815008792731) (lf 918820090991050776) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 8855446056262632734764) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 1035951066443415636) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 7674521155976508391444) (lf 3539297) (lf 3539297))) (node (node (lf 123708011454609) (lf 1053952271081603096) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466154191170060422) (lf 8855473083357955145782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742821) (lf 792708309462679560) (lf 7315742821) (lf 7315742821)) (node (lf 128651921014808) (lf 7674584207470803320854) (lf 128651921014808) (lf 128651921014808))))) (node (node (node (node (lf 1204359) (lf 981870489734168604) (lf 7674755344256643710998) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1026940568519524376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 8412616119798322495546) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175161575) (lf 101166479220778) (lf 16175161575) (lf 16175161575))) (node (node (lf 81000834017446539126980612) (lf 1026922978950807610) (lf 7453367399271520305184) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8412616103305648078876) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 8486466149786613104704) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 7674584199774221926408) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 936856486981271620) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 8633913990591875072044) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 9150639012831959007304) (lf 6241869909) (lf 6241869909)) (node (lf 3375425) (lf 6051252709085342334988) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280076) (lf 1080958476085461016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277955) (lf 8265006136212335362102) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 9150611998930776129622) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506547) (lf 7453205263087864905748) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 900814492534374444) (lf 6272640667264605274138) (lf 2483134469)) (node (lf 819750800901554310) (lf 1080992560946429976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173263995018) (lf 8265105217603160948794) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 974965) (lf 7453115184498247565320) (lf 974965) (lf 974965))) (node (node (lf 647185) (lf 1035933476472012864) (lf 792723698531827748) (lf 647185)) (node (lf 4228259887) (lf 1008892084881096732) (lf 4228259887) (lf 4228259887)) (node (lf 981902380672499858) (lf 8634103152771341254720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3162391) (lf 7231916385199915925512) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 1026943869403299936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 8412616112101741101100) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843419) (lf 8855419052257054507084) (lf 1843419) (lf 1843419)) (node (lf 3490125) (lf 828753600296828940) (lf 3490125) (lf 3490125))) (node (node (lf 1302559) (lf 918836583665713176) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 8412634131997808754742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121016393) (lf 8855491117547673960538) (lf 8121016393) (lf 8121016393)) (node (lf 3506557) (lf 882786895388983316) (lf 3506557) (lf 3506557)))) (node (node (node (lf 188423) (lf 900819990360948790) (lf 909828290133966874) (lf 188423)) (node (lf 58826892337187) (lf 7527091322972686172188) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323589) (lf 8634112156672061128762) (lf 130306155323589) (lf 130306155323589)) (node (lf 991349) (lf 6272568599774962565128) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 1035937874786959432) (lf 7305703377987562766374) (lf 5435957261)) (node (lf 132503030849709) (lf 8634085118581622439964) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430036119) (lf 8855355999663247949896) (lf 14430036119) (lf 14430036119)) (node (lf 3178785) (lf 7674755336560062316552) (lf 3178785) (lf 3178785))) (node (node (lf 1261025489527685140) (lf 1080990363735162982) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362575931) (lf 1035922479140995116) (lf 4362575931) (lf 4362575931)) (node (lf 1843361) (lf 9150666036628746534988) (lf 1843361) (lf 1843361)) (node (lf 3391835) (lf 882782497342472204) (lf 3391835) (lf 3391835))) (node (node (lf 53328528777241) (lf 1026926274868150296) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 8412697182392592056374) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930564976683) (lf 8855491123045232099428) (lf 59930564976683) (lf 59930564976683)) (node (lf 112159514787864) (lf 6125039690877872898070) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1138699) (lf 1080963975187660854) (lf 6494019613846566944800) (lf 1138699)) (node (lf 8633913991695816810634) (lf 9150422815860589019164) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412365) (lf 8265060184905422045248) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007677) (lf 6125039683181291503624) (lf 1007677) (lf 1007677))) (node (node (lf 14027202705) (lf 117656804573268) (lf 936849888971980842) (lf 14027202705)) (node (lf 1466531) (lf 7527091331768779194412) (lf 1466531) (lf 1466531)) (node (lf 51133398212635) (lf 8634058121173113978952) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359031) (lf 6124994649384040972300) (lf 3359031) (lf 3359031))) (node (node (lf 120409073885339) (lf 1026906483658555416) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356260897) (lf 8855464070661142249516) (lf 35738356260897) (lf 35738356260897)) (node (lf 15504007331) (lf 1035953265466703956) (lf 15504007331) (lf 15504007331)) (node (lf 3457381) (lf 6272586620770541846548) (lf 3457381) (lf 3457381))) (node (node (lf 8265006124671624773776) (lf 981896874993221656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 9150666024534118629430) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194637) (lf 909801899774525448) (lf 7584194637) (lf 7584194637)) (node (lf 136348502523928) (lf 747680005676646422) (lf 136348502523928) (lf 136348502523928)))))) (node (node (node (node (node (lf 548869) (lf 837755301658050588) (lf 7453250300183650320406) (lf 548869)) (node (lf 2886000675) (lf 1117004865827602456) (lf 2886000675) (lf 2886000675)) (node (lf 4899528713) (lf 8265006138411358617658) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 891797396467007514) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 900822189115768890) (lf 792721499508572192) (lf 1155211)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 963875879145603136) (lf 62128917192777) (lf 62128917192777)) (node (lf 1933532) (lf 7231844327605877866504) (lf 1933532) (lf 1933532))) (node (node (lf 1812127763) (lf 123154631229524) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 12550824099) (lf 8633895976193365557292) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 8634085142770878251080) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391803) (lf 7674521151578461880332) (lf 3391803) (lf 3391803))) (node (node (lf 8043618171440365453450) (lf 837764092583575576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 8855491092258906521644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7315693667) (lf 1080990361923141716) (lf 7315693667) (lf 7315693667)) (node (lf 3441003) (lf 7305604288900155785236) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 1026906486276390940) (lf 828750302701420570) (lf 1597579)) (node (lf 15369281699) (lf 1035951066443415576) (lf 15369281699) (lf 15369281699)) (node (lf 58829174317131) (lf 918836584202731578) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925351) (lf 111058526748734) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 1116994971498381370) (lf 6272640672762163413028) (lf 112711552868493)) (node (lf 130304007577765) (lf 918820091528314908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653840) (lf 8412697187890150195264) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 46730922074117) (lf 1117010364392734806) (lf 909835981346619454) (lf 46730922074117)) (node (lf 11437512780695877238806) (lf 864785692092792876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 1026932871938080844) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 720652910354235404) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 100061195714584) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 9150449851752004452406) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 9150666042126304673878) (lf 15504007367) (lf 15504007367)) (node (lf 3424633) (lf 6494001592850987663380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 1008900883859898412) (lf 7305658335394219212826) (lf 11074084997)) (node (lf 3288653861) (lf 7379472334386467536924) (lf 3288653861) (lf 3288653861)) (node (lf 59928820162635) (lf 8634058113476532584506) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 6272559592575707807752) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 1116998270033264704) (lf 909817289648881700) (lf 1433745)) (node (lf 11879702695) (lf 8043744272225569259548) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 9150620994035402981440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3490073) (lf 891813890416492552) (lf 3490073) (lf 3490073))) (node (node (lf 118209782145171) (lf 1080987065200279648) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 918828887621337132) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794207) (lf 8855446073854818779212) (lf 1794207) (lf 1794207)) (node (lf 3375445) (lf 828755799320117260) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 1026922976333217816) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 1026920777310175286) (lf 112713432342661) (lf 112713432342661)) (node (lf 925797) (lf 8855464099248444571744) (lf 925797) (lf 925797)) (node (lf 136348770959367) (lf 7674737328758622568468) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1368199) (lf 963870384875814966) (lf 6125057710773940551712) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 8855256896282189807644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 9150666026733141884986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 112159246417996) (lf 891803990382592038) (lf 5436088337)) (node (lf 132504104607889) (lf 8855464061865049227292) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101255881) (lf 1026930672914825288) (lf 15101255881) (lf 15101255881)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 1117021359777448042) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094009373) (lf 8634040091381441675308) (lf 4094009373) (lf 4094009373)) (node (lf 1859683) (lf 1117010363385823316) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 918844280247222296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 8855446061760190873654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 9150666050922397696102) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 119856096296984) (lf 7231844335302459260950) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696441352220) (lf 7674638250666331865110) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 131948912214040) (lf 12013838499) (lf 12013838499)) (node (lf 5436416009) (lf 8855301948771138011194) (lf 5436416009) (lf 5436416009)) (node (lf 16175177957) (lf 792721503602212896) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 102263910203450) (lf 7674638256163890004000) (lf 1155085)) (node (lf 59926403964941) (lf 8855301932278463594524) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901350691461298454544) (lf 1035933474257272896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 6125057697579801018376) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 128652189450324) (lf 909828291610361904) (lf 12013707411)) (node (lf 12013838485) (lf 7379535393577343860780) (lf 12013838485) (lf 12013838485)) (node (lf 14698569931) (lf 8634103157169387765832) (lf 14698569931) (lf 14698569931)) (node (lf 3522875) (lf 6493947545257412608012) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236557) (lf 94563637493784) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953518240) (lf 7379535399074901999670) (lf 12953518240) (lf 12953518240)) (node (lf 107598678076771388835266596) (lf 1117024657037197396) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3285391) (lf 6125039689778361270292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 1053928084040663068) (lf 7453205266386399789082) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1035953265466703896) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 9150503897146556252218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 5903588682303826657288) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 105562445086784) (lf 7305658340891777351716) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 8412634117704157593628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 6494019600652427411464) (lf 3244303) (lf 3244303))) (node (node (lf 10537312403) (lf 1035947770123173978) (lf 10537312403) (lf 10537312403)) (node (lf 101167352135846) (lf 8412580083304722071596) (lf 101167352135846) (lf 101167352135846)) (node (lf 15101305051) (lf 1117004865827668044) (lf 15101305051) (lf 15101305051)) (node (lf 3211591) (lf 7674566187574735667212) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682637) (lf 1026920777309929496) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 8412616117599299239990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008761233574) (lf 9150593986731289870426) (lf 127008761233574) (lf 127008761233574)) (node (lf 3187075) (lf 6494019607249497178132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 1080958477897957420) (lf 828755800259641370) (lf 13221601413)) (node (lf 401447) (lf 8412490002516081475612) (lf 401447) (lf 401447)) (node (lf 59928820162629) (lf 8634085135074296856634) (lf 59928820162629) (lf 59928820162629)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 963880280480464968) (lf 6494019617145101828134) (lf 1433735)) (node (lf 1433767) (lf 9150548916650155622428) (lf 1433767) (lf 1433767)) (node (lf 1540295949585891350) (lf 918844280784126024) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3244315) (lf 891787497708175368) (lf 3244315) (lf 3244315))) (node (node (lf 963870385950048390) (lf 1035953267949748324) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178115550791936065562) (lf 8486421102795223040044) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556802128) (lf 8855464088253328293964) (lf 193520556802128) (lf 193520556802128)) (node (lf 3490133) (lf 828759097855049740) (lf 3490133) (lf 3490133))) (node (node (lf 1319071) (lf 1116994970222805016) (lf 1319071) (lf 1319071)) (node (lf 918844288368394372) (lf 1116992771199762486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121098313) (lf 9150621011627589025888) (lf 8121098313) (lf 8121098313)) (node (lf 100064618266648) (lf 6125012669280108625942) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 4899151881) (lf 1008906381418037302) (lf 6272640670563140157472) (lf 4899151881)) (node (lf 102815948431523) (lf 7527109337371195686940) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 8412616123096857378880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 6125012661583527231496) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 1026932874287022156) (lf 7674737338654227218470) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 9150620974244193681436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354475983048) (lf 1117002666804412488) (lf 136354475983048) (lf 136354475983048)) (node (lf 3260715) (lf 666609714825691148) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 837755296490422296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 9150566939844758159404) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913024035) (lf 1080983764853276756) (lf 6913024035) (lf 6913024035)) (node (lf 3473761) (lf 828744804740546580) (lf 3473761) (lf 3473761))) (node (node (lf 106113677893777) (lf 1008916274136809496) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 8855464076158700388406) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062978719843958954) (lf 747672312786239496) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 125353654517784) (lf 6493992586751244533782) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 1335429) (lf 85771235786780) (lf 909809593067487254) (lf 1335429)) (node (lf 15235080355) (lf 1053959967663112216) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 7896107285733515526202) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 792724801734443046) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 1008908577555300363) (lf 909815090625626144) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 7896107269240841109532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556881) (lf 8043744292016778559552) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 738665109840494600) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 136348770959444) (lf 111063023042622) (lf 14161207443)) (node (lf 11946721428) (lf 8264979109117012951084) (lf 11946721428) (lf 11946721428)) (node (lf 990912328639266970) (lf 8855473093253559795784) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 18143888187405) (lf 1026915279751708696) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 9150566962934502342742) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 720657308400746516) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 819749699509993516) (lf 6493992588950267789338) (lf 2483101701)) (node (lf 6912663591) (lf 1053968763756265496) (lf 6912663591) (lf 6912663591)) (node (lf 129207314768067) (lf 1035930175722389562) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 630578718783406088) (lf 16174948529) (lf 16174948529))) (node (node (lf 7527046286980775231620) (lf 1008911878976176192) (lf 828755800930730020) (lf 7527046286980775231620)) (node (lf 1433647) (lf 9150503880653881835548) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8855446067257749012544) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 7453250292487068925960) (lf 3178773) (lf 3178773))) (node (node (lf 17044108140563) (lf 1080983766665396314) (lf 17044108140563) (lf 17044108140563)) (node (lf 100617260679318) (lf 7527172396562072010796) (lf 100617260679318) (lf 100617260679318)) (node (lf 15101304989) (lf 8265123241897275113548) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 7453223273088327909388) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489084556) (lf 1116992771199516696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 9150485880549023481910) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121098343) (lf 9150612001129799385178) (lf 8121098343) (lf 8121098343)) (node (lf 3416479) (lf 7453277320681902964756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 864791193073483830) (lf 792718200973688858) (lf 7231862348606289805445)) (node (lf 303113) (lf 9150359765465805717532) (lf 303113) (lf 303113)) (node (lf 114912724082885) (lf 8634103149472806371386) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 5903633718300100444168) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 828759099599880230) (lf 1140957193)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134423) (lf 8412634141893413404744) (lf 14430134423) (lf 14430134423)) (node (lf 3375389) (lf 7674728314962298044424) (lf 3375389) (lf 3375389))) (node (node (lf 13745439023113) (lf 1117018060974129252) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550750362) (lf 963864884029325356) (lf 12550750362) (lf 12550750362)) (node (lf 1843421) (lf 9150621000632472748108) (lf 1843421) (lf 1843421)) (node (lf 3424599) (lf 882806691430170636) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 963875879145439256) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 8634040096878999814198) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925227) (lf 8634112179761805312100) (lf 1925227) (lf 1925227)) (node (lf 105562176487448) (lf 7453178242589612261398) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 900799099506311300) (lf 1035927979182309430) (lf 7305658338692754096160) (lf 900799099506311300)) (node (lf 129205167022243) (lf 8412553052910864777244) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 9150485886046581620800) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 7305604282303086018568) (lf 1007707) (lf 1007707))) (node (node (lf 14026940553) (lf 1053954472319729740) (lf 7305703380186586021930) (lf 14026940553)) (node (lf 3959873587) (lf 6863008545114027376684) (lf 3959873587) (lf 3959873587)) (node (lf 136354475983048) (lf 8265123239698251857992) (lf 136354475983048) (lf 136354475983048)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941))) (node (node (lf 120407194837147) (lf 85767544340504) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 9150593961442522431532) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 1053965465221333076) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 5903651739295679725588) (lf 3375461) (lf 3375461))) (node (node (lf 864779649745649808) (lf 1080973869248479256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035945575462789254) (lf 9150620988537844842550) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315742797) (lf 74775045586952) (lf 7315742797) (lf 7315742797)) (node (lf 128652189450264) (lf 6272640665065582018582) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 1335431) (lf 981870490002604060) (lf 6051252716781923729434) (lf 1335431)) (node (lf 1351717) (lf 1053962166686400536) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 8486403096093294919738) (lf 13490495625) (lf 13490495625)) (node (lf 1974507) (lf 93466340605994) (lf 1974507) (lf 1974507))) (node (node (lf 81000834017453136398098442) (lf 1035930178205564986) (lf 7674728328156437577760) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 8486403079600620503068) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178546321) (lf 8634040102376557953088) (lf 132505178546321) (lf 132505178546321)) (node (lf 3178765) (lf 6272640657369000624136) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1035945571368353878) (lf 936859785516154954) (lf 1220629)) (node (lf 30239992635415) (lf 8855274919476792344620) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 9150666034429723279432) (lf 6241869901) (lf 6241869901)) (node (lf 3408193) (lf 6125039685380314759180) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663780156267462668) (lf 1116987273641295896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 8855473100950141190230) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539315) (lf 7674566191972782178324) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630618117) (lf 918828891043889196) (lf 6494001596149522546714) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1117021358502264856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 8634040099078023069754) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958563) (lf 7674476113383164837896) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 1035933476740448320) (lf 7453277329477995986980) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1026906483659014172) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 8855464081656258527296) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 7305703361494888349704) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 1026943869671735392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688377) (lf 8486403088396713525292) (lf 16711688377) (lf 16711688377)) (node (lf 15101288607) (lf 9150566957436944203852) (lf 15101288607) (lf 15101288607)) (node (lf 3178833) (lf 747674508118507532) (lf 3178833) (lf 3178833))) (node (node (lf 2214846491) (lf 102260219002904) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 8486421108292781178934) (lf 112713432342723) (lf 112713432342723)) (node (lf 991335) (lf 9150639022727563657306) (lf 991335) (lf 991335)) (node (lf 3539325) (lf 909808493555859476) (lf 3539325) (lf 3539325)))) (node (node (node (lf 319495) (lf 918834388602028086) (lf 936849887898239002) (lf 319495)) (node (lf 58827831877675) (lf 819740899725983772) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 8855473085556978401338) (lf 114912724033677) (lf 114912724033677)) (node (lf 958565) (lf 6493929528659879837704) (lf 958565) (lf 958565))) (node (node (lf 2214731785) (lf 1080973870792310856) (lf 7453277330577507614758) (lf 2214731785)) (node (lf 132504104607919) (lf 8855446047466539712540) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134471) (lf 9150503904843137646664) (lf 14430134471) (lf 14430134471)) (node (lf 3211553) (lf 5534689831825006821388) (lf 3211553) (lf 3211553))) (node (node (lf 1261025489527685128) (lf 1117019160485757030) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4094124077) (lf 1053936877918912556) (lf 4094124077) (lf 4094124077)) (node (lf 15101305041) (lf 1008923970718318676) (lf 15101305041) (lf 15101305041)) (node (lf 3440987) (lf 909804095509348364) (lf 3440987) (lf 3440987))) (node (node (lf 53330676293661) (lf 1035933474257109016) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151012419) (lf 8634058111277509328950) (lf 56630151012419) (lf 56630151012419)) (node (lf 58830516477995) (lf 9150639028225121796196) (lf 58830516477995) (lf 58830516477995)) (node (lf 9060384792) (lf 6272613643467817746454) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 106507) (lf 1080963975456096310) (lf 828755800662294560) (lf 106507)) (node (lf 8633913990596238000266) (lf 7379562406379015110684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 8412634137495366893632) (lf 62127843434573) (lf 62127843434573)) (node (lf 893021) (lf 6272613635771236352008) (lf 893021) (lf 893021))) (node (node (lf 7674638256168252833928) (lf 117657073008724) (lf 882798990016888874) (lf 7674638256168252833928)) (node (lf 1466515) (lf 819749695819005996) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 8855419050058031251528) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408183) (lf 6272568601973985820684) (lf 3408183) (lf 3408183))) (node (node (lf 120409073868947) (lf 1035913683047514136) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 9150611975841031946284) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 1053967664244621396) (lf 15772442819) (lf 15772442819)) (node (lf 3506533) (lf 6493947549655459119124) (lf 3506533) (lf 3506533))) (node (node (lf 1008911880453079184) (lf 1008918473160097816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899528773) (lf 7379562422871689527354) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 747680009770287126) (lf 7584194605) (lf 7584194605)) (node (lf 136348770959384) (lf 7305658333195195957270) (lf 136348770959384) (lf 136348770959384)))))))
set_option maxRecDepth 524288 in
private def p35634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c93c927321f144560e7855d03f10f7e93883df24c2437c86a8eab20923d0c15e8083068e03840e38033050e09a437586f10f621d9c38986a70132062c0c79079222a0dec3725115857a0dd21efd26b24e202040e383df21be43547a182bd068e0a1c93a82688dcb15740fd43df838e020402f82c324f63b0487c900d1eaa0d1c103810701ae00cc13586ed0dd61e843d8868d0d7e1b94356800f028608e405f839507be132c2d1911507f301a41fc527b8586071c040927324f30d1c103927784d649d637587b10e260de2939c24d1d6d49c6874926fa22649b61268ed0a4d74124934ce79049a4162933d22704d549963d8871306ed498e30682b0a44f489c3685261864240341268e688e331d9c38c4739a1ca0c84809471b8e361ce28c5c04723151b2e3d786caa4bf040c0aa813ca4bb0734069525b841608c292cc40323e9482e905826aa2b3022c8ac44fd89fe13f48ae5257808645d2358c6b1017d49560239174a4a7062c0b551e380be478a928c4b122bd493e07e80d2a3f347e404e524d8296005434947378f621cda21ec08d0879492e17280d2a49303bc923c067058e034a8f7c1c7010247ba922c32110a947be083832123dd490e135800b02d54906019809ca47f016c20283e68e7f1cfc24646b58d6a02fa91ec05b02b204fa355c6ab017d1e663db87990ca548ee1a383728073016c01c840d00e11c5e3c78716a3c7041c0e28083068e0c840b5922f23e21b3a345c00f017e478c34552398ece1bc291bc06503aa136c0a647358e361cd28fcd1f9017d479635680bea2db0d1c05f91e502d5123e05f848f22da1aaa91ad21b071148ce07782e8a463016c06b809900e21a6c351522f820e04f2132c34704c948b628d84b10a05475603391d4a457020c132522986c60b4c1c447078f6e1c1a913c78f0ddd1d1618882b28d531d1438d86a8a44b099c911c09924431bc43b386a6a43f03bc15282e8a43b021c07782a523fd486e3d38720a433087c18b5217858e08f290ac6830f4a1edc3da5213818a03348f946718cba12bc28e86708d231a443a751d5858e47528c8d1910aa11d763db875c8e3b47c437647058e0a1f0438e47a78f521e9a359c6b3017d484619c838e8e931edc3a4520f8b66315a34ac3830d2a1c12906c1f307210e4e1c991d781da475a8fbc0eb23ed482e05f91e30dd51ba63d786e8a41303ac039469b8f421a6a903c15903cd47be02e80bf23de050a902c7c10e09480e07d92018aca07fa350c7b10d414576329868322ba1e5a8ffc04d015d47f63d886eaa3f706fc0c780bf013647e635587af0d3d47de0438043015d1abe35780bea3eb02fc1f386af0e631e8439851f3808a01ca8f6d1ed017d47c63d086bea3df1afc3d086aea3db1ac48c1813ca3af021c0d591d68d7b1ebc35e51eb8f1e1b428f4c1c50279479e3d886cc8e5b1ebc39651e58d9a478e3d886ac830b02240c251e1818a0ba28efc10b0295477635e87af0d2d476e0f3812b0dbe1ae63d886b88883023422051d9808601ca3c2c7b70f09475e02580aea3ab082c11e51d380c601e28e8c33f0ce51e4e19d86728d1f1a3c3c9470380921072349c0f300e506260448188842f1a4c3814215842a085c32d519d8a724672338c4c30e9e19c4348c6910f55473e29381dd0aa11c7638e8384a39b029423851cb82d2066a8d7d1af0e09133633483dd099946e617c83148aa71a0c2a991b90f6947263b886910e460e128e3c68107094716107802e8d2b1a5438e51c38aa21984256876d0e96130a8e0c2d916f946fe106804d046146f638e86fd8f821bf28ddc74923731edc3b551b78cba19c28dac5310d0d46ce09d83248f371e6c32946d98db21d2e3d4874a8d8f1a44363470d8ec61dcc38651b18e8e1d6e3e0875aa35f1f043d151ad8a06194c3af87a90f3546ae26691a98e8e1d4e3e08752a34f0d541ab830704f546968d1865a85bf0b9c16f80d2a34700a40158582a34314e405281f1036d467e10d82cd04f546760f780a5036d466e33691998276133a8cbc2cb04f54656298843508cd464e2a791918f4e1ea43b6518f8cc212b4260518d802a00ac1e7518b80c603d4039518989b245da8c3c08d074a11028c2cd2f0b96349a62fc5bf18bd1c463d78710a3071e3c360518185f60c4a107c20f0422196a1f8c06907e101d603180fb084201d28bfc0f322fb07340fb517b822212f28bcc53508d945de0e7854aa2eb03cc8b9c06300e545c60858132840314d423841fb840203140fd516f8c321a1a8b6c7af0e7d10e604684388ac7158c343516b839e07e42acc5590d0d115e046839f08ad107603180f7083a01d222bc457087145a625a84b70cb2459418951678d060e0c3da87b70e3d45961178227005d458e30c91618a721a1a8afc51f0cee10ac2fb85010d061d6c8aec7c10f65456e2f49159859a09f28abc21304f1455633b85f7085617923bcc7b70ef1454e33b851f0c0a454614a914f8d061be43ca87baa29b18648a5c5350d0d452633b851f0856141a8a3c51b0a054516088811b0369127624e80d2a28719743328670a283046c0c1513f8caa16bc167823ca27b197489dc6670ce144e689c835d06ca29ea89cca8f06c2303a89bc36506ce2cca89aca8f06c62952899c67905ee0da41ae834aa263146c33b84b10a0144be16b85ff0529) (ReplayFast.packedGroup 6 0x19842604269810609a23d0d13722691e6e1b1912e8f2b01948f9477b8f521e6a3abc7a90ead1c063d487008ee71ea43bd47278f6e1ed237ac7b70de9003e3d0800e8d771e8435d46ab8f5e1aaa344c7af0d111c9639387248e1f1c9c38746fb8e4e1bea36dc7270db51b2639386c88ee31dcc3b847638ee61d8a3acc7730eb11d3e3b9874e8e7b1dcc39e47898f2a1e2239dc7950e751df63ca877c8d1b1f0434647838f821e0a395c7b10e551a0e3df86828f731ef434147b58f6a1a0a3d9c7b30d051e7e3dd86828f3b1ee434146538f3e194a3cbc79d0ca51a363cb8652801f1a3400746898d12003a849c347038e0b041b95017820e01748f44ec180ce485a3b3c67724591bc6045919e8dd7022c8cb46cd8aba462205bc087016d02ce04380b2847b019c11e443b811a10ea21fc08d087d091603382448483019c120423f80ce08fa121c06704850a06045828084f3022c13c427b811609ea13ec08b04f91ab6045915684ff022c13f43f78116456a1f9c06907e5052e032814a82a301940a8415380ca054a03dc06300f502c604380b0815f021c05740b5810e02d20a7c065029d0536032814c80ef018c03b43f5811245020c1c089030506060448180830f02240c343df80d20fd205fc06907ed01e61d283f080e701cc1ef90e922264184881805f0576020410386cd212e06fc0728ec11ebe0a1c0c782670dd61bc43d887670d5a1a9c05f8099006200cc01f80791da13b06889901724d91b36881820720c2020488982bb22123efc3668f5f01b60a1c01d819324491b3620e926e8d271854343441d80ca1a4a1efc073083a1b341ef90591d82437c87c8f550102071c1618347040e035c13586f10ece1b4c891910f224e42340c792230f1e3edc1458311217d0f7e8ef920907be424c9395243862243ea849c207049a0af474590931c790f7e04082bd21aa3aac83c8f43068e03840c78033050e0f7a8efd1df04b23ada8efd1df2413482482451dfa212073415e8065038e0d1c8ef814b057a081c08086e3049a48ee72881931c79477e0418f431f5a0a1c082819304d2489c0b55109839a01948ef46cd80e61b3482c90df21f202040e383470586081c13586f10ece1b4c884908d24463edc085922f80ca48ea911c081020a06340b5510980ca07340a5801502024422366c41d0d9a49cc86a51fb8afe00ba37cc7950df11b3620e807323f61b349048065245e488c085923b83aa052a917c2bd040e0414371818d049a3a2a911c2bd0106081c1a3826b0dd61ec438981c724d63e72366c083057a0194755904920f203840e3834706fe079c7d6810b0296031493d87b10d9a1bac13586d10016494a0f3c15b031a1b7c0f351fb883a01cc8fd8207039a0af4032814b002a04048849209849a39e28ffc6870c2a08c2884c0ed010e1b8c0c59108a3f7107412c8eaaa21302c4057914d03f110760398065083a416486f90f90102071c1a382c3040e09ac37887670da6405c7aa9123224e42340c786e3020a44247db512780ca07340a5512381020404085816b03263eda20ec073049e1072884d2130295424e06d8287031e1e3a836d06d031e063477a506d9e5a064c7ce478f81060d1c13586f10ece1a9c371800301311b8e04181c7068e499c0b5441d857a43548248083038e0d1c20e907901ca405c7a18287031e09a437887670d4e1b4c91746df81061b8c36f878f0f621bbc3669242a02f010c0329208883b01940e6924c87bf488c134407387be01cc874911320c2440c80b805f057602040e2820720da425c07286c11ebe0a1c0c782670dd61bc43d887670d5a1a9c05f8099006200fc03cd12300c601e420e8415225611d4893506d848e403692a90c68d27010c349407380e6416486f90f9201a02040e383470586081c190927680e70af436091ff00be41b48298f4d01b6091c85d804724aa420c040806300e601e407b841f0832442c883910908a200fc23a91faa0db0af4041820720da3f5c78281c7068e036c143826b0de21d9c35386d321263fa40c7922f8132000c0b55093a4aa091c7f9506d840e020c15e81c9064248bc8368f19205e0a1c1bf826724ca1baa836c3210392081c04182bd068e041c13586eb0de21ec43b387130da648ec0b5824706fe41b4796909303260c447ce522fa45e091c8ba8047207548be19081c9040e020c15e834724ed47fe15e806321aa41248008f430106071c1a38107050e09a437887670da605ac0c7819320f23eb407991f28d9f071c02f8321245d1b0602180eb22e50f7e93883df24c2437c86a8eab2092400415e8083068e071c08386bf0e721b3c0b586c120f20dfc0c68fad23fe49f637587b124f71c4c1ba51ff81060af413582050e2b0c4485846c183161b02368c083010e09ac1348205050647fc85846cf820e071c070834701060af436786cd0da21e843d8878f0d761b7c377826b04d20014102828321621c5483c815906fe079c0c6926986223eb238ac04d010e03b48eb80af1f5a062c0ab812a8d7f041c0e3834701060af4934816b03161afc0ac90790d8303b488a46bf838e016c1a38083057a48bc36086bf0f1e1e84377871504d20b4c91d52798e320de2934c05b01061b3c36887a10f1e1afc377922f04d205640ab828320f2475c7d65261a4c249a2935c37f06e949a693482c30102)) (q (ReplayFast.packedGroup 6 0x1b3e1038ed11cd21a9e1a386cf0e3a09aa133cf5923ee0a0c13386ed222e1a9c809527f9ca20634745523b9f7e3942084c26904a20422912c2f90625042603981091d6e09a4125918b217545fe306860705e50426084900d84a209a26fdcdfb1eb13fce0e68ff29f473cdc89a8fa29ee73c1489a8f729fe70e2c0fb4fbb8c1617ba6fed1bd070537ee89a8fba8f2b182c8b0478f81ea44da388cedd0dd3493434346df802a45ca365c01322e511f62b9859882df495c782410984d20afc103808300be01cc08480f501de03e407e8e791da23a2c71e87111dba0d1c0c786df244a09ac36581e9000647f434f91e508fa026a084c26900e6042473c824b231640ea084c269057e081c03986e9201a1c447f487951bf637f47688e8b068e1b8c3c786cb0dbe09ac0018109051a0a3c34f81e90dde026c29291eb0f66451c0b74795857e00f43ca918b218d1e5615f803d040e44d48f18ff30f2a462c7d14ff3a3163fca7f4c08f057e081c0c7906d1d16425c1a3826b0dda47c436787951fd1403615f820722b640347688347038e44d48f1826b1ca239a437791090e2e45f618d8378a01b0afc01e900d040e44d48c591411f45456e04782bf040e062c0c98fbf1da248ec1a3826b0dda1bbc8f887170d9e1ce48be8e689f7f456c8a08fbea2b70afc103834704d61bb437791f10e2e1b3c8ad917f07161ce47dd515ba2823dca374c26900e61ba48ad8ed11c7a478c0438e6900ca075493ac2c901a5456e134820724ea3d7c37191e3020a3c143ca8ef48f5f445c10386e3020a3eea374c07304d20afc10387af22b61ba47688e3d068e021c13586ed23e21b3c734806524bb075406946e9857e081c93586e91ebd456e3d78269057e081c8ad8ed11c7a0d1c043826b0dda47c43678e6900ca49728adc269057e081c03192571ebe0d1c13586ed23e21b3c78281cd01a60d5c3ea47af859201ca388c1c7037e425a374d06d068e1e541358f050dda1a9e8f886ce8c73062c8fb80af1d16012c0c68e5088f718e43434269a4fe3aac8ad8f4301ae00cc86a904900e643a41608347038e09a436586df0d3e1a5c04d807108860fec20790f108f603f483c81e90a9a128a23dd27f1d564354874915b1e86035c134803320921b2c34b80710d3e026c20790f107f6110c03980f90946129431c856284d3412487481c721aa0d1c160927f1d56456c7a180d70066016c0408073031e41e407c86e900e20fec12b90b105921c441748283054e09a48fe923923ca1a9c3d7844308f643c42b184a28e2341247a18073031e41e41c590e48dd3063c83c80f903263eb4874834705821a5c374871104d20a0c16482e90e730dec1c590930636442439c515ba512435482490e9250e412486a90e9251249fc75590e522b63eb412b8714a2b70414365915aa51301cc93f8eab0316487412b90b0a50f000c00286e28d970d1c16086cb0dd24a04005826aa50b18443435281868e071c0b5527fa09201cc93a927f250241e2941c30106b14a067a180d9031e435487482c1007a462c858527fa2823eb47a190d524aa42c4102927ba26a43a293cc2e905e249de30982b2a4eb49ac03952738cae0c52938c61122c149be099810f062549b62bc85eea4d7018c3db526783ce0f4a932c5730bdd00f6145803ca46348c40955261883e474a92fc30b0cb5494e1558686a49b03c40d884610161490690287b2a47f1854233523d841e08c2918c6bd0d6d1cfe355873ea45b1c3c329522785f60d62912c16b244e09aa911cec9242f0c4474d5209808e45ca8fcc475214147ce2d291ef872e0f9a8f4c4630165477e24d863aa3b3124c31d519f8c161a1a8cbc61522c146263ac8796a2b71adc095515788ea1f028a3c75b0a01449e10b8652807b00f410280992442099a82cc1ff0a6e06e21d1c6830e4a0e120f3c3a30742196a039c0730636079c8939058a28303cc89bc04522e544d60c986bea25f1ee43b8854ea24f093c0f3512381f6128a85fc159202d41668899059038e43e41a382c1040e1b42373c6e70e2e0dda389c26b23fa1c4a368d27504d51afe08286e283cf01cc18d904921d2435486f83470582071c0f38f43050e49d413441e7a09243a40e390d505820d1c86f807306361b0475580e10d7e41e41bf837303ce1c4c7d691fd04d60814858831121c91afe82486bf200207340e383470da242fc0d58faca17f41241a381c70d7e40040e690bf0da303b416081f70da20dec377871706e542fe8248105038e0b041a3818b02d649e436941e7837e079a3c7c2c10f1d1f0603f91f88dc70b043714265810609923dfc2c323dd1ef603f92308f77070492f47b781ea47623dac1c124791ec623a923e8f5f01fc920407180b601c22f2c6750bc9179e33a85e68bc719d42f145e18cea1782282c6770a09140633b85008b1f197c2c7416b810205aa04ec07f0139099e041826682db02040b64171810205c21f3c06107cd026603f8098885f021421743e580c20f921f4c06107d105be040816e8473017c11c414380ba050a09fc05d027d050602e8140827b017409e442d810a10b204dc07f0135027e03f809e898b198426244c98cc21322263c661098d130e33084c284d7020c1354431810a10c21a5c6790695141e33b85068a0719dc28147a98cee451a1a7c679069d0d3633c834c8983) (q (ReplayFast.packedGroup 6 0x1dac2a750f18aee00ba863c74f0f5646da84ec74b098541e63b5876d0e9241663d384c30c8e46da81dc5770aea00ba809c7830f65403626184c1023e0ec40dd847103ae11e42aa4ff38a5e1a1a7f4c535233d3efe16e924a8f5f14743d74fad8c4a034a7d1d21b070907c60f881ed01a53dce2f886869ec70b8c1c846d7a40a1b5a76cc5190d0d3b26171863a9d3715cc2cd4e8b85f60d4a73cc20d04f506761b281df033937ee3b3875f0f771e9c8db47b78ad6179a3d7c4af0a0d1ce604380ed01a51c7629c919d01a6021c0db47158a62145a389c39d08260fc2388c04f01611b461a383788d7f10f4220839f04011a9e0e784e581f6034a26ec03b00ba036420e87bb0d7a1a7a20ec19701310fa615e837f0d661c641b942bf8a6e06ea135cf2d08a24272133c52f0a6a060c00a80b083c30b2431b862c82df186423741098a220fd205dc1d1029502e60e48321027901d611882fd062901ce06e803f08a20272036c60924c900f603980bb007a435403682511d6d01b6353908301ea1e3c7d8917302aa005491b9006807b02ec01e806d007a01cc03a80b91cf240bc03180d90f6e3c6205cc075007a042405d807302de02e415f82070f1e3a2c0f0826b1da105be103871300c61edc83687ae80eb01d40b7871080eb05bc82e816f0212099c764807500861c72133c03d02de1ce40b786c11d9105be01e80b902120afc103807307d205bc13391090f1e0c6c2728ed087d3137473c426780e60e2c01e80d50212081c0b781cd1fe607fc0c585371ee6495c0dc416f82de00f406a8109040e01cc133914106221072133c38b0aca07ec0c586e91ee505be01e807302de075c073826724d63b720b7c16f007a042403980b90f1e1b44734416f807a01cc38a803d021201cc0b78ec90d821ce20b7c3e901ba02e406a838b02de1afc06886d12316495c93c46d1857e081c768834706421b4239cd11f01ba3d620b7c16f1cd11c56745926b04cd1afe06a820707d203741c581f703163dcc92b8ef50d7e3d7a377c58123f51b8e2d3865a89cb0d1c368426b868e49f413541af8c6e0bc201ec10904a200f20d5c5830cb5041604381b8807b042410380bb00e606ac0828e791d161c4c7648e791da206bc15f81bf040e0d1c371826b1cd21bbc38b803d057e042c272806501fa021c92e44e581a245f40a541af9dba06bc768403d9c7a063c01e9216835f06fc103805f035e11d476c86e31cd2042c0ea84e502991b8e10382bf068e09ac3778717020e0c8437181db21251c4e93f8f728dd3108403d410580e604243c782bf020a1ba2376c53901651ba68c5902f1f1240ec9358f19032e00f2082c2bf040e462c03187b720da04120d5c07301f2042415f82070dd2450473c81cf0dda07dc0c581ab1c7a00f491146ed9da20d1c38987388dd301cc08486e91d9201cc08486e920ba01cc08486e90d821c72374c2bf0dda39e48c592570dd240ec78c818b00791bb61c580f9057e081c37681cf03ee062c7b946eda316495c374818b020b04147af803d218d04163718fa3020a00f477a46e981f2495c8c5838b03ee034493c43e9840e3b748328fc924ae3d8c89a912a821302ec0848eab07d241e40ad81591f5a400408592368d9f0ea41d3865a87d3042475580bb00e60fa407180d721e23d0c3678fad23ae012c15486e88d9f03e40ab90e520020e2c0e6920087d343940848eab00e602ec1f48fad0d9e3d0c1c580f921d21c54160803d0316073c0fb46cf81f2475c0d582a922d50fa607c815721ca40041c581cd04d315740ff420581060b048b6410980e61e3c08441af81060b041a3920a821301cc8c590b1040a41247d68105021241e40c686e321d10426039918b21623eb4824820524ae49ec7a140bb80e609a408480d501761b3c75b80df01c6035c841910b1e9a092485d921d009a0fa40d746cf8176042403986cf210603649358f4c8d9f02ec13486a7a4aa092c85d463983ce0f3a05dd00d017506be0d78686817704241348073017639e49358f1901b240bc26ed255049640ea20ec24b1d350fa615491e884cf099c06c80e71ec5099e79680dd214902f63bd875f0a0102ee084807304ce107405d878f1c7a036474540bb8c72099c1348109017a02ec039926b040e3b441a3826b0dde1c5c37687310dc60034367810b07d2424c1bd824b1d360b2490f43e9863608dc0a784cb07d2137476c441d84ce01cc13481090176035420e86a70e23450476446a7817603543c7838b1da238f4367834701ba073476e81ff06ae158c8bf89ca883b047c04781ab083918e6133811f04d2042405d80d500e61a9c7f486390f1e38f231cc07304d2042406a80bb04ce047c35380d50c720aa4025878f1d16039c38846a78316456c20ecfbf0d4e3b22133c269040e042405d80d500e6099c7b9841d24d61ebe3d781050dc63d7c06c90968f5f3e7406c8ef4883b09a4039810901aa02ec133841d0f5d1c7688b82071bf51076134820700e6042406a80bb04ce3dcc1c5871d24ae10740e690589ee73b4435f8e508e3b02ec367925724aa1c7412590c68e3b081c8f18f72883b035403d838b040e02ec91d86a703ee07ec89a80dd01a244ac24d82f084cf099c836926b24fd099e0c5915b0d4e099c7ac841d1d91099e10382670d9d1a9e1038ff30d9e495c7af86a71e09) (ReplayFast.packedGroup 6 0x4c2c96d85390e3a06e4982838b023e1a1c2f88615261e41644378e97127d4c3e0658025047a21944858e9784423a5a82cc52320b14c2e0658025047a0d7c33c82830cba021c044860526164c3c3428533261a4c4c0d981d725ae4c5498bc7b90ee2154298ac08d011621bc495900712854b5e04680130116009496b53138cf2047c82c53118cce19c2987d30b0c0a0d7c33c8087011206e408f930d20b319743dc879d0e9e4162986c65d10ca485690a913aa61714a42928906a5b70d7c33c865d10c223b489d87a7215a1e7429188e8a15b023404585f90c064b6a74bc08b1f9a4c241a390ad1d2e093485e5309a1723fb419090a6a5fb10ac28051b3898612bc4354f71a3663dc27b2cf651dbe063c7b351b39ed60d1c7b250378cda46ca72ad2c7019603240608013004a229c72a9037106a05a449d92fd0a5e252c48b90630ffe45cc0fc823d024a0774983cf8f04a2390a97ec8a7258e395481b883502d224ec441808d01124b2c28b89290956245c3ff91038a5619b409d8125099e46a426150638046004c09950379106032c0129037047a4c14043808b01121a14831885105620e2c18881b2a0c714cc49d853911f60234009808b004a0a0c118806d12ce401e12f842b200e440a81bd2fd10a240dc34285190a7214cc48b88fb12761984257906325c2047c18b84c10cae0ec41dd859f12b14b8625784c2a0c718141af867923c5401e803832121a940de97e885106be19e40438089036e06e40f9811f12961a1c48b85f10cc2148c27992cb258624ea7ecc56b04be10ac2f34fcd810e022c0448f09206a0a1c81b4e559caa20d444180cb01820094044823d1f9a214497e93050a7214dc97088fb129625ac253848320c6412c1908fd8a60b021c044831103714bf6043808b01120ab4159838b20731a140db4fcd8182004c7e6917326093f3697e80891f9a40e297ec283011a021c009808b004a02241888231037201b429c853312ce23ec49d825f0856414a81cc283011a004c045802501124c2481c4e55811a004c045802501124bf41418e55260e4c26118806d12ce097c82853079caa4bf40658025047a40e60608013011245cc81c9305811a022c044822112b201b44b3825f1fa739c4124903c9cab4bf444180cb01820234009808b004a02247e9823d1f9a08844ac806d22e6259c72a930384be40f297ec85126064bf27e6d03306423f32981c8511106032c06080870026022c01280890ffe3f4c156838b22e608f472a90211cde05647e74e55864239541248fcc9fa7032c012823d0316220c043808906223f4c1c59301a4820c847b28fcb032e3be27e9c0c1002645cc3ff80c901120e440fc8541125204ec7e78e55049a3f4a97ec0c1010e004c04580890ffe4bf497fc2b10c2e184c97b52fd87163f548b9902902b239d2920c087011240847bd81971e15381633c808b01120d3c7029240a5f7184c15852f98bf2097c1a785e30e171e2438552f792d64bd62e38958a5e7021c04580891e1a408c0cb8f7ca5e31e242f152ed8562032c97652ef8cae16ba976c0c105e14bae11582b2a5d315c432d45cf8a321a144028369101a151440f85cf10024b8497145cf8cba19e4046808b06be4ba441885cf0bfe20443cf878925d601b42e18826a5d720c42ff882f04be45542f188130ace15ac9118826a5d30d7c33c86230c3e20ac417856d0bf24b9e12f92e5a026178a971c5d110614b86342808701160b8c15852b38cf20d7c95952df8f3e4b763478632a5b723dc03688f0a5b305a449952d780da17bc11892d58cae0c5a969d2d312c617fc42652d38be617e442752d18cf24aca95fc08701124af695e92be864b199c19252bda57a3e5c0c98f26a59f1c1c37f52bfa57e40a2192c325236e085c3d652c9811a022c2fc8603259221ea966c4a908d94b2e04680890966145a964c06d10e54b1e01180c902953c6e0cb818d1e354b162e888a2a58712bc84ed09d0f394b068f184c0a57f3e0c0cb8f12a57b06340c78eeea577172c44e52b98596084c11f4039807247768ee813ca56f03e41058ec1058e08c4176860f05f21a1c18a8331035a45c295ac2c725594ace2fc825f0f6648141a552b18432086c32d52af8eba1dac2a852ad841608fa955c0fd094d4aa607c838b05d14116824844d20893d7e22284511ebd4a9e07c81cf01a54a961068278a54700ac09952a18ad6163a94fc05524cd23be94e88c9077223ba94ec3bb076a235a94dc449088a3bc294cc56b11dd4a5e32e9295a27a0d8c90a529386c60b5c8b3529181f603b477b5221850e0264910922aa51f16b4122445788ae3bd2946c103020e3b82945c4630166184c253528982320622943c055005d1b9e2bd865a84730b0410383210dce08e293fc2e10c32029c158527d83a2044c0a9527b89b202fa932c4e7079d0bce07780b285d70bcc06382eaa4bb0c041a952578a7202b40dd524b94e20d9460151c38d02470a91dc4ad0985489e0868180833f1b640cf5223878a166290dc33b0661485e3038686a4171dcc3c343d78c1e18ea1e6c3cd00320f5a8fdc0f1016547de1cf83cea3d3195c2cf51e38e9e1ee28ebc51b0aa145fe0be9226a2fb08ac18b516d85f60c5a8b5c5f90f661e0c2f2515b8f3e1e242f351358caa166c2cc805507420f3a895c7830de5445e1398358a213)))) (q (q (ReplayFast.packedGroup 6 0x15427b5c1d70aa13d2e0438089036e06cc299811f25c2211279bc6010bee2124036884c9e27197490a47459e2617443a24f338a5a14844754e5d810e022c30b92ea8e8b032c012823d0716173c043808b10fe3ccc72e86170e8939762e78e5c9e67021c04481b310623cc679092bf068e2482789c5cf010e022c15886171d2f174472ec5cb12a938ce04888390b9e228c19f85d11ca9173e043808b05c64bea214c6850561024619f8e55258e032c012809110aa08f4214895b113244f43d285cf111d256e04380892609173e3a48667011a021c044913d0a461eac3b885cf112612bc33884c1023e06cc0dc81d70a721554446844508a23d7c78283211e85173e2918087011214cc0dc92cb023e48ec44844298b9e1974046808b10120d9c21488990a4e44f43d287270cea228403692ba8b9f023404585f90c062284036889c88532024831888f085214f44494429850610a43438535111a025c046808725ae1f54450812508563bd2214c283011a021c00980250ba2228c303860f0c22228444e8231111a088404b842b1e6d091e87a82911e9102567c6818f1dc9024619f8e55258e3a5c048809512b60234045806d0196009411e80c90182021c12383110d96173c1c581f9085214bc29a87c31efa397404b847b1c66093479c4e5d811a022c4029007103d173e0458f21100a20bc3e58f130b9e206c09d8f6b1cba056c7ef4f1385ee146432e92b2848f091c0658025047a0a0c04590a71e26093c85a4f138112022c81a80cb004a08f4954930a848f032c012823d0506022c78986cb048e39fe12b8e9e848f032c043808b0492091c72e8e3325523acc73f8321031e2012365c0c10d953c4e0458089049640f24adc09501224b1c19f8e551d2e032c012823d05060304009808b011208c42e5882710e63c4c8b9895b125a05a47e94f1381164c224adc0c9018214bc83181f91e41025604892c7067e395474b80cb004a08f414180c1011a022c12f809525520bb44ad806d0c3a3a462df85cb129d39c677c8f0b06423c4a4adc87b105e1f0c8318921810e022498092be812b097c04892c7067e395474b80cb004a08f4141808d0026022c04a892126323f34118831100da21ec4179241046e256c2e8862312c5248674b825f0d0a1f0c141906325ad1f0e28c835f0cf2197443d92d90cce14c447b8605084f1eec3ce409584be1a1414180c90182021c04a8347064a4c4c18892d725b214bc0fc40958d0a0a0c06480c1010e022498c8fcd06224b5c41787f703f214d448788f7024a025c7704091a58e0cfc72a8283002602441c59175084e10a412f9319012a3f32214c0cb004a08f40458089207a41341268e70884f004c8ba838b1d2e032c012823d0116109c21487c3048e3a7c12990ce848f09241238eae8f87032c012823d01163a42214c4270d0e004c8ba838b0196009411e8283010e022c188823123fe165c3078429038e4b8c0b3847b0f863ba47198f391dfe3d2c070832102ae00e23e1c08b0112064c04b8f711f4a0c84430447b810e022c7a281931f5d10a604590f521a60934759442787160a0c043825f068e0c9404a9312864b0a2c1428f50812b1a1c046801301160094118806d0c1e17444b14091a58e0cfc72a8e9706be0a0c32e808d0026022c0128f3308f60c94048821f04620c440368f21100a20bc89d85f90f4a1bd414a82d10721024623d8325012241449714091a63611ec81183250196009411e808d010e01f404586870c22183c4909055044242d498a90bb1e62429c8348fed057620143e18813084e10a404880950382041c11a868aa63711ec19280cb004a08f414180c101160bb4343860f20aa0884985d309262a201282ac82720a3418c79050238506032c0609022864b0a0c06580c1064a408e90b82ed07210c96141825f068e0d2419289209efb204c0b488ea9243023404492d90a2e19648318316864b0234009808b004a08c403687f710f64b6496583250276248223dc28301820234009808b004a022423d825f1efa4c647e68231062201b48b987f7105e250c0ee8fcb1eee055c7364f7d8506032c06080870026009404482ed0d0e1844303860f11ee20bc118930b12a111ee0658025047a0a0c060808d010e022c0448f0d1fa240f48298f7d206a0a4482682ed08f61a1c828861120aa0c8422488609efb022c044902306223c847be81550f954c66043808905160a1478753139e6a0a1c85e530f84be3812979c08d010e12542364f33a58e0cfc72a8e970506004c012868720c63ccc27d92f31e42097c98985d112c6183c308823112a24c3c47b531382d20a0c06580c1011a004c045802500da181c305823105da4c4c7e6822111e14bce2e888310c1e3e462e588269e674b1c19f8e551d2e418c799853d103e24cc12f8f209e674b1c19f8e551d2e1a1c14180cb01820234009808b004a01b4303860b04620bb429e892d1e6623aa790c08b25e63c840c781931f213c86979808701163ba40c68f20a62b021c0458f31031e41a2799c087262a207c49b809705aa08847995315a5c64c4e043808b011205a404b8fcd1e1e0a14786530f810e022441792d92617025c1108f089d2342d4748824d214d4b6696c882e9d2f021c0448e97260b14dc0f981b69d2f030400991730196009411e835f0cf2032400d80870112) (ReplayFast.packedGroup 6 0x20da781c13b10c920de2ae838e851f14ac092923a807b00f42ec885106be252c14782f70cf2024448b86610a4620dc7ec8f7d12d617fc3cf87891f02259c12f85e30ace15ac4ac861512d6252c0608f03244612a2781c08d010e022c2358f03078a121c4724fcd8cd615b48ae4f81811a022c30585ef0ace15e48ae866b12c13df601e85d9122e20dc4a5852310a20a3c048808d010e18447be846d0a6214e449d883502d242ec7c04f7d8c22245c7ec852310a2023404584931efa01b44b38fcd0982130c1d8811f24e616627e6c74d0f123f327bec8e5122e21440138013004a25641e9823107723df27e6c25f0bf23f342f14fd9811a022425584af0e2a24ea41bc8370182129c048863707193e0630f89669e0f166c32b8312906f024401e85d910a2395448b835f129619e4046808b106e3c1c4b58f8100da183c4b3863b04be0b447ec8295049643427ecc5230cc2453a7e6c56d0c4625827d7c5990b42159c10f85e322560a527c0c8fb122e21440138013004a25641ea823107763df611090c09e0f23ec48b808d004e004c04584831e06259c036895907aa0eec88e4f0384be43f2702c5f122c239524a1c11f098523b62fb8fd890d715a432f915c90cb219478384451e052196224844d2035212e1cd868a906f032c3e8c025047917660488672851f00f40488673110500f604885d9051e3e0401e880510de1f4429e886a8fa3219429592c906be197433c81690f8712bc2edc7b30eb6140a27fc5351f9900f62ec828f01223e043e1803d09fe241c3e885210bb51f4612f85f905ee0d7c41b8e0489ff0d7c2fc9022807b176414780911f0213fc3e1803d12861f448cf88ec8fa3241c046808b128601b449f8087004e004c221809720c500f62ec828f01223e0427f87c3010e022401e890f0fa223a404b8f11106f05a42edc53d120500f62ec828f01223e0427f87c306be19e404380890a5600f42ed88f7012e3c4429e92d88bb7199c32e8fcd25a6109a01ec5d9051e02447c084ff0f8614ac3e8803d0be214ac2ed403d811a022c04485ef0caa145c30f803c8fa30234045806d010e009c00987d08f87208c3e188168fa3182c7d747c38f86147429e881e8f871f442edc66706be401a27fc0910bb20a3c7c0808d01161f0c297853509fe097c2ed881f20d2204a2edc2f70cba097c2fc851906be19e43418e050df6212c7be44ff8bb20a3c0488f810f8614d429785190d0a0bdc333835f0cba19e427f803d106e23dc96c85da906f024404680130116009403685ef0cae08c418944ff811a022c3e88817103e20bc25785ef0ace457201ec2f706be19e40438089007a23dc96c8836807b199c32e80cb011a021c0458025011201b42f785670af2091401e90ad0c0a025c8ae8f1109fe24dc2e1892ca15b42b4474915d095e23aa3e1c5190d0a0bdc333835f0cba19e4046808b1046241c3e18531125612bc0b490bb128601b42f7893f0ace180c8ae50bb85ee0d7c2fc930e8f87024441188ed012e241c0468087004e004c04580891e8e3c4412f87c300da24fc831c3d507763d5a7c0c95b120e21bc17b86670cba19e4046808b1f021a1428c85390a6623b449584af20c6250c12f9069885643ea831c08d011601b42f7893f0ace0eec82fc79720b71d3c2604f8192b621bc3338087011206e408f8f80a0ab14a421350518e9e1e5a7c0c9070cde13cc965867112551d163078686851f1764147874491ff10ac89847d1811a022c2fc8603105e01b441347458fa2197404680891f021d1428c85230a361f84481913b2596145c3d188ff095640d63a9919a8e8b40d40eb835f0cba19e404680870e8a1dc42aa8479227a1e9439385f10c0a42b4827c53908d940d62a6835f0cf2032c064801b010e02240d9871d023e4b6c302905926193e0604888170a461d143b88e331e97075c1c74e558c0a42b23e8c35f0cba19e4964880510ca148c3dc874f0ee2148c04380891c66075c0db81b30a661f42719c5230aa11f4608f91b2851f0a3c3e8886490bb16cc49847d18bb20a3c32e852706be19e43e886032429212e1c6809705a20a5a3e8c6670a4e0d7c32e86790fa2109a41bc0971e211f46046808b0bfe17e441b806d121d0a3e29385d906be197433c8091051e1f4433391b70f4a1c9c2ff85f90c0620de4aa861f12a11f469649059024a1f42147c08d011601b4293818b06be197433c8087011220dc89e87a50e4e17c42fc86870f86413c1478f10906f0234045806d06be197433c92c910f61a0c12f86fb0ba217542df887f10ba21dc30785710b36166410f83c50532025c430474586be197433c87ab0f7244f496445d9812220dc4218745100214ac1b082f70cce19e42ec48479f2a3e040c78eec8bb70234043802700260224788905d089a112482d905f09360f3a2ecc65d011a022c8db87a50e4e17c479b8841108e1e642b385ef109a17642ed90fa908f023404484ab095e1c5442247458cce256c4238745095e3f4c29988448e8b148c0468087011246dc3d287ab0e921dc47a584c30982075c08f8555037214e44208451088a3d62048d2c7067e39540488e330e8a212a811c52b0cce401e33c8fdf8cba109a7e9c08d011212ac257851710893f3630892f29f5f11bc236849107a5212e2e8884f0b7e188c4254f37811a022c79b4f71a0f2)) (q (ReplayFast.packedGroup 6 0x1fb218ec4031c9d01be285848700de04ec18e815702b206bc23c806900c613c421183b10f2e13149878862898b12b426287490ed638ca3cbd30f10d901be18e84870a16055c0ac806f035e11e40348063119e246c21188fd0762148c2a891bb0991142e18e806f019a4744061848703fe06bc23c806900c61e5c48e8f7502b6108c45683b10a1619b42568f810989247603380650eb11e5e18e80cd23a2030c24381ff00ce019498d875984a23f7218ec06f019a4744061848703fe06bc23c806900ca018c9868e571eea142c21188ad076212b498d806500c601a473380671cb616946f58ded063619b448e84cf0b5e1d642b38797063a398a986c0cd23a2030c24381ff00ce018c986813b0a1639f4742c3211d094c3606691d1018607fc98e806300d23a240338e7d0b4a033c0618065263e16bc311865705e20cdc9868e80a63f4c3c43a531da3a2121c98dd30f25d501be06691d10186121c0ff81af00d2019c032840f11fe142c3fa813b25d601bc2d78657066d1fd6034806500c6100c733406f80de1fd23f6c40f11fd01be06680c303fe01bc47f81e30fd923fe034806308063a223fac5c111791fb62e08940890f06bc3f684870c4617043f847eda3a206bc23c806900c61fa43eb87d909d6108c3f187df076212b429184c10e8e1d243ad876b0aa2077c3e4806900c611e421187f5078a1fb493885c70ff11fd601080110fb60f5424187f90c1e1a1c299861f0fca23fc3fa53198c1e1662985c06500c64c2a88cc4050816446274ec5fb262d247643a890d1282247429184ad02763a7219ec33d0ce54c5630b8686890f1fa424387f8a61f0cec95f530d90ae0b6443e494d90e208dc4a6530b9ede4c2c725806500c639860aa8e60a61701947b780631d053dbe985815902b63dba985cf9502ae3f8a984d16110514c1e73581551ca54c1606184a90c22128a97dc5f522b94bae43681e310ad4b26964919a9eeb234c3ec81e3115120860ac815b1ee9142e48d81e3116106be33981af067e142a405d2d907a5142e061850b101620843f481df0f924bec3ec92eb21df01a4033840704a243ba975c06900ce018c76d8ead0b4a173483dc7f1116b4b643f6482180d2019c03181e303b6234c410806f116a3b6c9758eac916b030c97d480b818622a445a87d700de0774405907b25f712a493884a2a0f701a403380631db64bec756450b819a030c0ff907b0a1612a297dc5a50b9a22f496c88b88a17142c83d52eb8b4a17344a092d91279142e03380630a1639f412786371d01142e31b92fa835f19cc28584eb067e06bc19f833b260a03340338065260e094412c8ff90a96056497590d90f9e1f5c1b487d2a60f019c0328063260e3a8472d8ea506fe215c458813b0fad4c1e03280630496093c7498e5f1d760c441908e4902aa1f3a982c0cd018607fc0338063035e4c0697d8e7d049e3a020d7c0cf018606ba97dc25104b241c2975c0cd018607fc00e801105f64bac18b81330a6605f4343928b036d4bce14e82e8a5d70d4c1aa850d0a221a1c32d82a30bd21bc28d4c5330d0d43860338063260d42ce72482511f4d2416033806506020cda285c4eb00d2018c211833b0a1522b63ef890503c622b283dc06700c63a34128907a9d3b133c8d484c08a17033c0618e9d0a1642cc307863b067e08ac17450b380420074008801f07aa1844343830b0a62187c31184bd0355142e74e90b30b2e4b64034806700ca018c2858edb1cd63ab42d2891d0fe204ec43a450ba5b23a7406780cd0186019c12c825121c2152c176829d0d0e18b4285806ca1673a7406680210022007c1ea82310c321a1c298854a9d3b019c03192eb2166094474e52eb80ce018c12582571d594b8e3f887d907ba1f8a8f4c617045647a418952db8c2e168296cc06900ce4b5e2b885aea5931d4c3b452bf80ce019419a52bba37a0e12939c6550cb20872936c28124c30c041aa522180924982352c39f0871026628881888017085411e4005868e0a1c002816b0006002c91040058da647ac91c86a504ca001404c522185724882911c4b524230eb432d51b380a60f52271c11709c6054a491c5411245368e0db82bf021a06225ecc3ad0875248e33289230a7a3652566c79f0f121782491c6650c8a191c32486670cc646cc6508d9f124a248c5ec865d0a8618ac31380d3159a31041808da309f62494491835306aa096c0b192111a6645248aa92158f121d82908c0d3092e484413d80a70c3247da908c029047647fe0a68336959b368c1ae915f1a6647fc30c8b69159a4be28ffc4971b4613ec56692f916d2029c8fbc6bf22f12b360b1816923422b328d9cbd91b3e150c31589251246034c0fa9210904b24240928824a35b01940a6802301a545d6290867705ee05a48d6513b808a474a25fc64f097e163a39dc3670e7544ae34281b7036a012c059446f886a11ba881c5710b3143f639e877ea183166c2cc805523ed1cee302809708ab1e7c39d8454a177186405682b0a15b0f041e4802ea0d30234045926ca0c716ec4b05023807a173c0488673204625ac2e58e5d12a9408e2e880910ce600f480dc5c70bb339744ac403d807a176445392c5007a176445385bf0c46227a803c6750c3e22827ecc523111d3e063a38f658ea6133a41bc1251ec900f641b803c9efb12b488148378122) (q (ReplayFast.packedGroup 6 0x1322986c56d24594c263bd87870bcd3e8e7d1913ca60b124c1e28422a5f319441a7515b8cea456a975c1df0aa54b8e2f98de0a5430ee4866528f858a0bc2945c1dd13b9493609f880ea49704fc46651d98cbe44628e5c6650f7546ee10982cb050144b60ef8ccca23319d42fa856b22b544566f485fb1bbd368e29b8da2800b0af4002473b8a5a1cea102c1c704090c961929312a1df0d7c97c4239839208e2368c2c10da1395e2fa8e568fe30d843f846e18c1a1b82237c53108dd43b6078928a883b00ec20e50eb8c224762132c2c104c91ef601987bc898b14e426250cd8bea4a82865c2cf251d41ee291923a8177044c05d4e9b8c1e3a6a04cc1d301313cde3028f36a00f19e4803410983a6042283bc04b24991bc62f586f08d5b0b2c356502d8c9e141a7ffc4d90e253f1e241854e8d231a448a14f81841608f27bac301065d3d8616382429e2f082c1204edb8ae618242cd438b87161d62769c2fb06a93b1e925835d06c22a0a742c74909852aae28e8aaa9caf0eec9504e3f9c7e395c2fe85fb1a99395e71f8ddd0c02356271fc5f30bee17d46a74aab8a5614a45554e3b946628141dd8a0e9c5b17442dd8d18949703d417848d38ba6174468948b59b120eec6ab409982360262456ca49149e0eec525480b841a08c23fac1d3244d1fc629091ca8fd315f401746eb84261baa3dac2e90c260bc23acc0f903ee07fc17482f10ddb14dc20246e184e60aba2e4c2c7047d123e15e80e90c62123a027c04f015d04e60408107038a1a2a039c39708ea114401f80730f821a8c09c873107c90f468e9801907e10aee06180110dda02ba09fc13f0eb1050e29c81ba827f04fc2038143057604fc72783fb07a2395a0a1c06500c60aec0a187f51cd5142e2ab86868577050c1fd850b057604fc031855b1159157e30a914a863b147425784c08577157c1fd813f063a1b842e48157004200441e983cf11a64b6403380630f6a169475682bb1cf91ed64868125261117262e483fb027e008400883d325b21fc497146e1863a05542e486e10a9a01ba370c31d02aa04fc1fd802100221fa437084e910164b8a370c31d02aa1fa41fd86c38a8213d22dec4bd0cb516e63b887228abf100c09f4143880e04fe1fd813f02860aec20790ee89ef0b5c1b18388857703340618e3f0aca07e4133d161094507a62068e2c828704fc0a1806700d2094483b414383d2050c877813e83d3103c09f4143827e050c12880c307f6128c09f8069063a019c0f48f4108be103487541e980ca01a40338fff0206030c2518443006a0aec35191f10f6a132c27b414382860fec2af88b4828704fc18e815b023e0afc3e480cd03160074034831d027e050c3f681830a5e065c1fd868707a210347b041438316030c00880b10a6a0fec45a413f80d2018c18e83fb00ca3b1c73381030b72050c7448155038204fc8f886e10eb2099c76d855f03d2036474241e98abe1534031806900ca399c0e0815503d2065c74242678a9a018c03480651cce07040818155027e47c437080cd0186004407381e90316065c0c68e3b1cee02c4057826722dd0aee0cb80d90135050e034806300ca399c08185bd10da0dec031806900ca399c76781c900ce3aa41c58ebf05760c840a186c30e320dda2dec5651da614dc2de4ed3818644522dcc06300d23cac18e80651cce16e40aa855d1d1116f61fd85bc8b7316e479583fb1da614d42dec5bd1e2d16e6795806300d20194733831d0aca3a240aa8ed3092a1fe42dc85c520f53b4e3ef83fb00d2018c01080110fb60f3c1da8ed29e570fec26584f09e2f01a40318edd915a3b4c2048eda9d0b38ec45ac6870186118c45a84a49cdb01a403385ae915b100c45648e787f6239a72bc06500c60ffc7324e4f8abe1a1a71fc565260938b6207912c923b183c881445d84be44ca1e8c0c308ba0f4425248b5802247ec202c6130d0d0c763ac855b063a101445a891c9bd73b742268e3e921305f493048e791de239c1db8908916b0fec03180210022100c1ff88b51dad2476202831d07f601a4031802100223b6c20488b51da5246e28e92e0880b10343ac831d0ab60fec03480210022101445a91192239101618e87590ab6155c1fd806900ce0c4434388d31236101487582492195246e03390ed04924332469c02100220f4c30a83ce916b0f4c1e7861511a516f6010801107a61a4c1e7431d80d2018c18e8e4f0b7a103c7e345bd916a0fec061855b00de252425485bd0c46250218ec40712360c743f8c4e900dd0c76031831d0fe1246e1fd891b09ef01bc27b491b80c60c762ad831d1ca522d62a687588fe30fec27c45c98ffa16f43f885c9116923fe2b8859a91a700740089161026522b61ff8ed690db033406181fe8fdb1fb481681931e551fb60cb818d1e2d1e5e2ca925e8eb30fec285c06f09f1131630c80ad08e10f4601080110c22183c1e84487835e390c714818f1c8106be0d78e2f032639b20d7c197031a38b2037d1d1035e0334061806700ca121c0ff806f09d64c3c262850b11a63dd44668e330a461dac3a487970a8a234497081570eb11e5e7ba80cd018607fc033806500c639f47428e568a17033406181ff081e23fc3fa8155063a142c034806308063b1a285c31100d2019c03184031d32092c754431d80d2018c18e44c5819a030c0ff885b25d6) (ReplayFast.packedGroup 6 0x47c90c52afa55e4fd29d1d3a30be617e42fa8b7ca8db15ac8ae546b8ad6178aa34c5230a3635aaa32c5230a36338a6dec6770cea36f2a2bd45728aa13c4a328e8a9b6719dc33a8db2a8cf03cc0dd546584f6134c95854639992174c63952f18f3e15ac978546189d612f29d2d3a5099d517e653836316d9517690884408f5f1ebca2dd2150bc1516601684bca8af3b4c0be817509d6152aa2ac2cd1d15505ea0b93f4a6cb4d943ce545382fa0d52a24c1e3132d4f762e68cd2a6eb1734639531b86c64f7288cc65f085619dc3d9911926ea512239ec42b07760c7498d874d02c61e2439e8358a8a30eec9ed544f8ea61eca9aed35d26bd1d9e2588766a753507c5184b2b84422caa50ec5230cc228723b3d3a90ecd513631d918b0845512e36783f8a8931d6ca0a4a1d943a2db4a0f8ca6a88f0834a18544587624c629dac02d2769510e167800aa86b50d4a20c17d1da54dc633a85f926e137ee3328dfaa86b50d417d83550e8a069c18b8227287f50c4745543d8c0a507aa1dc75b27e950e625a9164a86b0bec74586eb059a09ec016821b286950de0b18502a86b18b432d93b52867137c2d75431859a09ea96ed2dd0edd4b26964854ea85f1984a0f542d8b5e18b2a15c25b1d1550a616c8b22a84f0b5c1b192dea8470d8c3d9875b28464fba884c51b22121402a12c4b50cb5508e0b18ed2a8430cec8dc541f86c650760f19316a8370d8c8af5419826208bc18b54178ebe1d2c18e519b8962466aa0ac42b0a09504e2418632a8230ec4960540f87921672a06c3b10b4147fe18093bd24ba47fc37893e8a81714a46a35409841616baa03c21f05351ea63b487a8a80b16bca01c2cf0479500610693c0a7ff1a2439483bca7fb087c2ce53fb8ae216729f5c17527d54fe630788fea7ef183c2d053e787da16ba69bcd3727cd464e8c991b6a7eb12bc3d453f3836a06e407680b2a7e310ac98d53ef895e45229f6c017005a0f3a69dc7490e4e19dc32686751a7613029f5c3010de2152c9f4c4e10cb54f9e9f385250a36348a9f3cd250a3e35a29f2cccf0a4a339269dcd3b076a33f29f1c6770cea35b29f0c6670cc62f229efc5230a3a36ba9eec2d307053296291851d19494b36043808d01824b329edc4ad25811f6609f87d8a637147498d53b5805212f49da53d9860e0d4a9ebc51b1ae14f560448354a39b03ec8e653d38ada178a9e8c06300d2030c253842286af0d541ab808b060d4f3e044808b06ad4f36183802f279705e41aa4307860e0c240174105811204129e4c1ff036d4efe1ab808b277d4f1e0da81b901da07fa9e2c6770cea36fa9e1c6770cea2f7a9e0c2c504f54efe8d382cd06ad4ef6180939b066d4eee1a993b98de2196a9dbc7b30eb645229dac3070aee196a898d10922612e1e5c385f70bf217cc5a953a7a74e17e42f98b8aa7674ecc2fb85f916a94ece5c486051ab54ec60f78390a75f17cc2fc8b74a75b0fc42d7532f8c2a4cba8ffc30106a60d54375817502f247fa9b9c67726e54eae393871f07114e9e6f485ff17113566291851b1ad92e1e9d38d590c0a2e1a9d4c75f0eae466a9d3c5fd0bfe2d429d2c7570ebd4e8e9d185ff0bf62dea9d1cddd0c062e1a529cae50c06294a9d0d3a10a3e146c6a453a19b5e149469f539f8afa196a9ced39d1b5e1484570539d8a36149c56b539b8dd60d4a9ccc25b22b546468c891b6a72f17d42fc8a4ea72b4e5455b852515c14e5629685271a914e4e2fb85f51a4d4e46180865aa71f12c45ab538da71a146c2908abca71b35a42938abaa717180c39353858a3a4e1282dd05b0efd4e262579387895a365a568c52b15a1473629c91cca70b0eec98d53838a3a14a469c538187760ee466d537f8b1245726d6c51d0a4636b29bec60126f70eec9604ad18a3a148c5685379847a16ba9bbc05507a54dd60b1825b06b14dce25792c0a6e30d8c3dc4d378a3a14a42918d36a69b125421e478b81da02ba39ec25b0f6d114e9a6877e85270eec29487870f161dcc39e8e570526114a9b7c5290f3d43c6335868c879716842cd83cb21e14db6164863aa583198496050fd88a643f42c7536b809a02da9b4c3bb0bee19843dc879d22321cf43b984530516395a908c3ab24214d762fa935ca6cf025c14c53658ee6395a9b1c2d108f218ea9b0c6f10b5d4d7e9af86030c022d429afcb7b0c0a35329aec5f90bee2d328a7d14f05314d6e9ab9359154e149455e53598a4e14b469253578a52148c2958aaca6ab01340585353958a14b4697535183be0e8a9a7c5f70bea35429a6c74f09914d2e0ef9234a693023c15a53258bee4c928f1d1e309914d1e1d58440a68b077c0ed8a24a5174a2c544534383be26029a0c1df06d23e8a471c13f11c522a609f88a8a67f1c341a7533d8cca109a99dc2c5050116e62dc8388a2131d7488453398f121eda99bc4b5005d48d691a91b68f6f17d43db43ad875a1102806c5390f4a1eac3a4877120194cc63a7877ea05b0b349984641a05a18fc32085e7266b4854283502d8f66456c3ad902ca6670eb41cf8598a6630a040168440a65f0f14881532d86624cae0e8811303054ca607d84a8a447488c220532783be0682992c56d22b54c8e07e82f0a64345ec32d531f805e0c2498ec4b70cb54c6e25787af23621302989d17308451da63ad8768a61f049433850c7a18e))))) (q (q (q (ReplayFast.packedGroup 6 0x128c31d5469a2ca4faca345477a7c6196aa39d3eb0cb551c631d936d246551a60978314a8a300d4038543f85861cfaa1bc7830bc550ce307943304fd50d608b865aa86717bc3108278a85b166c32b85750aee0c5ca11c12f005d4fae17e82ff005d4f8e1818305005d4f76167823ea797191c260538fa71e4f1a9dec319062e0be41a053b782e606ca9d4c4b7060a196a9cdc22b0569413e056904ea42b196419750d780a60f3c17c81e6821f043c088865a9d73485486b82511d714e3e0e781b4a70314e40b7537b831206ca9bac1ff03654da62df8940a6c323149afc5bf11794cc643a85bf110149f60f880d30146368a90ac24f04b23a8a82ac65d20a947fe115859ea233028c1584d958d7e11b26c9c4af0a3a176a6b6ce791d15358e5d189e10276327a41ec13f107934ee0be85169a6315ac2f04d21885634d2655c4af095a365264bc3bb0a524dca146c5cb05192f4e1a0831296af12bc2568c96851b0bec146429387760a4a146cb5705192d9e998831c96af150400f4b458a3a12b4336813b28f2133c0b18755036a1d244a14b2b803e2bfe29b86868e7b0cfc1c74497a362140a146d215051a125c39e87af8f5e147428f8d2e8f5f35c42948d3e8e7b485400f84ed0e7a147428f85cd199d1cf600f84ed0e7a14a49ee473d803e13b49b0467d8b8e363a1dbc17506a90a4e1dc8cde851b007c29b8497051a07cc1c886870c6a186a146c4970cfa0a341db8b6305262e221dbc67d092e0a34988867726ba0edc6c68ccb1ab60d8c9bd43b78cfa125c146931126ba197c1db873d190a4dc41aa8763286d0ede9888c951a5e0d8c5e98354851b007c27691ff06aa49f40b1828d26be0edc5838b670cda51cc4cd43b7879a47fc90a843d076e1cf42e68b36876f2bfc5ab8b39168e0edc215898f02764062146c35502c60a343d784af0962358a3d7c01f09da47fc33b935d0f5e4e04960836326e91ebe6b18bcb0cda51cc506428da6ba0a3425784b1190e34841b19118851b007c276835502c647fc32f87af0e7a0a349b447af8a061d8c9b88b9b190e19b49cd813b13a919f624b935d242a19f45a293c51ae2365ca288d3e8cfb485400f867d0b9a13b459d467da42a007c276867d0f5e364c2568d6c8f5f48549ae865f16560d8c9b893610e9e12b43d78d308cfb007c27691ff26ba485432f8cab0cfa190c33a93e3278634ec6c98a1f0eaa4662655d35d242a4e3c6558d6d27020d8c960538fa42a2cac32f93710e9e0d8c9ae921526c21ebc96083b919a54d862e68ce296572cac644535f895e4e3a988c4af0962359a24bd215003e4f2c9ea8355092e4eea94ac27b06a5125e0ba84bd0042079c1d5849724330b341a944978a6e125c23480a501a5125e24b80d2a42b14f400f4e578ba2371a5eed21522912f4e0b18bd28a0b178490a850497a719d428f93b696db196c3f4c57b0fd12d7e9cf802e968b32bc1b18b6e8f871bd438f44538776114c72b479b896a1b9a213c6030bea2e2200fd435003e1f0c2138d73286a0bec3cd93bf02fa3a2c6d4943f041a460418b8339023e4c445f1479ba86a2dc46e286750bf251046d4851d196219742e88dc7284649c46a044278f86007ca1a8427277e05f4a34879b05f63a2ca1f86eb041a086c8c083170672047c50e874f0f5646dc33286630cce4eec5f5943317a5287626184ab0cb51e6ea1a801f084e4efc0be8d6b28d2058c3e182fb1d1650fc106821b23020ce45e3913d0f4a1d7432d84ab0a05109e3e1801f286a2d14213943524320bec5bd8b05227a1e943ae944116da12bc1aa816322922d3493885d116f9109e3e19435003e2d14291865d286a109c65e935f288236cc9d444278a461974a1a86750bf22d7c1b1879b24c2058c0be8427143a191c146479b8cba19d42fc83630f3e1be49b887630e9e1e7494a82fb26c22f7425784c3023e0c5c10f835502c64fbc5de927117de50ac3cd53618a8a472c5e94b5fa86a2d7c90cd261277a49740be93ea96bf0bec5cf86672882329c3dd875f06aa058c9f78c7f24e2174465f4b458ba216fc6c086231af91f0e00f9457286a360ca1a94571b920bec9df816302fa3a2c6db943f041a0c5c08f891b28761d1a26fc7c31da5007e2e594770a8a007ca2b8dd31af636bc9ef85f529010a3626f9370803f51dc5af82fb27aa007c2e5828c8f87058c9fa47af87764d9490c84c8851b1514a2b8ed31d16058c1468b8916de17d42b587c3171649c43d78b548f871bac2d885c5170a2d141f69360851b3a2c12d8ed302c6515c2a293c50a46197c30185c7051a332c6df83630f85137e3b18502851b180c29185450cbe0a341b192f085271cf45aa428d8ad6180c6578ccd24e2321421583bb21fa0a4c2f382890519007e9df81751d1650fc9dd82cd0de21bac00f84df28e250b25afc5cb28ee515c2a28d710a3636345af948185f64efc0b18e8b2776096c255946b242a140aa3fc5b51b754d9632f867526c92d7e30185f516bd51f62e38dc0a8f7171c66654798cda51caa3bd45709e551d61a09180a8e704ec9cd54718c4a0b7c9d2d3b101a54e6e9d28502a6634cc486653698b9a31a2595cc7b192e2cac1dd84ad20b6395a3d7c42b0f5d43f633a9368851b0a3487e4f7586024e6c7ba40a98152050a9afc5f122c24d7aa37c16303694da62159368a433) (ReplayFast.packedGroup 6 0x3dec0c78f8e9e233c940c68f10a8d7064c8135457a8ae16fc2e585d11bb1515ea2b8de10b76376aa2bc5b50b8e379a9edc5cd1bc11f463e880d287b701841ed86aaa7874ac413c4fd583863f529c6c03300e14e2e2ff85fb16790d3617b834ca703074c0c0537383aa05427b6cf6d297e39229b4c08301023c329b1cd3502762f0a374c0f70dd12a2e3068afe92ff2b6c4bf81e315154d6610982cb04794d367c0804725e3031c8b952a98226527281ac0f303fd0e961d283f896a3496c542c2f90672014418a4979950a078c0ef8978950b275c0ee8a849693042c0a74b11859e090a57ec52b1fbd2926239848c9083149c98b483f962220fc5aa85d10c462d4a41fc67316224bc457e934d16a617442e385d316aa2d3459b833f0ae213b45928b4b107e166c2ce85f10c120ec42758b5114922d1c5a486750a464f6a41fc98d067e2c94113830b168e13b45a581e30ae21984291883f220617c430492a8907f148c41f8841076242b498e8b49095a463c81a8746a69b188c58852a996a219d498b8a4986ca0d745244b11a5e22bf441f8841169e16fc2e085b50b7619ac11b8b55166e2d345a984eb0c1e2d24339833f164a263409d84ed16962d1c0f18661095a148c9a686550ace15cc7e68b510cea4aa423c85550ed61d243cc907b05ee0494524cb1128ae2922954c63b26da478495481511fb94d36307859b26323c5c113830b215a106c31d936d0cb64aa408b8fdca5e34d342df8b4f25e22d249ac8b530f262d542e58b4d123a183c1d88b471db21a448c753598ba24d32978d2f1269b1e4c5aa52f185f220fc42085bf0b9617445a78b4d16a615c4a4493f897b319545ec8516a4571d443a487250ed60e249b18554a3fb0ce48dc51ed867248928c8c05529251c3638685028d43197c978442d9bbe18046ad427584ea09b400f409f873611dc0308085038a1ad48f2871b23fa1a84216922b02d2027a816c6110c320baa7e6c21504810f9623b839b07c93db60ad81591ed93f1e2f6843a9f5f14947e34f73819e1834309862c9d3b21f4241885e9293148c8c8493d927a01bc4a44d9580ce01940318e5b1fba095c0ad8feb06223da249ec93d26d1251617b8369064524f6311893c92831d248c7493d928a25042e3893c92834b644a285bb12811afe21e8611269a1afa69dc5ad27b91b460e386d09a6314cca524bf3815a4e025efc5f51a612f5e2998d3a979717d4a354bc18a564d62568cad127192ece2f6902c88df182c237441d81b21072112c617044901ce02e8072974719d47e64a658bf23eba27ec67709f926ce32f8e9c88d701748f643e983860fa2234c46b0d0a11a243cc04723891eee32f938a85c319e4291866106ba478a16dc2e105b6034a1dcc5431b460aa41c841a187721a042ae853d17be06845fd89b314ca14dc2a08bd70cca12c45e587bb0ebe140c0b18878936714f45ef81a117f626cc2a08bd70cca4c3c5e543b987722f2c4d981a117f614f45ef853714ca4c3c332854117ad0ee629e8bdf0a822f5c0d08bfb0cca4f0c32e8bcb0a3a1eec1dc4879836a047c34884c287733dcc3ce41a1834247445d141a189da2ecc2ab81a106c61a1c58384050c2e2fe42e28bec834326cc1dc8a6503b606821dcc3b9179653542ab853d17be13b45d9887b0a8621e40698bf317820ed4343851d0be24dca5f9d3c317be19840528d950be246840b18d9283432f2ca6a855d0aae14f45ef851d278613a45eb84ad0cc213b44d9812509861d1c3a8874b0eb61b6c28081a1011e2fcc6ca85f10f392fce5e58bb317820ed42248097213e2c1c98a83cc899b014c8c68132877318ac5f9854117ae14f45ef84b129aa13b45d98bcb07721d5426654d983b61b62a6bc5351ee55356a6a849b1766188c2e08bf280ef011403b54d597f253642768bfb29aa18aca6b54d997f2174c5d954d790f621e42a1849ca47f0b648b343b98e921d74a6b853d17be147418e850107620ed41dc8425178248fc5f654d78a3214d426083b5178153562db8bf28db31484257812509861b643f854d3871a4a9e16492a6a9a307d41c854cf83be149c2a854cda99a37a42fe8d5aa99b17cc2fb8d5ca9970ad415982db0501532602491d2a793022404393c8a98f4f8c98e40eb81d602ca63ccc7918f614a464454c58a3a14a4475400581b60012a61c5a10b3615d41e754c18a3a4dcaa5fc15b02aa397aa5ec1f3057d4f969f285230a523352112c577044a166aa5dc1cb031152e61828188a96f15dca5642dd85660ad416e8280a8d308bca3454b5837606dc09794b49edf0be43734e6184be0a5263cc51d0a3e31e2725cf6f1d06398472551318a3644c2a5ac089005d52cea598d7b0a4a34baa59c5230a5235229e4c0c101924f22a58c189036d524e0469492a95f05e409781b8a95b183c2cd54ab8a461552a54c5230a4a31e2a53c0c101960ba2a52c12f02f606e28b5c67904be45aaa51c2c504f95286259865aa93f0314251549d83a20532a4dc0550b314dee17f937aa3c303448f05499841a09faa4bc2fb0629525612f91509a43365c6908da4a9270e7c0175491887e15d41cf859ea91f08dc6ba548d85c60ad2a45c3ab08715226a419439a63a50e2a43c5232565521617c832ea9070be432d429984be0a62a40c533097605ec21d8516a70f4c449c38d70a8f3)) (q (ReplayFast.packedGroup 6 0x16542d781e082cb05940b3868a82db016c046808700fa022c04490e51e7a410487190d101ae00cc0b2816708ee0e6c13082630d15024e060801322e60814049816d0f262584a7b8375114e259c01280cb047e022c46e87c6917f224c12f89328def097c449842b11191b2e9208f25031a1ac60c98f1e82db024c10280cb01821b2c0b6820501261b2c16894f701960304044860f123a4fe41d8821f0d620ba419e926106720be44b38851114e0c542fc8e61023e1bdc34392e90e96146425584c7122d20ae23b839b24b11b2e3658e5d29ee022c3c993cf12ce229c428825f1d5e0b4c46383391d611fb695b838e82db3974176409381261ac40b647c79d6a169474f46b19cba0812122d06312d505b606580c105d2036e9e79022813f1fb47bd4093840a53dc046808700fa022c044891f0d9609143e3888312ce231c9e792c7114e253c1b48e751d6638dc7688ebb1cc6098412f826301b611dc1cd81c5020e027c358868b085647ac049816c8dab4f3c4534245840a1b2c48f80cb004a20ac5328245117e4f3c442894f0b4a1b547524a65819600946f6482b840a1b2c0658025105629946f6c57126f12996a7b80cb004a0914316860f0c7611e42ad8a651bda37bc30794f7010e022c9e788a11fb2153c3b89371056220e26f7cdf90b4a37ba6f6d3cf113121ee33a8ded1be237dc190887a94cb4f3c44f495d8a4e4baa415c2050d9620aa4a7c08b01123ad4a878e76905753dc06580c9003603043e892d70c5a183c31d855b105619542698599083613c2415c0cb29ee006c06480c10fa24b5c316860f0c76156c48f80870046004c0449201129e128c8b0813310563c8495e81af068e3902415c82b0b8220424a7ce5d0c1e18ec2ad867306ba53dc064808d010e022498284eb0836152c2d08517062214cc49281af100220bc169825f14c9249604680870116391c7288e491c525274726487785ae21da48fc08701164f3c01e86170561237612f8e5d10a121de12f90f490e7021c04481b310e6209c798889c8e673b942c68ef08e3720ac2da8826840b1b2c1024717846247b21bac08b01124a0a102c205124a0dd43c9950a8dab022c0448e9f068e39ba1bac79312c108164928e67040a16944a789610daa247c27583748dab169443b80c9011a021c01184cb02a617343f9813b1c5639a423b839b07ce1cc43a185c7049e257472f861f03c239ac06e844909190dd62e688dc840b032c0128245040a4b1c72d420581960094122808d1d560e6c23b80871c620224737808b1d3e0184064807d020e071475282c1068e0dd426582050a9613ec0b886d523d61c6c358843101b603742eb8ea103c23ab2102c55b0aba3ab473e80dd031e08121bac08b1d3e02247378ea5068e0b040e28107011a3aac23b80871c62018406480c100fa3a9c1fd83e50e5e1ccc39891e70e2e1abc0b5837501b2062c1bd81f71cf93a9e0458e9f011239bc7528347004e004ca8183ff07a63a9aa81c08b1d16222292cc06101ba496297bc01323da173c92d49258c46032c060808925ee19cc19f833b1da60bc443f8955117621cc44e82d906d23aea43fc0c90046052c2e385cd118621fc3fd88a311c20da42758e63027624924b1c84f12c6097c4514e67aa06399ca86550f868e3b3aa86c0891cee022c75a801b004e004c7678357068e229a922c08d010e14f449d842b11f612448bc4e678ce60cec0658025047a16bc32b80cb004a08f475480891cee022c75a80c900460d640a58e671d9e0d1c9225503aa06542c2da86730196009411f8ea9046e0cec439550b8b6a2562a84c02700260f52a83c0270026126c27f950587aa108aa81c961129e032401185cd11ba13ac0a6891f0fe6399c09d879310ed0f2e30a83caa97f15c42ba861509d643ac1fc94beaa0318542cc54ff8cea17dc2968726a9fb2b142918ae0a9f7149c2918abe94e729cc290851d14e129ce539852b186153e6a7c826f27b153e6017817f06ad53de045808d00d91b8613986e129eb0acc07780b0945b28b42418a06a9e7173c01e53a585b64e92a78c9ff144d53be396872888bf117c3885335893e18ea8aac5050856455432793348a0b17dc215851f0a094cce999843aa9db0cfca69435186a204249dd54d3a9a60e3aa75c2d929d30da4a73c67906ba459a3fac3ab0a1e110238ac7f50e2939861af8e6093ff188c51589ff0b8e2892a71c26f06b1501e02580b693ff188c51589ff265e539a4ffc9ff145a188c2e88a2a94270bf418949ffa9d2538c3118a2b13fe17f42b8867309d6284c3138a09095a28a4294867529da53844ca940706c653aaa03c5290cc24b043cf83b108a21be4a03859ca9db198431987910e9213041d891030c2e2654a1394eb867e276aa74c6231456539e2e989eea9cb538417554e38c4628ac16a899529c3185c11588fea9bf185c2cd54c7a98e00baa6ec1d306a9536e02d805d00c2399aa5fc3c5260a462c2d040eb8a5e14dc0c14043808603aaa35c04d23f546ae8c784ad23554bf625892fc9e2352fca358f10a9ab18542d054bf832e3c42a52c197031a3c2aa4ec44d050e20faa49c2cd05013e3e335823712891a5689983690d293e1e330852b0e4d3c5678a8193031a3ca278acf15032e40aa7bdcf7b1de53c967928ee69f0b3e140c78f989ef73e6c0c78f869e4b) (q (ReplayFast.packedGroup 6 0xfcc099441189b213ca1f9c53329690f669e788a71296146c33b80c90182021c04488c703fe4f241ae81b30a72047c48b88fb0cc2246c3a787b91e6e18042ec4375885617dca2d850082cf003c013816707e613ac1fc416782ce009c007835789b20fc2177c2c108d508e612882591f4d059e8e8800f07da04dc06580c9004a4f3c20b871302ce1a1428c91030ce60cec11e823904c714cc2a542398192023404384690046053406081ff002604cc439865f0472098c42c885510de21840ef83650cf2180498b4263811a021c23480c9004605344908f3120da22443ea8f03111908e60648023029a03040ff87cb101a206c4048823100a078c1b4813b1fc9059e007813707da4f3c20b808d010e1c4c23480c9018207fc20c801b004e004c01294b5047219cc0648023029a004c06480c103fe021c012801b004e52d419d80cb047a059c13180230266022431186270d0e17c443f887b10e6185c49281af0f96203440b8823285e20020b3c25102cd098e06580c10f6a1a1a11cc08d010e105c389846917824d5c40b416f87760b8209bc00f004e04dc27484ed07e104de09b862306e904de1ba85a3001e0f64046808b011225ac09b826306f649744ad88a7106a0bbc428831f12ce14f42a0816f08f616b449d8f33125223ec27e816925fa12c48299061209214143af82390c8a1d5c268431f8c1a41a2177c13704c60dd4007895b106a022c92e88a7011a009c044853d0a82189c49d83f11252259c0b485210962097c829850322aa49143b088fb0c2a1e245e5895882df003c04680870a6a18640b79179082211ea131c00f06ea04dc313896712d6009c04580892506229c29e854112760fc449484b1063e098c21588fb265e4bd2131c8c706ba25ac13180cb01820234045835710a20bbc16b825f21f10d5e33a808d01120d5c7048d93122d0d5e046808b068e05a4710883522be14dc8b788fa863f1504494853d127612c4463835d011a022418f84fd20c2389c0b4915f106a458c47d431f918e25ac06580c1011621441778876826f04dc1ba800f0192009c01189670d960fc44948153063e256c41a853d12764f3c01e835709fb491421586d486af023404488a7012205a482e431f92ce231c441866d0036009c00980890a7a24ec25885ad063e0da41ab88a6863f25ac463826301960304046808b01121f1c42882ef05ae0d8c80490f520ae444c86c8e25063e177c27e47c7a79e229c3e3851d122d1f1e1ae82f70cea39744ac865f28d91b5630c88fa8d9725ac1ba800f07da11ee2e988e486eb003c01383f909ce0fca1b6c08d011602248418347205d0cf6730825f286e1bca131c5fb0be62564a7b896683d317fc9494139a12205648084093880e07a2007c0930272003a130c1db048b3e4c79181932049025604a8f78840b3c7480f81931f1904e63c9813882db021c04481b3019203040ff8537020904e6339801b0192030406587d10272021c0448251279e059c0b68311020a06cc2ab81fe82db032c0608087011649e403e41678046004c09980c9018207dc04380890d964b1c4068809100a1f2c1b48ffd02ae3ea209cc33d01b501f6128825904ae42a2007c0cb0192006c060808b011204dc007807d12b604e4453801f06ea0d642e787d125de091209cc07d0272173c80d896a827300940658167047e024c128813712ce01f409c800f12b6252c12b82590026022c42885f904be0d7c8f6833924b6387448b852302d9059e0498251026e259c03e81390116059c2e7885104be0ce48684167848a25ac2e392d712b104e61a1805b0196032400d80c1011a021c04580890fa24b1c04890e51e7a410487190d11ff6035c01984770736098c130813880fb04dc4b3809304a2016c06580c900360304046808700fa022c04488c702ce1f4444193cf114e4b1c1b490d320863cfc8748ffd21ce098c13080d70066071408384771095059e463800f026e259c049825904a2016c06580c1011a021c03e808b004a022494188a702ce0ba4428825f219e43e487b8f4521ea08fc20384770736035c1b6836b0b4647d20b3c8c7114e0d7409b896704ae032c06081670f6a2bfc72e89590bea4f2428c8539122e4d9447d4167810e022c97f400f8daa20d409b89670126095c12c82510196004c0458025001e08fc11e8167040a11ec3e3885104be47b419c87ed21e51f1e30b850a88f7397406580c101160224174885104be42d4879904d062211ea102c835026e259c06580c90182022c4a58205118e07f40ef8e5d05d2214412f907c840b149c1b0813712ce08140b685f30bf225ac2e78850840b198448b416d8cf204dc4b3816d12d6174c472879f265e1a3ca0988fa82db19e42e7949510a1059e0658025047a04dc4b3809304b201ac4ac865f0b9a171c2fa88e512d6541c4a5816525ee231a0b2c52706c219e40ef93aa826f53dc4ac85b50b8e258430e896a801f20d4049816d026e059400780870116022481e8f39214e064c1888fa482cb0234043808921623d0c824819324d104de04380891e82411c857819306223eaa007c093010e0224203800f1e160d1c79f400f873611dc131825f04c2016c064807d0046022406b803302ca40fc81981670f82027435187310d36003c1f2938d026e132c0a68fce82cf175c046808908861124822904b2a12) (ReplayFast.packedGroup 6 0x13441a1801b026e06b4048800f010e008c009808905120fcc20889370b6e24c447f903902650a2609b8e5d09a20d0ca7b81ad01220a24007401b803613460d6800f279e4b1200dc09100360d0c09b94f7035a003c72e82898ba20a220b3c35f04be0b5c34a401b8cee04dca7b81ad0122003c00d8087004e004c012811f02ce13444188e5d296a4b4c427853712260d7c82c894689a317440074411826e39740d6831109a1059e0118013031604ca09bc137035a059c00743e5895e0db609284c28513021c04481b31062258c79041ad8122003c043808907ca06cc1f98289035a24cca7b861d10ba24b20d6c00f07ca004c0488087004a006c01394b5051214e49e79007011206cc08f87c70cba0db4a7b8e5d1142243c0d685df10990db6144800f09fa18742e5895085130f940098091010e009400d8027296a14e429b93cf200e02240d983f3023e1f1c007871705120db41418e0506be104428288b3115622bc87e88ba8a0b0d7c32e93710f3e1d3c3c485050e36097c046808b085623b484187ef03c624fa282c8eb123623a21b6c71707ca004c0488087004a006c01394b50a721f1c00785050d96021c04481b3023e0fcc9e78013004a006c01394b50a6e14e4144835d200e17dc38d85f7010e02240d9811f07e64f3c00980250036009ca5a8539051210ac1ae8013010e009400d8027296a14dc9e79007011206cc32e87270f721c7c3a786d50fc2241c0f1836d07091b5608f92e08a0b141436a42898026009c1ea9007011a022c4478893111a227425783bb0c02114c21591072582087c14485d910711c5e1f280130122021c012801b004e52d429c808903664f3c1f9811f0f8e1c5c44788930fa2223238bc3e50026024404380250036009ca5a85391cba02240d983f3023e1f1c38b8845107e210c3e8c42b0f6b246c2578757a28e1d1a38bc3e50026024404380250036009ca5a85391cba06b429b93cf200e02240d983f3023e1f1c007865d06be1c6c38b92c311d11c6e481905912551c5e12f835f07ca004c0488087004a006c01394b50a7239740d693cf200e1f1c007865d20260244046808b0856021c1f28013004a006c01394b50a7239740d68089036640e42f385672486166a1f2c3e5001e19bc37bc53d0bbb151427944ffa27a46bc89944118026009438b80da87cb02443e383e5082213fc9e785dd0a0a1b5437b881f1012209c409882f04be0d7c21591d88a0b003c2e785048def4f3c36a86cb026e24b444e848912a11b5600785cb109117761f2841109fe4f3c00786cb1f22024400785cb011a0224496889d0fde25440b481db085640ba244c25f091113fe30e84fc89130234043808b0112025c7a68f0d085605a44504411a9ee0244011801302664f3c72e8411103e211445f8f20882302441f28013004604cc9e780c1011a022c20887cb1012204c41788010856097c7d8908302b645cc75b4411a79e024404380891e421b543da8411121e23dc450884d024a025c0b48ee088234f3c37b842b107d0f9604680870fa211a427f87e7078a003c1f285cb12590f96046808708d20f141fd8013004604cc1d893cf200e13fc22180910f8e18bc007866f01121c6c79086d5082613cc04f84cb08ee0e6c1f2872f0e621cdc3a1842f0bba10443f687eb120e122409287568fdb003c32e872729821dac8e787e088234f3c1b2836706c2221420888388e37188c38d47e7801e1f5633784f88fa3003c249866f09fe13e23e3c01b010e009c00980250a321f543e394b5103e147c28d87d08fab021c04483f303661f54295852d0a4e23a427f89068fab205c29485230fa3204c27f88228f8f149c2908f3309fe24aa3dac00f0fce1f7421587f729ee1ed236ac08d010e022483686d5205e065c78c47b58fde18742d987f28eaf021c0448f9f1f16063c77b46d5811a021c044906d1f111b2e00785cb11e11766043808b24ed13f6748800e835b395479b883e8123032406081ad03fe07dc29b84fd0e8a06b400780910a0b172c45d40918122032406081ad03ee07fc29b8105023e141433c800f06ba172c36544fd812206b406480c103fe07dc29b8105023e141433c800f09fa17641ae86cb0b8624dc48989230ce11b2e32e892d121612bc28e84c30d0e1d3c2f887b88bb3003c45d85c3118513f604880c9018206b40fb81ff0a6e041434984fd29ee3974969811f0a0a19e4007865d0bb222cc457883b0bbf12bc1af909c8bb302440d680c9018207fc0fb8537020a047c282835d29ee3974969867903ae003c32e86830e4a176448984f71085176633c835d25a619743ce874b0bb219e41ae865d0d061c9427b89231fbd17667e984c28a0b4f3c007865d110a223c449851d0cee12bc33884c30d0e198c3a785f1113e1ee41b1862310723974007889d0b86228a27ed4c51206147c47441ad81b647b40128411002608c406d91fd035a104419c93cf0e8a13420d6c023002606b409944d1a9ee0304009917301960bb4007808b0ba2258c758825921e5104600785cf1cba3a5a0b3c5d112a904de2e5800e81230324060808d0046004c044813703f207dc099852f0a2e19649ea91fd01220c5209bc53d0112023429985170cb2032401192cb029a03040ff93d508f6408a007c00f026e059c208447b86720cc21f9c01b010e009c0118013004a)))) (q (q (ReplayFast.packedGroup 6 0x3baa0b5c00f00c605060189274827b0b3c9ee92ad002e3b948b980f51099039e0078063000e039c775824f04aa3b9c7728eed008e082c01783a70752497a073c00f006203d492388271dcd038623a83fd23dd020626c83f9004e213c01892471ec203e477180fd1dee000e776831b06563b7c0018eee807315cc2cf400d801e00340338ee7019e1a6a006c00f00621cb442c4007801a001c34e400d85923bac06380071dce00543954007859e001c770811b023200a401c400781c2003477380e71dbe071404083571de6001c080801d004600c416485ab01a6212c07c80fd1c523b8c77b815908ea1ccc23540e181ce3b7c0068ee70e663bac777813d01c2003477380e71dbe071404083571de601740038029006205048f286b30f7e0de40b587370e32132c77483430502175c2f68ef5073610c427d854b0aba0ddc1bf8ee282830d5c779801d004600c423a80d31dee03dc34b413d81c2003477380e71dbe07141ab8ef3020200ac1668eef1dd20c841a3820706f205c423b84fb1dea18a4220400d8052050400680e10b923baa006c141001a00a409e82cb058e3ba47778eeb04ca0de209ec14102790dce2ad854a801b0d5c779801d004600c423a8ef7059e493c00680d282d7039c76f8081038a0404003805d0d661c648f291e707d20dcc0b58ee306f6062c372437981ce3b7c04081c50202001c02e86b30e3247948f39281068e424c0c583e906f61b9477141419dde0d5c779801d004600c4167837908ea0504069437981ce0d5c16785ab0b463b7c0e280811de60174003801d004600c435986b50e321cd436980d30282100c1f3839b1dea1b441bc8ee906861d0e2f691ba8e670c84777472d81fa49d21abc02b06ae106471487331dce213c01482c70e591cce20c81cc8e5b16b411f46d380521cca132c31b0481081e36987192472081c190826505a6424a395c24d22e638a2073c0e70e563bac1638ee7104e0732395c85501ce031c36f40e78046039c362c69b1dcd1a7677380230d3700c412782511dd6212c7144697849a38a22d5c01d004600c406a80d2856f0d5414040e79072039a0e8c5ab0cb5050677b80fd001b03dc42c4007801a189c00382b7027b00a411f40e7805208f2006c2b7005200341408ee905823bba006c023056e0074003802b002a00a4183800d007308fc01bc5a90cb500360158023003a0054183811b06a9001e77382c31ddd000e0e4805d0072056400180070d2e1a6c39686bd028204f4265800d0fd63bcc23a87b1108e168c41740078072103c03840038392001c0018037027a3b9436292b50e6a168c3d885ad1de5017e425842280631a7471480311de61064395403981c6039c01c403180623b9c02f81cd84a238a202fc72b0e863bdc23a885d1dbe07447708081037a00c4773805f039a3b8c0738eef05861abc398883a90bb1d0c77b847500623b9c02f81bd039e3b8c07381d31dde3b8494682c306420204357846b0e620564714872b10770fec20f91f31de11d0e34e8e2908421a74714872b818a01ea34ec0310d2b0944773445786ba1a52072d2b10501038607280e100733b8c41d8e28806300c476f80c501a200e47149173002e20e411e403980623b7c0688eed0e560cac7c04031806238a401c8159039e3b8a018c0c5026a00c477580df84aa4824772403983aa073c76f8ee31c52037c0de80d1019a032442c82571dca3bb41058f81256a1d0c194831b0b4616a4779865b080e074c770928d217e00e436291831de21cd434e87e700e212ec00387b107ce3bdc23b845690b33bac42ac2591c51213e12c8eea8e8703442d692ac8e670c6c11e472fa3aa1cae12b8ee480930af477580fd248d00c607a91731dbe20ec771884f003200c402380490e663bbc3748ef11dee102441d8ee301ce017407a807b08323bcc23a83970e861cbc398872b108e0ef477484431f8e1fb241dd25510763b92427c1c31ddd213612a8eea822b0454a1a484b80c603d406948498686062c0c0484781060b0435748459dda0cac77347e783ce4a1a3a1c3e70b46169477393dd002e45ca074c0e907fa1d0c31887e6908707540a6483b84ae09547148eeb00c6003c953483986563bb2418c24f1dcd20be95c8ee8904f092c8c58ee49047028c0dd481f8c2244aa40dc61f1ee9200633a8800902f0144099481394022abc69c8d2718fe5364615480d8ad60dd2404cf11108d201626a865a850f037c9034285850e0a2c1428f00850f3bec1438fee900319dc33c8c468fe714e423347efa5363f123f6c7ed1f92113477b47ed88a2111477a42b9857242d415e90b885730ae416090bc828305640a047eb9a7616b401683f88e8322d46ed42ef81060bba246c05507a910be24687410e6e10ba3f3c44514911f862e58da08fa31aa424647c786ca257238dc71b04a2092c74a471ba156095c75147178e2e38d41278e308e2f094412c8f3a8dab074c28681848d971ba403e45df8bbe419c1288e7a8bbf095c1258e7c847308e485945b98232060211cc239049e391203ec5df00fa16e42ef807d1d2501de07b80768bbf095412b824b1d4116e61278e8e8a0b180459b44fd83c616e42a844d186c60d94523441181ea01ea1f9c52b0a5a34a2144c35d05ee0da496841ad84be43ca09bc66520a902462aa91cb0ed9006e2418554801f) (q (ReplayFast.packedGroup 6 0x3dfc1bf8f76845b08b42cc4df98cae19540a3811c8e1b2a442908cae845b40ec11685a0869b1c341a64df78ba22a3a6f8c52726a137be08e87e89bdb314c2938a7c9b270bc4156448186d20d3222acf870ed619841da8481109e15540cb8454988f390c12c8f929783077c4204b5f93e217d44fa4a85892a18ea535ca6b146617d451e4a6b8bf617cc5184a65940217ec502491f923e32d456e81db1451292651589e303be260a521cdd5225a2bd24b1c65901c925869c08516823304640c3495da79e469a1f2c51d07c9242e3ca890a82db0cfc0b647b58a3a1ed24acc5f91cc1255628f92fc8b0b4f3ca76428d8b0a0a320cec527033900160e3800492a318648da42a1854246fa4a7c04724b5252e0439248928f184ca464077884201da23ec60908f924fe03f936888bf03c422f493785f250e243cc06310f124ce330933c9263198482f492d8a3e5052320c6770c8101ce1fe807285bb184c16e492b8c024d92492c5ff284d114e29484528a2714549a3439b8a260e6a490c0512389247e48f81dd03c62a3248fd34313c1209e2e58d7e8ec71ee4a608763104e140248bc54f0a0211e421287f2922712ac32a94450981006e292801a921f0da445f490ba2c6007a481c65f05b24eaa2b7c5690ade4ffa39dc3b10e7523de11f92b50aee166a478c2e711d7183c99a48e9a5ae23fc472c2cf1f0123760f18e32918708ec10e48bf85ee40da45dc661213922d693083012659176e29081690bb522ce25792e10a06047ca3744318cc210c2457c365247d1a4629581250d2248ea09cc1391d8522ae32f866119cd228e279849b09e91c5611593bc886b0f1498c43d3886a1c5425d813300a6012c237429180a60f4a142c291050a3bfa450c0f903fd227e91b8330913b41cc7fd81591d45224e19d92248fe30d8484e46d782d20d840ed83690fe21b5c1a6489188562f742f044478962111c22785012362463a0ccc7630eba1ee43b581990aa1223e17c9488911b148c3308679262d0c8e8de83228073182401c48858f3600ba3ccc67905ee1e6243fc2df072121ee26d92a890ef18d4343487389b64dca437c657060a0c0c85693188ca715a4334865290c315247d6485d878a535242cc859148a0d74521485986c60d7c535485586ce0d84590484f8cc2478a426ced708923b52424c86520310a4604782851fda0a4480248478d9e0fc2422c017005204ca1e5c029005a4fb41e583d2907704c409787e89073014c933483189da44ea417d3cb236d11c62388531088211a2160c2c1058641ba413c445089644ba40fc051009a06e20fec0c1019207f2385c111266d0d2e2f1870b06951efe30686868f770be47b78b5e8f6304340c14737a14a11347974735809602c2399c6cf07bd1cbe92f86728e5712ec25c91648e3315443b485008b0300b416682788103160404047038c26207a36ec029002a08c2369c04723a51b4633c83611fbd1b1681d859c8d6b183413982b281d703ac34346b38c22452a355c22f22d91a863038e9b00aa11f234ec5f50d4111ae098846a8d3704c48b646978c263b2234ac62101a5172696a859c8b5715c4a0744fb950a47b226bc3ed25ad0e3e17c91ed067247f41c6838f065e014495b446b845245b2218c52b024a4272205cb8b16ee120c5aa43e9892208021cdc1d30a950e560e9818886f30c04a5c43778cb20cc21abc0d1047d0d0e171838c867b078c8eb42878c261864252426585fe04bc8be421586ce181404b852d229d084e2f993d2840f185c2cf41cd82f20d6415081b282d712b41dd8529098103a61b187ba81cf1c0c8c5863a81bf005409793f2810310d47dd4071a9fa14ac2938d7a80b7030c8e680fb232211b2024d3df27ae35ea018c0f1015d003633b86611b25002630c904e800f17fc2b6833c800711a430c91870a6211c2000c0e7018e030436280071dc6000407380c101be38a40188eef057a01247758ef700060022003c0e701f205ac77540018002039c06380c10d8a001c77980df1c5216b4040400781be11d40068ef68003037c7148695000e3bac000800981be1cbc71440078002037c7148253049a001c772820b1dcd001e07380c701be38a4126823d1dcd000677780e70186037c7148007039a3b9c02d8083010a3ba477a821300023bc48c88ee500123bdc07e82531dd5002600380831dd2084c0428ef501ce030c8c88ee501d22132000c05b0012000418d82071dbe072407380d501be38a40b58eeb01fa03e477b8ee3081605648ee807080b70c6c1038edf0392039c06a80df1c52016c35586af0dba47c410a80e9109d08561038edf0392039c06a80df1c52016c00380311dee4a4407e8ee31dd642fc1bf83e91dc2212414340e981ce037c71480f901d1081e1328207039a3b9c26b82151d8221140e6c0df039909967758831000e00c441c814a840f001c018814c82e30c2c3f340e781ce05ae06f885481cf039c7754141858a4bca09ed35923aa0aca074c0031dc5039e06f8e2901ce019c34a40e7801e050206fc0e701be05ac77540df81be039e09e85a301ce3bcc0078063000e031c07a80f71dd63bdc23a840302e23b9c12a8ee51dda011c7c0820b065200bc01b87e7072a0eac77883e71dea1cc40744171818e003c34d413d801e04f47738171018e1a6a0b8c13d001e018c018883124ea) (ReplayFast.packedGroup 6 0x4f3c745835526b20cec8b986c1018a021204ec42b270902162d480371cd6144c1fa82bf09e501769a68e2504160c2c023806322e603046fb80471c4a082c185831f0cb612ac03191730182144c92a86c1067613cc15f808500ba279464a8c11195e2a4438683e502d2125a02ec04706523894105841f231609ac185831f0cb612ac03191730182144c062886524aa1b0419d8bb309e60afc06a831b010a087c083805d129e1ab4997847d123a027416982d9171502769e2809d06c6072456b8ac515e62adc330915e83934af404f824508ea076c0e48e7b1c36085204eca5704c2267a02ec329026a49540df854d083e462c5d984790b460fec141809d101a522c02e431f9c4a495419481350d820cec0239173018213cc15f80c50616018c6f7853d03090af632f86611b0502160428bb308f2011c49b809d24b509ae1058d3a813b186420f918b0d820ac43a18468810b011c49b925b05060c7c3378bb31c4a082c20f830b24aa168c194813507f6018c20c918b269a45cc360831b018203546568def037e144c735865b291613cc2a6880d00bb0174000808504d63ed47db803f013909ae03f837f057a3e6c4158f9c810b06cc23c92bd06563ecc3188ab480bb06cc09a81bf04d6017495e8f511eba18c47af8ab480bb0174245808508e61aa42478f228d530dfc0aa8f531e1e01040c68e4889173cb41bf8f5484d7017401d84dd013a09ac84b409d88e6112424586a9013909ae84690a104d60af48ab4cad80c6011c1058e25061645cc06080c50b522192041c08300fe02147a648658a262192083c1010206041c3f48e051cd63a4a49bc41f22061a14712925504164cbc1158043037624742f8847d0ae219bc185804700c64d348b992e9018212e449b880109e6174489c89231fbe1fc655583e99cee2b0a18fce25083e0c2c92a804700c60c7c8b986c101820afc1f4894f265e11f448e92e90e5617444f18c93199232b46418a8f024a10ac3da43e9808e0c7c8c58e25083e495436082bf06160ca409a822b07d2203429e87f088a7049422947f1a2e603140608063030a37bc32d84ab0fe1203630991de8fe331e433785570d0e189c2f88801101a1fc42e18e6e8fe319744ee8c8d181204943f8480d951a2a1c544880d15010c7e3608047083e3a4423e925b063e4d648ea9262863f3a44023841f08fa496c18f85790cde3894105830b00c63a52748ce2506164954194804700c646ec9a6918b22e61b0406080c51d2206ec10581351d4619bc3dd811d09e615140c24ea38cde195474ace6b09e53a4620f86850852440c4a74bb39c4a107c023918b269a0cec7488bb3123a496c30991df09e53a46023917301824d34712820b0616018c6fbc5a91cd52ece023917301ee035406280c11c4a107c9a6833b0d82462c18592550652018c20c84f323fa04d402e820b057e16a401b851307ea3b4c0df8df7213e3e7c79790992146423c81880410326001415e908517661ab439b90a5050611dc3e04df79bee3c6c0aa89830ba226126fbcfb91f823e2c000837f031e37dc5484e6ba84a531a432c86503113896105831505f2500a442c4b1191120de1b08e248a27196c25cc4bb097200ba196cbfd199a0da4633432b80023f042288fbc86530ca49a6832d0656011c8b980c7255a03041058063062a042c4428e6a86534d343c986c1008e45cc031918b269a030406392ad1d220ca441b8e9504160eac2898ea3265e496c30c82b087570eac7b74ea3805e10ec08d85790cb53a5641b934d1d220ce41888329008e45cc06392ad01ee031406086c12316495420f820b00c63a543cd802f023600da74bc5cb1a9d3a56424846909e60afc7498e8b1d2e3a542e88c85140e2adc16c81db1fc13a5e8ef861306a13a565028d2d19062ad409281db1ecd3a4e01b811b09e60afc0c04837a69a3a4419c83110652011c8b980c7255a03dc06086c124aa107c10580631da600dc749802f0f3612e441b4e93883e011c8b980f7018e4ab40608063269a3a4419483111bde1b0492a8ed3067239849d4883789e606cc2ab86870c4e188c2f8945d100211a44248e7b1d2634bc41b8ab69d27174489c8d2d156a248c57e4e7b940a17445034def8caa37ba432c02b023651ca424c865109239ec7824e91a69a0be4198934c9cf7114480e43e98c320fa2289c5ed0dd60adc28980e529f2110273bcaab0a5a34b2553caa7156e2aa455589329ceb0174030900a9cdf32fc2e58ccc85df4bc411f41c983920bba735c10b24260532195c32b269939a62fe94128e23147c21bc56d06e90c1e2328710838f10dc18341c598ea2a8c0ef8d08837f06fc0e281c1039240a20dfce69037e071c7f24e699faa3f2a733c27324c5398e0bf8e618976047272ad3530a5614a455b4e519efa369a724c1032462405a07ec0fd095111b619c94d2809f14d424a863b08da03bc027422d8c2e08b411290ac809f11b402784669c8f391c6a8860516fd391e301860116a9109e2138b7f0bf2377a448c4b102d22242722c27104390c8e19183849c87077436c4e4183be05a43824e3782d212026fec3691bfa3e3a71ac3691c674aec7c74e2b890238a69678f8e9c4f074c0c24e25895e19e484e470586d21c142404e21878a11f270ec775239d1da69fa8769299d38262df8a9e88bf117c15a4e059f06))) (q (ReplayFast.packedGroup 6 0xc843598745093601a40318021002254121bec5d110f90c861c3848b257e133c247837d10fa22041158320899f019c031871a892f12bc218448f86fa123a1c3c37d070d123e06780c305da123c03380631d71123e0378339070d122e19c806e870f21f42e8888086fb0e1c273855d0aae0df4333913d0f4a1e8c3a4875d0ea614f424588fd123214741f288b31031122e09d84cf096212b4480437d924e24547be8833168a0df2227c1251ed10e1e1c387fc883f12b4498433580de030c00894bd0dda1acc05942698ace151449c84af06e903ae48a918f063a123c49340858a7a12f2037c26900c6030c067806f05d2019c075807d062208e4227806526023db40aa824f1b2901be22780cf091603343ac841f066a1aa48708085045601bc41285cb1066049448a406f892e01ba042c497019e122c0668759083e0cd4354806f01091aa618880ea866b019c03185de810b03ac1a080cf0916033419a87590c26030c00e93bd243e050434381b30a66021224bc3350c262bfc19a848b0d66184c20f80cf019a1d64034806300420074008813321c2393c24b844f027e203c092924a883f107c22781e3127a076c19a861300d2018c010801d00222bfc3598133249a126c24bc4ed08461c541ea448b866a184c227813f083e019c031849723be18ec2b1930103b62bfc4074335866a122c4a986a90b9625a2354c0cf01860bc424b813f09da237a0cbd301032e1c5a24bc44f083e0334061806700c624f40ff81e32601122e0338063019e030c178848a866b0cd420f82d900ce018c06780c305e201f422780eb019a01941888f6d260207fc57f81f6866b04fc30b8619092e235c4a983350ba2255a24bc0eb00ce018c06780c305e201f4188813f083e125c16c88df0b960cd44b4449780c6033c06182f100ce113c09f80cd00ca3db498081ff0b8e172c46f84ed12d10cd6010801109da0cd2227c44f01d6019c032806f06820be419b448b845601f2227c0eb0fb213b41a0838585f2019c0328336867b02b430c82b4866b0f549e8432b84a23fe2190c5c310e104e69bf92c081d704e407587de849b0d7424040eb827219cc3fe81390916107c066806700ca00740088321127a0cf412683350f9e0da43e9949705f646047698e8b0266514c07582a30fca17c43e686770a3a4a5a126c93d019a019c031801d0022139c3f1914306561e943d687490e4a0e1409987c9292e0d942958181070648ec0c68e73049a41021c2c93d09ce1f8c8a187a50eba1d241c243878ba21fe21c2c5370a7a1f9428e88b2867b04e4190893d0916107c06680c303ae07dc19e832b09ce1f8a195d1430f5a1c941958385023e0d74a4b87d2867b019c03283350f9e0da43e9949703463b4a195d1430f4a1eb43a48725238e48ea190d2bf0656153420f8139019a030c033806500c607fc3e78fe320e63a0c89e8321070e1eb2195c33d083e04e40ef87e30f921f3c333913d0f4a1d24227811f292e1f4c1ae832a889f04e448d85450fc90cf6265854d0ce613ca195c523232646dc3d287ab0e921d743b885450fca19dc257831d1fbe0ec422785f1122e1f6a09cc48b0ce6107c09c832b067a4afc431433da27a1eac3b887a30ea6199c19e84f311fa14f409d89010962133a19ec4e70a8a24f419e89008657107c09c82692616047c032848b0ce6019c19a832b09ce24f4291907911b90cae279832b0a7a46dc33889190f4621a4256813b1ec904e61348673083e245409c893d092e13ca1c3c725049a0e1a24bd30b023e23743b587491236123e2a28938827319cc48a81390a3a0df629e8938827309a4985801d002204cc29b86870be219cc48a82692616047c24584e7124e48ec3a886c90e96198420f930b023e01940318067113a0cd409c8881064238040ae837d0f3909a606680c304d1122e339848b2496123c08f88e3027e13d435484970f491aa609f913d257e216a24bc7491236125a245c6a90ce6238c20f80cd018607fc0fb81d7027e492c95f885b227a1eb4392848b107a0d8c27b870d11be14a435988c889170ec48f4848b0c32158c262470d827e44f47d187a506d21d244438541292e233c08f923a8d534afc33988e3027e216c33391b70f4a1d2492584f5063a125e2a288d0891f01940318e4b0fb1122e47788e71199107e245841f019e030c033806305e23ae2245c4970b464d7c4628673083f107c247893c883f122c4608623083e4d82247c48b1182188c45e848f1162153443686a9118a1f5c19d8857027608dc6ca46a989162304311935e892f188c45e448f8916230445484eb0c464d82245c48b0b7622f2245d2d90b8e22e220fc4ed1151071e0be841f222e071c5eb441f8cb212e413b835886571994333886686530d7c1b08a56863f0c7c6ed85cd1a310c7e2e085b51a250c6e32b8659288616ba177c35f06c2291a135c5ef059a4f0a130c11b27e508162bb820b0b3502561028094831f09840c9818f1f3d0986000818d1e5d08161028197031a3c22122c2450b96234c2ea8d10848b09149ed8d1e848b171c46942158366007c0c441c980ba1b4a070c5d119d900fe228803f07fa0e5c07094ef0779041e287948a810b0de41a9818880bb01749a6830f06220ca409a833080bb082c02e804705dd017602e91fd26990176712820b06164954023806300ba) (q (ReplayFast.packedGroup 6 0x65430888ab183a30945ff848b161e0d8c30184671836458453681df0fb1119e60e80cf032a122c58784950a6a1f4c60c851d022a0d8c30184af0c224a5c96085b3171e0ec460f8467075611023e9c61f0329122e60c848b183618448b08a6d0fa626ea3ecc11510811f4e0ef851d024a3dc2245c535080906660528189021a52f20cac24523a2122a0c8c1951236470c3a38191287506560ca819927e9122e245876d99da171c673448b848a033c455848b0ce61db419d87d319fe344463a8b43176a147414485b51a36189c68b47d38b8e045467c8c6f167a2ebc28e836903d11db63e282830c32452c3b68cf919fe31b43a18cf70bf61f4a3ebc3691be11db630c914b22c61f3c3b68aa31a12390c4fb476d895e1864343851922c61f1408a85fb0eda176c08a8a7f06d248fa3b6c4af0c321a1c28c914b05061f1408a87b90e9e1db45cb868d175a1f4e0ef888c8f9f2a743e6cd030f93390c4f847c586ba0e141b0916314fd1db64a194208eb30d7c1b08b3922c62a523a1cb3b22c62a62346cafb22c6296a328c08f084a11a218fc619015a0aca067c31f23a20c7c06788ab0ca2334c6678cd7095e147430f8cdb0bea1e4c6348c1317521a343118cd88e5316d466c468d86ba0bdc5d14651819e22ac3288ce319ce187c675868d182a31ac39484b119c210ac1ae86010a3e04544f4854119ca078c3d9932507461d6c1a3892c8e530d748af4651819e22ac394861f0e8619442da87578c4633ea328c3bb0c0215543288c728e8730642aa8c208e53188c60e8c6f19f214a4686861f1a1e15b421585f706ba0454566431f863e335c2e58cde863f033c311831e8e1b0bdc333877a863f1c342e5831e8e1b33e4673861f1a1e1c3438dc6231a191c36257871086eb147c1ba46ef8b7e3432354ccef0b661a363118ce88ca30d74a6045e98ad610ac25783bb0a3e02740b589310e9a0d2499c45858eae0c72265d48b0cb5033e0678cd70b8e3372067c4cb019e171c67f40cf8996033c2aa85c719d9155621583bb063a1d343c48bde819f132c06785c71a35132e0678245091622ac6738d0f099633e426fc4af22bd132e00888db06ba53b4637448b983a171c611446d802211b21bec02928b1033e313837d019e0ef62da8d16870f16d4674438586be0d74591437d819e344219ac5e90d0d0c862fe86011a210bb611b8322822b045415dc5450a7a13c2149ccef0526344a134c13f0cb508260ef89ee827f004437741158cee19d467e861f19fe189c2dd8cfa81d700442c240cf8b76171c68640cda3921552061d4bb037501be0088131284501a607c928e80cf042c0a64065822a0532031c84d1c7100460378011067e19cc00840598c9a3a12010c4ad1175007611586171e0d004601088e30042016409f838510b644f43d2874900ca24f4031924b027e1acc464852900220cd4926812507ca1324468929d0a5e1d12008c529003a004408f8133099214dc3a2929c80cb00842a684f880c7174446f40598fb2008601084cb0ca1008602c89270ffa008449e8545122a24e403188330916390c452406380b2249c48a8545127212bc01080cf0a3214e447c80630e8e1d243ad876b00ca1404215861f12c9019647c893d1f5e25a2031c05911f21ff4010893d124e24542a28939070a220406785190d0a030c033806500c603ac48d83b10776255c881895f046e01a4253896909063ab40ab900280d323e448a931908fa09a44b24059870a033c28c8021127a01a403180590fc61f3c2a286670fbe1f9489e87a50e920c741d8842308f2464a02cc37d019e016429c8021127a0e1428c8685019a218c42f82090ed61db43a487a7105e0ec41dd9331220621c2104c54f1d3a188c99840cda27a1eac3b880cd0a323daa066c0cd0ba2244431185bf1219033606685bf125e188c1c340cda27a1e943ae87490f46199c32e8677123612bc18e811f09be1bf43a485390a321a14066801d031206cc15d82090d1a1e6417a888b22fa0eec44d42098762159c190823704120eec73691ff12990826479862722064a6447a4059804224f41c2865d019e14641fd80cd018601640fc853b088613cc24582ed0cce44f43d287a30e921bf4267881d102a1f14403891b095e0c7409381210f320c841048399046e1a2441487290c4e0ef42b5882c899f44f43d58771239d0df601085dc819f0df401080ce891f0d842ed40cf819a030c0fc80ce85db200c42988631c8621a2067c01d002204cc03780cf018601a40338687072221dc17682a71ee64bbc18b448b819a00742a281831da50df6010893d0916075c267848f120a218c44089490cc621d4311837c8ca30084279448f804213cc267848b03ae008449e86510cce44f43d587711292123a328c1d7122a148c2a289391da6058c95744cf899e008449e89150a46122c0eb80cd00d2018c00e801109e6151449c81890aa21dac3a480eb12360ec408f8687037243b421144cf8916075c01084cf09e624f429180cd00d2018c00e80110a8a06244a485510c8e1dac83c8749023e13040dc83b1084643b434344cf899e0e1443144cf927a44f43d5877109e6123e2a291d71201122e010806f09e615141c88687019e0334061801d10ee0bb414f82a91d1652c21c3c5d112690c8603380630c9e1944261832702aa055c73e40218aae) (ReplayFast.packedGroup 6 0x201e00892a6845b004411648038022534a362c0110d891ff6008886e8e57004439543cb80220f2a385c0110e151fa600887e88ff300445b647e7802220ea3ddc0110f751f96008887e8d2b004434a47e3802221823efc0110fcd05c600881708fb700448c8472d80221cb23ecc01127491f4e00894768f9f004481d47cd80224c7a3e2c01127b10b6e00882da89cb0044272476f80223eb23b6c01127991da6008942c8eb30044a5a4757802251a239cc011111d1c7600893ea8e3700449f1470d802249f2354c01121591a9e0088fbe8d1b004439c41f1802207c22e7c0110e39162600886a685bf004416f449d80224592218c01122d1034e00880d2870f004424e402f802200ba1a5c011227d0a4e1498321803631bc2da832085270e1c067801b05260d2c27484308adf33ec2aa8d14898f2a4c3468a988863188c2b78623077a14f4218833b116910c62188f7d0b6a2ec2218c5b513e50ef62da8a9e870f033c00d829306962a7429589f1024a076c1c384e919e10e1e91d87510d92057409a813b038a2eba1a5c34b09d233c4376862513e21aa45d7833b10350a4e00d829318de31dc2d983218c4631c2149c01b019e1acc190834b070e22ac08a829313f225cc4f383650c021e748e5854113d50a4e190801b077a0a4c30f839885270e1c45581150f721e743a787a708620a4c5528125098e12bc29e8d0088630e1c08a882f1fbe0eec323843115250ef61b287db15490d2e29b86ed242e0a32190cd1306962a744f8869106410d2e689801b0a6e045490b840524e24d7459e8cd706c604dc190c54119e1006e00d876c838b0bec90d419ba92e45b4151925d0681006e00d834b18e9006e00d819b019e22ac1de8d11154634240e282fb0e1a162419085ce8e1b0d943ec43bd8b8e0ef2368c2fb29b90ef600d80cf153a27c417d83bd271617cc687832184e60d4a0cdc01b048a033c19089f71546066c2748cf4833704940ed852b06ca48ec3a886c90db6066c0b1815d24c204ec5da43218036171c190468d8aaa2a82190ca9d13e20ef42f883212296335a1dec365022a3e1c38f82d905770d940ed83888037033c45583bd1216006c3688d090d1a27dc38682bb16851c3600882fb19ba238423581c71a36155467f817d0a662f641ac826f0a251b461de85c70035161e2bf94248997341c2aa8cf6838f004423593cf05f618341399117038e05e409f84cb0bdd006e067890b1a22340c66b8321090627c40f1801b0ede1a3c16c8632877b033c12286d10e1a14dc2c38aff0e36186c31383bc8e3714dc2c3871b19b91c3638682448e372a2c68d85550a7a33fa386c5c70da313a467880cf05f61c343688bae8e1b033c4f894550d511b4619d926125520cc2354c01111b614dc29e8cf903e22d1234ec341292d1a3630085fb19b9173e2fa85fb1a3513462688a7f06ce2c8a2c4c6030bf62d0a2c3d16f0f2a0a322b7c5b519e514162da8d04891f18046f8448186be3f7a233c6030a090e6630085f519b50e1e295852915250d2e2e38c6e85df14ac2918a9a8577148c08a941e833b097c1a5419585b239a209cc1390b0e162c4984123a582191c7ef40cf8576048c8e88195019e339c094c623070d033e3b487d30246033c0ca88ab02521f143c98623033a31b454c8cf719f62eac0ef8e34833b1f3c0ce85b518e106760ce8d051762390454f419d895e04542b4819d02d20bbc5d68e4313450bbe17b866b245a12020cec11514b60bdc33591271f1d04a660e86230b6a307a091c0cf032a04542338123182a339c59c87590d663394a32861f19d6097c34e4123832a1a343b487d315a222ac0678195033a119c35481230b9e2a92091c123025212bc3ef848e825312bc1778115148e2044301846d0f3a530452d85890e19048e1778b3d153a048c2fc861f1a1d048e46d846d175e199c17b88d911aa12bc2218115106e53048ae812902460e642b7871a8d5304544448c1d18323094587851d0c0649c4536836708da3c4c5c74467832a033c45591630c3e119c6758ce3182a339c6778a950bea148424786470da1119e0678195033a458c35484670d1b33e468085b30ead119e2338aa50d66173e4fc8e431a15119e3e688ab08ce147425785cf050611b430f87e30d1a123c2fa8b5f1c86341a247c115091d1a3608a868d15420bdc333856b25f51f8e1b087db8b661f6a3e6ca9d0d661f323a1c56d20a11aa6067819522c606744558c1914e6307435485f50c3e3082354c4af22c629b408a86a9086226ea354c01108ce306c8b18a6d0b9e04540c88c170c3e2184063927f014e0a04106894688cf125434b419d832a06743548ce6833b065406784670fa61d0c3b48ad1070a22ac08a819d19f231b459d8cf71532180c3e4c1df262d067645587c9033a1f7e30f848a8f9331bc681865115391da6067927103291d0e3e98467032a033c3e482831156045420287c50a32187c3b48c6d19ee1d0c67e81df0bea4c5a3b4c8ab0c2245840ce85f51a0e2a84639865182d21da20cec4af0f8a18448b081150fbe31dc5528d0b02d21f1ca6087b30d0611e41d8875b0db6141c328819c8fbf1f1425785b3022a18448b085db0fb7188c54f47c999f2340c30891610f922a723e9c1950d66033a29ac0af00321102245c6030bea2d020cfc51d07ca04940cf4467819e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc729445f88be1682462c17310dd23062b993a8917f003c35487cf0b3122e645c85bf0e3122e645c85290b7e350a45ec60f001e1684a5b86a8917316fc6ba48b58b7e358220ac41503924b5a459c97f03b6077c51348b194a2181455848ab801e22a63e787df2631229636994c90b41227624e85750e71126624c80d291371a5c22d874486b74974375835a826f4d745bc8363026d10de65d8c8d193632f463f8ca718f212b421b41379b32375c6a58d7d0cea04da447d1a3021d22361b18365149d222e256937c90fb14a45584867965e0d7c60447198a461494694469196620d7c6054303a3464ea209ac30310ce04d432e800f06861a4424d861f0a8218942a1853d1112034c42685cb10be21ec3f085bf1bae36c45bc84b128351a46348886706860c0c09a865d001e187c312871910de222400f85cb10fa145c42f81e30b7e375c5bc8ae3108319d42fc88409113003c444484186ca2102348c86706860c0c09a888b0c3e172c43e85bf197631546eb835d0cf21a443f085f709ce366409b8d7c8d2318442738d991afa1a448b08ae291170c0c43381350cba187c2e5887d0a2e16fc65d8c551bae078c1ae867911161f8429285f7262d222e18188670b7e32ec0f181350686197400790eb05a248d4332887b0a921a9c6be8b790a4617e4a0f48898c26221e353863a90bf16fc65d485990b2217c1b08367161922060168019046121fe48d91cb1b2120b633c882c90fb16fc5174303860604d243dc5bf1b3121de2df8b7890eb14a46b947e18b7e352a377c66f0b661f8228bc5bf1b850d0e2e585d50ddd0c0e19c8343060513ee4b0810d0a2d0c0e19c91ed09f62d4418182308a6b184429a804e90e3147c55d421d8afa08ec8ac821c80bb0174211486f893e034a0e8c3eb097a0742436c54901a521a61b18b1690cf188c09a486580324a8a431d2a91da5218633784f490bf0d9442c485b8baa006a42bc51d0a463112426c611103603bc8fb483b80de06ea419d393104d1ea61b28bc086070c0c19746718cea3f7a09ac5cb02690e960868186827314ac09c415f874a108a09cc4ad027104d63378245026a139c3379457001e11b42e88d9b0cca057c57381350cba32fc1b2853d0c4e36d46d98ddd0a4212c48af8fdf29ae353a1adc301066e150c954814d06b600a4936415f8cde515c00785d102be003c09a862b03e217446cd86650a6e14f46da8d810cee1474338811f05f20c5c34382bf0be20aac7ef836316f904d609a8e568d8f0c0493092a9066d04d633794570ba220cc00781351b02057c291866f048a0fb451982f90cba003c313879b10761b1c17c800f02621f9c414823b0b5d1b1e51982f9062e1b1c3238223045220440178df902c605ec6da87a911b920ee6ee867516fa4e8ca0f46c783c6252209ac5d11066003c6cd884d228631643d587ad0d8e1dc4392813502bf11b465f413594660be4007835d03c6475c1c492291b6a09645be816102be047c09a83171076214e0bd8e60909b49840b1817d1bf636d241ec62b01a520ee11482230f7520de29285231a4d20ce72b85d115ce28cc6c08527024a41e48e7482fa36a36d23ddc4b90f7520b633a8c56905753ec2958ad890531c2c32d4825896a1fe240cc10d02650bbe17788191529207654f8367167d206e3088a8490330bbc2938ce48a0f097c2834729a56209fa38cc30129b907160e2887b1da51b0e2159000833b0da40ce456f86ce3f7a2b1c25f2611144e0b484b10a25141e21584b102d24cfc283451397ba23b2282c169229111362268505089211147ab4505a23611447ac406380c613466f5844508a238f2226cf5b223e113488e44cb8a860622061c0c30371131e2a4818889170da40f192bb117d119e313915887ab097c22b438581de0bc207dc38517fe0d8c58740eb80ca0cda067c1e707a9006e067801b01d603ea094c54305be53443b740fb819e006c9e78245025213d430f85490fc60b7c2a2839101f61a5c05393be86433a2c17d93cf05be0e4430f81f901f6031c34b8e7904f60ac642283168527060c3d886dd22d9071e3098f630ac61a5a094c6c302520b8c1584129a79e0e449d881eb0edd029e084818306124eea00dc0a719ce04a400d40b581de02d2053c321019e006c3128293279e1b440e3890b250a14c406980a709a2033c36892850a624f3c31280d3014e242c177862311560454233861f09161c9c3b58505299e0ef2233c0cf0da24a1429893cf0c4a034c053890b05de22ac08a8d03153a2cf40ef82d30c3e343c2fc93aa814f126430893cf05f61a9c05382b51cce5174114926708d1071e149801b019e22ac2898719038e15bc23384d10c3e15149f28115098e1f24265456f880a0e662a2853a838f15140e382b18c3e007a0e3c1c707321b449e7862501a6184c0e386a70146188c15a82b1043e096c39483bb0ade15a42c787770efe1e0c3a7831d0bc633f2265c4cb19a91c669f288ab022a340c38c8a9d06ca077c2a2853b0d0e17c498b471999ae033c45581150a8a27c467c8719103250f459e481999ae033c36893cf0c4a034c4558613038e1a9c05186231a1e0ac468685f7085615b49cc471999f212bc4f881e319ae0d8c59e81c71a1e10ac38c4513852613c2008c0110a2512e600884b8902b00446f74811802239aa407c0111241) (ReplayFast.packedGroup 6 0x4df45f5481d81c219bc308849321d64db440e895723c21a1c298829312b9207607090eb05a2188c28b894f00be19bc43a895710b2217c4af881d268222324afc85f10ea19e428b805f0cba3f7c2e581650cce298a4abd0eb001e0b9c4a9c7e309e5253e2e594fa8ccb198c332494d8cae0bf417f89478d524c6243ac5cb0b7e315241bc83710ea3502466c66f1199250e1f98ac090bf172c42f493d927a29441b08b1a927b0d9c1af8a7892730bec117822706aa05fc45f492d8612398a282c4af0a0922c6458892d1192354a28bc5cb0a2d24de1af8c06925f24bc5dd8529178924be29285231771249e1af898892430c4c18c81310e392466037831691b701bc38e8314919f233c1b1835d15ed233e5c6835f15f123362e588cd230a14b455f48cd8a5614a4557489b82d24fc2446c88d160a17d4583488d8bf2180c5f6484d8b962b92415c5cb1119205e18983150dba205a40ed39714a5206e1af85cb149d1afe02f85cb14c51756068827b1d150ac617e82b08a6b50241a544818c22013c29a86be8687017c2e58bbc85df53ec4158d7281c3038446980e105de249c17785d501c20d0c00f801b0e8a146440d88db123216fc3338115167e120460f481b8a721d1400d456385ee158a177c5bf0baa24bc17780e1123238244678343103a14b433388c885df2484307914b05dd1256312881b092a0ba429e884c85df017c07083430baa16fc17781151762233440e8f128687017c3378613068608ac00e94df27ee195c8be80532986226c1a049358cf219d462e46658cca199c5ea41238f4e24b409147fd812e1ff2496c6050bee2e023d3cd53125a2efa091c7a70f4a46dc321812327c11e9e3a4865d0e4e1e9c33a8d84925f03842df8d148ce3199c338492d969e320422f8c2c919319748db88c90f49249e29b87450685248607083429233017c2df8bb091ef538400d48db91b62cdc2fb8b4091b717e43028cda814f4efc29e81d3014d024e0498edc90ff03c49aa485b95a6147c557456f8a4234e2070c85b29c2188c2b785d501c115be2e8856e8ffb0494000456f80be188c2ea8bb510b6199c5a187fd0ae215bc5a18d1b0ffa04548db87a50e921d7443f8cdd0a523f7c1af8c2305f60d540be816327de33fa43fc6152a0246d41d8831d19fd15be02f8bb50cce0454551887f0add235e29e84ca91a323441ae8363163d2346599835f181d22f6584835f172522d625b849c90ff14ac29187d50abe2b7a430c6790cea318a3d3c7a702451ff63fe8d1b0bf22d0a3fec5f30bfe2d023eac52b0a522ad23d3c64d09811c5617b85068c9f03446b645918a5e258227fc35f04be4b0432792e489b70d741b18b1888bf097c27f43c383d63d8a1cec8bd23f606ea1bcc45f07ad087633c8675163904d69548379066d042e1e1950080bf04d400782f9043a017c2b98edb08fa196c11387df022e4f7419b405f873a017c10e81350216136c17c85930ff90e7602f821d001e11b4486813511ae042c11584db0d8e1f5438d839d1fe6200476c8fde873b1744491410b80be087446982f9001e11b409a866f073a185c11287150b421aa4085891087d30acc15780ef0e690e7610e805f026a234c42e88f509b61b1c007846d121a235c17c866f0cba1f5443083b1079214f447b88010cb616443b483e90f3a1e9c1ce91431169218610e805f026a234c42e88f509b61b1c00788d70cba16742e485750aee047c037853d10020fa43ce8fdf0e961994331887f11690876313813511ae136c337821d10c2165c2854861826a15c446b854309b618ac0078861070e019417c88db066d087610e88d091f310e403648f78caa16741e0917b27791b1e92e92b90d8d23be087813291b71fac02e48d78cde136c279421d85f24ba4a7088ef043a08ec36348c18b7e361a1f4caab07d122f6026805103751ff6316891101a201921f4c5d107d10e76555812283ab15c496b839d2759017e26d813505f222f4430800f0c46512c31287390ffa07548d6886f00be23aa45ec00f026a4fdc43083c9295a188c2bb93dd05f2236c18b486189b621823fec595001e1ff432d86250c461ce408b88428e734ab419b471b8b7e1c6a26dc00f026a136c45e8739113a051c17c88c112211f561b1835d0ba22c7a38dc8f911ad136e45e87390faa04d400784db07920f0438d88f7028e1f3c9f448f7801e1f5439c88bd026a3b6c26d83c907821c6c48844db89b604d42ce86571db6244245ec1350faa183c3128739001e1524437863b11ee237445e49178cf219d460648bd801e1ff445e8915828e0cda39cc7d5026a003c2b883ed27524b5c11d86a90e724fea3eac5410fa9244631682cf066d24362e889058b7e331247ac5bf11e924062ba847091eb23d46f185f71aa923f62ff85fd169d23e62f985ff170123d62f985fd1aa51c6638c8d430a5235d2479c8f31af2149469648f38a46502a477c571001e4fec2d5831703ce00448bd48e7863a13042948d3c91c704341aa48e18c2e4e6a46fc5bf1705236e32b88db0f9d237617c800f066e051c44e48db82160cda46cc5d10b7e361c2918dcc91af378c2fc8b8291ab031c25348d38baa19bc71685bf1a2d017602e859c91a315c42cd93fb23da185486b93bc919f16fc66c48cd9a2a17e459f48c98cea1c9ca7f85f9107d06be04f84070806)) (q (ReplayFast.packedGroup 6 0x133e26787d48d23172c1f6805f0cce197462c835f16fa360434885451b691a4618d8749123612bc08f8799062e159c11194048643007c23583210d2248643ec469186822f4c18a82230d211c6e4cb835f138d1a463f388288ce319c453d835f14a919c61b08367163d191e1ae8361151103d611382b080b3174402c809101c2017c007866f01ea1bbca2b85d50d22199c33a86470d62148c89e86711fbe17c49d185cb015a403425584ad095e162c6da83ed1a620c6c32d87f90fce08a418b46478122038432384e70b1519c63488675012217543338e3f20aa3a5a323c0910faa175489e87a30ea6199c322c4ad233103d6048805901c203d4997864711e6024438d94e1003e21847ef809110c2017c32e86450cce2fe458492e717250bce15282f28c8f017c07080f500b2003c33785ab0d7e149a07ac0911182125407a86670cea1c6c32388d91fbd191e07a867501221254333871b1fbe14a42af836c8b6f046c1d3849c8a4f15c432d83a70a4e0d043ab8bd28a4f14dc27381f3228a02121d3c02d074e0d2a264c53703e6024424a80e109ce191c29e8b450b7e36e21b6c5bf1aa903d604885bf1bc50166264871b012203841b6892300b22bc42f08675265e03d47ef405981220db449184c90e36149c2db88c10a56049457e8059236d16de1b684c90e360384997809101ea248c2db8fde8a4f132438d809101c2017c51e8a0f0c9e19d429589331432135c167823d04160ac21b6c4c90e36024402f852706da299c3388af086db132438d809100be0db45f38bcd17f226d433a812520b11c6e04880e10f4e23d438d822b10b91e9e99794e1170d0db633380910a4e0db4460864f227a04947ef805980b21e921b6c6670122149c26480e1265e53843d3913d11923f7c3d28d8b0c9a1d241b647a78cce02444648a3c8b17172c6cd44c981221e9c32186ef0faa02442ea8667024a024489e930f0f4a1d2426184c90c9a3f7c2f88e3f0b1620ba3d3c0910f4d1f562e58a328f4f190c29586ef8b96360235fc00f0cf516ae11785aa8d63172c6e346918122172c6ee467b86360fac38e45e18ba21782332c1090cb515be42d852d0add193e2df8a388c8f16fc6cf46438b962b9a2e1caab0c8614b42908d228a4f0244070935b0a4e14fc99785c305dd16de29e8dbc8a4f14fc2db85270a4614ac56d45279aea149c56043f392860fcc43e46438cf61a045558871154d03d63ea80f48bc316fc576449580be12522eac05f0b962fba2d9c5430c560e1a29fc53f1586149c6bc453f8a4614ac56f45179956239a24ac5bf17e90f0e11283bfa806135a07acd2d0a5a2b0a074c2fb0bc1024607a80e1012203a424984c5078e0efc34b805f0cde003c38e8bd304460d0446d40f5812203a431184950d2e03d442f83c310ea14fc1ae85170dda193a1e1c2fb0785125604880e901c2127c0e380e10936188c45c80e901ea217c24a88750a7e0d7432385178b961f842fb85bf1bad1256070849f01220bec1db849489b73b4c745817504ea034a1e1c3b711110c861f68320838f0f0c24a409181d2038404880c5093e222207ac05f0cde190a048c0e901c2017c33780910c8612540e385b28123136c074849501c202442a1862310be017c33285170da246dc3d58771129e03a430980e110ea14fc1ae8fdf01ea0b44875863b0b9620cc23c87e1295617dc0ef884c81eb0d748db87ad0e4a0e0c91a83690ba9024631180f505c61a5c40690eb08f23d8c28b88cd03ae0242321c3410039178614e83528bab077c35f45b38e8a04dc2a3853a892b003c3b7432186365372091c56d21dd03d6377887a81d303a430780f515fe0384074860f026e188c07a84e70d0e146429785d51d16200409185bf1279048e02f86651fbe16fc45840f581d2183c07a832101c2017c337800f0682253478383152832089c09788aa81eb0384074860f026e0c84311805f0cde0d0427984db093e23ac07a8123230212543a241238cde13cc9ad80e100be216426c8423076216fc09144db801e1f8a24ac9390a75120604f85a508bf3c94a5286b120410d0e2b6842b0ac50c8607480e10cde003c4788952826f183c249885d078a10d4875921d120103a631180e106420d0c2738643092a03a429e828d026e4e0c693851f1ad504de31180e106420d0c2738643092a03a414681370a7a017c3328db326ba46dc7ef87a528be1e142408363107e117c5bd448198fe32f422fc56d0856178209bc137197503a602f866509b603a48db87a50e0e16cc2408529107e2ef463f845f1a9916ce61a8529185503a629f935d01d1136e9ae805f0b661e9c26d85291039136e29f80e980be199407444958c8612521a1c6230642007c29f927126ba172c02f887511720d0c1af887681d346dc3d28fdf01d2136c43340e98b661a441ae80e91635207661b8d851792323c22f8b5c903732c42918c8c8c9f22e4323453f8cf219d4907893489032f1c6bf8b5b08ba3232190c62301c2017c337832109024d7432783410a7e21d417d88168c9f0c84321c00f02511756a18820d056114fe466881a8903003c24a90eb05ce0b7c29f84808643188c28b894f103a4d7440d88750642217c41586470c8619d4426882703be2522190c3210baa193c158481b8cf2191c1b0881a8c8f017c1a1cfdf0c8e199c33193e10686) (q (ReplayFast.packedGroup 6 0x22cc4ef4513947e261450d8a23139e28d45038513133d2a6e5628c3b16c634bc6b88923012e05a477c4a99a71222ea54ac6770cf23122547c65708661c72546cac51ae230ec69788911acd1b666c78a4115ea370436c8c669517363c5fe8e5115e92a1e6c78dc116ce3782542d2ab084510ce2198fba94ff197c3308d80892f2bbc51d8d891b760d9c24b4a798776363a539cdbb12363622301c6030bfe17f42fd8b4c8c07180c5be86051a9d180e300860316a529b651285b1144d2956499899c92d32bd46c78dc118ce29047218dd4926717fc3018a32919744ec18b444d855a0ad430680e4811b0234043844d1195236e49082230452236a42ac93312d219cc27c43298652215453e43ef87de0c6a529c12f02620c343e7865a94a308ac3ab4a4f89a6196a50ed17d0456280632b94de858f0b1c0054095812a121a45ac65b284a22d24fcc5790fdd065e0cb823893e3089c2b887ee904b181c31d47efa63a209401747ed8fda1fbc7e1496992d224ce2a0893293d713640494969867e13e24b2c59d0b9215dc2ba806e849304ec1424095812a092422f496390922adc6178b551a7e097c0b48fd0872748741c949619fd63fdc1458efc92bf1284049495d846e117a4abc05311dd203e028820f0cb6203c2ba82308803436c20090dc92a70fd41aa438da3aa0e324a7c37b0b15252602988189287047c1868a1c83f3031c06881f8927b4f3c17d80109273024c00d4937853a500249ac28b1c6114d632a8534919b233420784091d8924ce8e884f4925704ec5f849239ace04ec5e7490d986a097c5ad490184be2d8a47ac52b0a3a2b5a46cc4690c351d0e83d84ad0cc219b417b87428b17162c03588d891d70c4c18a805122e10586164862c80d7474447a833911d6139c51f8af31ba607746c6812512ce24040b0806b121a319417d8e8b29ba0d542a280a726b21ec416d8238921b28fc6e98d8d1c8615146df48f5a3a2259c40148eba3a22bcc475833911ea2fea480c6c91c3923d66d28a3f1efa3632475d1d11b4a2bcc51f8d8d11d604941478bfb0ea204ec3648f4b02b923ae4b3846c91bf14ac33c8361117523662c591d11a3a174c6f448cd9d96103488e4647a3d208ac32383188b17332c466891f28c62a344f08c91024a13ac2c587510d9205743c98d62919b13b4a31487790ee31ec2908a808fa71b9c3f487d291930cf418f82c501c91906215816904be19023e2c7c50a52148c6a248c1811622f604392ec9173022c04382b290ef14b428f8a8690d321dc1ae88688b8719fc2e148b185fe235a447c5710021223606382b6910b14a45a5487d8a4a309a048cb57012121ee09b853a90ef24dc59648759cba08ac132917d0cae0bf4354820690e30d941b1896c90cf17d42fb8a0090bf14bc202485b80a2202a426c1dd165920ce0ed86ee905f0b4c5b4482b844e2f4a413c2d5165101a619e8069063d2076159933b056920369ac8e8a8fc308dc83947d58c26031c1728963055d1f1669585251aed1eae44781328f4f014c93247a5a2da258c18b47579cba185c2cd86570ea750643b446ef951e078c56f464f8c9e4d149458cb089170d7424546e186ba38aa1e5c02507950e861d0917a88f70be423d465d8056520215ec65d0579176e33c85da888f19d4972405b814a016a21ac51f088d0c26a5f843480e7037403941cd86120732329c65f0ca50f2e00b83ca8d7f183437046b18a3e4552348c529125519c69e787c48cdf1d5c490464f951225f40f18ad88c8f014c937464586c60d744c346438c862c9c1af8c028c870d8c1ae8b128bab17541b2835d12dd0fb61f684228bc325c41b389888bab25c41b089b88b1732d4648907b193d149e2938c0106c22a02293c36506ba29ba28bc1e7236513265f385231799125696584b30ff10ebe5e3852317c50d4617b832686432dc42918b5a81c336b4070410b9862146c61940e19ab235da053ce8b06a23b4a048c885190d016604880590642029c07086170456166c2d08657076245f408f85d1092a2304333858a81c30c84a7080a78216016404880a70b6e0d9c1af85e10ba2193c62f801f09922302053c05f01c20c842d586bf001e19bc0538527014e017c04885d101c20c842d586bf00b2007c45e8667075e089c9fd83170762047c2c58b6106be30e21d7c3210ae2003c008805f01c20c841df809100b2007c45e8667236e1e8c3a987a50e924cbc2b8800f0baa145c1d883ae8bab17546b740a78ba2016404880a70ce10ebe88183af04c200ba1d7d32f0ae20e9c1d740a7814e017c07083210cde03d41df84f28b6f174446f410b8642017c3378341003a024402c864300be19bc1a0832101c2003c2e888d105f651d4a4b835528321d5c097817d0f9e042c486836311bd042e08583c10b6e0ebe1f5843d075d190e2e887a08bab283c8cd8d6484c31a1432d810f04c1172e1c3805c8b171a0486343218ba202442ea832112461f5437791b70f461d4c2e586450b15172e19084e701c10c8604883210ba21752267c64714ee0d946044321812219bca2b80910ba21f5419085cb01221ac489e87a30ea6162c8cd87ab0ee201646da84cf18b2473ca208642899f003c337835d06be0d847378b7d0c8618ac2a387d88643038404880590ba21ac489e87a50d22017c1f6831b001e19bc26783210c85) (ReplayFast.packedGroup 6 0x2dec9888bb10c92258c2b593630b6a10ac6308bf70ac62e125d8c5b51bc921ee1a088550e8a21ec0948340940f295c4ac8a7c8d7b1af46c6499f8ada158a43dc61f10f5261630f8058800313cca2b831506820dec18b855f26d6281c9b980590652162c3f88543030a0004091c9851476273c4db8a230246267a000ca9b175a00045d7c5bb17092eb62dd8aee800304942dd80011757025c6ab4b7d885616ec6ab46498652192428386690cd62f6a5bdcb7b1ae1281e18a83410abe0c5c117822710aa182431492a511f200ac45f452f940e26144e789b7144614bc4cf4b7b97c236ec6cb8ad7089f08dc09d844e800f0b540034b6d8b6a37321a1c059155e4e9c33083428daf012454a8b6d19810d0e47a8b6915e21ee43a7834316d223d43d986d8834331940d08a3f15e61b5c6df4b5b96b62a441b08c10951f2a3c5034b1998ca068451f890f1b492bee5bf859f1631059e5578afb0a3a2f846248167195d2d466c78a7905ee2d0633684ad0ad624c22f4cb69174e32146518c11195e332c64a866d0bd12c8e336856b20a1235e2ae88d70369067e0b4819e94f7077c53d4b13a22a17d49714a8b951629020b3cb6f02ce36fa557cc3b179e32545b18d8f12022c4a329cc6717160cb46ea94871bd1085e10b8652951b2a540248a98888321944228b40809f1844220804e91f72a5415e8cc118b6376c6c18bf111f6377c9c4866b05ee4c322cfca8d198113ee27d859e82470bdc0b4812287bb198461d8d891ace35c467783dd155e381a36ccccd15ea29040ed86d886870d0c5be4aed85a24d224f2cccb15e631946df8d8d29b228fa4b3c61f22b11ece42c83a316461ecc5a886fd16f50d0e54889e5024a3252048d3b30f5e02441a1938909861d343a3877d240a23ec4b38aec916314dc18a88b127e52e8e3308c8c972f314465b836917cd11569ca8a91190a32e464a845518ed141e2838c608e2b31845778da11b762fdc6ab871517092e3e6308aef1b7638dc5fb4a7994f23572546cc5b06d22fc2144ccc11bbe316c5f8828916fd259e1dd887691f723ec5f8493b9aa2377c62d8ae917e236dc5bf87151b39141e5778da11b76355c2838b8491f7377c62d845d16fd1af66c4856d151902e635e80b88bdf17bc31492a49087210c198448992ce20d4453885111f6122449d4439887217ba066cd51146a2fc46e48c5b1bc2120c1b481e306ba0332560cd5d1582363c64b8dc096db36dc62d8d83095e2db25c6ca95296633045d38cc7190a32546088caf077615a433582f7095e24c227bc4b723490e8e57883a309ee0cb23fec7fd13c92e0678a8f850001284676d8757003d248e330892314210d0e54a8bcf1ae2359c6c48d8318762e0498882f70e1e194a048ca95166a2e9c6638c85192a30440488caf199619ac330834297032f3c6c68b6308ba30ea5becca324763252491c6611ae236344918d2f0856380a43bc58f219a15a46f2482190424c1a1b3c367166a2a445d38c851946304443b8caf0e2a332a5bdc1db16f51ff659a8a91190a1ff464a492b925636725bdca69159e243c53e47f19bd235745fe8da717162bd43f88dc10e2a319a5bcc4050c2606c415a4b6d86ba22ea5b4c6790cea31925b3c0c70c592d7e4e78a41133e26dc4f28167147d2ce659c8cc096bb314c1b48be896b70d941ae8a7c964707a459183a28ecf37246db8d9d146a1d9c5f84b5798ce29046668bfd1b4e122c6ea44f78d060e8c39284f716420da45854b53966a2c844cf8b0b14ae1b5c5b74b39967237225a8c9cf06d226da591cb23133d14be04b852e969f0bec8b69117034a1ad235fc6bf00961ad25a6cf6d1f263a040ab8fe08c03371c3008d468b7b0554732452f82d239c227dc1e70b790e7e32c826b073e14f421c4111822214bc27d4b4b9146108a5a0c5832641160609f8581005d2cfe09f802f242217bc3148278949b078c5264b3d8a46312a59dcc510a4630e252ac529186529360ed8a4c926724cc52a4b39946a2fc462d848b1b392b4e0f180cc86cf0d9c5698b34966f0d5459b87b095a70d9c5694aa793ca2a9c5484b3781a24a5224bc49717092c9e294937c9647076c52b4b1d8fda018c0ab88489637312461d8b4518852c666f081e919812c4e16b8456960b28d46c18db718b62ba4a6c8cc095e32c145784b0f961e3b342039120961f10341ff8ece932f219414844fb887613ea499c9330bf6265a576caed185d2c3658680c2851743fc861828b1eb92c360598b07818a0622582c35f06c6304257ecd8f0042369a57dcd8f0a3a370257bc9b5136216c44d7433586aa0d4c0d3833495e32c841ae8b3495db32145e18b5508ba356a480cd8d120230ea550caa1224210248944ac1999a0d746334aa5954a2b046f044bf8f3e213c960877d097d2b962bf85818b0210ca1ecc3d912752b6e15981b10d0d243632f890c8bdb17b413f4ad386ca295a566c4ab11752b0e6bd8d8f090634ba560c5fb0c02357255ad4f5055d23d647a8d710a422b12557c169158924363308e1f121a35fa445cd8d1ab6222c6d242018c160802555c65f0cc2282a1b3c36706c62a42553c1dd03b632e2552c5fd0bf63542551c58d007d2a8620183ff2249299653285fd0c0228ca547cab7185e2f0c69f86d71909082610489d090e30bec38e8581151d178643885e09437)))) (q (q (ReplayFast.packedGroup 6 0x2f6c2568b6916b60f945e1937d17e1048e000818d091e07dc02c8b6916b604e44a8839f02ca048c09b87670bea13bc17b818689df19845ad8a7d1766304209bc001031a123c0fb8137027301645ad83e5069a04e41b48bb50b3d07de02c8b69229a217c1cf938702460f941b381910ad619840038b5b03ee2efc17b84ef0ef6331c3848b8e89df0bdc330856d0f321dec37f875f1f1e32bc2828a9083ef30bc55b8d57190a07dc69f448f800212261f2945687e729a45e1889117c10f961a0864686cf0d9c62d43dd98c216ec63343b584823c5c50942ed831a01620c8c5b517ed04e600382bd05ee064433c800705ee0bb42da8aef02723682176cd2f1af62b142478c948323376c54d82ed19810636000861f042e515a006ca95057a2b4453e8c491886316c6298c3b18ce17ec0c88a8d136606340064327895e12b4563428f800e360c5748ddb1b3a2fc451a823705ee0a3c49587470dfa0c9a1d2c369115d0e7e3e58c94869b31842da8c5a842f08ac76d4187800e4e740c38217000e05a41a6832319450d360b4865f096245d41a6856906d2331a1b3cdb715d2376c5f881f7198105960b28c52868746248cd421795222b3c57784b1042e3e3a191c1df0e0907f60ef8aa6830f0bdc6dd8ad7195e08dc1b481df0645059665c8daf15c205a45dd4001800213ca003c00717b619a45fb40078cd619b46d04001800e000435994568003059401e8803000214f40fe8187000e15bc32c8fcd05fe0c340a7851314462eac2b78e4706520af438a850704421dfc3c0874f0df60f943eb41fd830e01620b2c007030e01640fe82bd00e205920fec1fd0d660d0a0fec00703fa061c02c9395133d0d0e003945683fb001c29e818700b215bc09185b507e6194a0c3c00702a7187ca2b40078002001c01e81530616200a0a9c00105fe001c42a82fd007a1aa432b859c800f00040a98187043e0c2c117855f03fa016409b800683fb53dc43841878c2a195c2cd4153800219647e682ff030e0d0c10f830b06ce01641cf87450a7607f42a3815283fb0c3c277894d110620d445381fd1e610e7e02c800686cf0d0c00082ff05fa195c30485ef0fb616621a1c1870002195c76d94ad00b20d0c08f820507490d0e1a08318830f000429e818700b212241a1894d09e9061e0c3822f00020bfc17e86570c1201ac2f7418780020bfc29e818710b20e7c02c8817276612241b3894d10f602fc3d783b507ba141a40bc001073e1fc629e8342873f195c304839f00711f5e5b1890126ce34ba3a1d3a710022a6457e843f8b7636221eac60900b10e9602c8b6919722e9c6638ca3182232543a18cca8727089c4a3438d80b22da45b186610fad08160388aaf07aa19845ae41a18c120814120412380b22fec665889b15e501ae45f90c0800313cc000806b102d000629e8001074a068403583130726157c1c6811f1692219447c843f04262e1c02c83291caa248c3f88123129d23e62b986090bde3f1c47c47cb8f962b1243dc87b16691ece5998b1f17063e3c58441a18abe01ac000811f280e2f043d9860f1fe60164547836716a610f40d082d317aa3d84a518bc904be2e5c53e4bc99e8e2f2487d4bd5a21e3d3c5e4c42b12751ecea03811f0a7a0bac02c8b692766216454783670fe22d4c16c8f4f1c4624ec28f87b2978315cc035800106260144477406b80d613ca5d5c5b517091d9e3b38db718b605a457441f99ec207e41214a9b9b922ba40ef8cc0933f0af40b2c28902ca2ed2035c06b0002267c29e88778c3e110238ac2210e2a21da49dcad7012e34fa2b7c3290ade24ea539c2370856025c7a14a57a41623b24cfc06b28ad1c562da874080d701ac279465386521c52324c13b046e2582035c0010622157c1a0842700d6084e2ab874480d72114120886510aa501c5a4811f170e150c913853d0b8610fc02c8923065201ac3f881238c92048c54d82130a0e295a109c213170a2c845b58b6f16aa15b44484213a712048c194880105aa2e5c12f82130e9a0a3c5398bdb1a42267a109c6f90f120a5c1098baa884f15cc4ab803882cb01645b4842707aa05943eb4137826e13ba328c65117c1001e0038c6717fa363c17b86610ca5001e5e08b35198e30440038cca97834e9c03882eb05b22dec7118b5c91fb16fc47e4bb58b6a331a0b2c2d3176a05945dfc5b518c11f5e42c8b0b1642295c59a87d716ed251e3e78946977b2a441eaca5705a60f525ddcbe91b9e1b846294bb988ae29825dbc059198e16ec6664b5d80b22da49d383a31486077c5ae88ae976b373c2da8dc887ab29f453483d515e52ece5e08c5291372ecc63243b58c1e52dca4882410769141e54a8ad7156e2b3c53e8aef14d22bcc988842b0cd2267a1dac87b05a61f2c5cb83b505ee2ecc22e8e290a0d0ed65db8bc317c22fec1da889a976736fc0fb8de4972f31845ca8c49185e319411b842b012e437c05a8f4296f72b1453e8a690cc253a243dcb0b170a2c8452b81f716dd20265ba8b9726351f2e6b88bcf1b1230ec0fbc1690dc100060fb8001062b14f427941f983f20e420fbc0890026021c06080c9258e408c0fb91730682392c40487ca80030c5418b834110aa00044c2887b176613ca511cb7b14452ece36e8187029e0af444088f5152a0ca478b86b309364dac723861f091a526449d8513087e) (ReplayFast.packedGroup 6 0x33020fcc06b00b2025c15e87af299a07e44b588a729d6220a0fcc06b02ca025c0008aff0c360d0446d81938af60e9c32d831b07d6091204bc00102ca01ac02c8341012e0f640b4c66f09e600b41df84f8812f00040358059299a200429b8541262a2abc04b811f15e21ebc54c4165a8ae01ac02c8801068200740b38aaf274e2d7c33081650abe2edc1d181e3052e37520b2c06b00020d0402c801d155e19845af93a702ce0ed440081650a820f642188729087a2edc1a783a303c60d1a0b2c4f3068201ac00e8097023e016457881670e85025e1a08001277a08bc458406b8c3e189ca2b8001012e15040b283d9068215cc2188609003a19bc0b4826b005a00ac00c806a812f187c313809709e505a610b8ae50cdd0596a2b8001068253dc304866f005a00ac00c88bf11a5025e0008aff0c12515a038ccaf1f1e36ea000c0010a8a01c4311807102ca53cc0b2885500e200043f182e721d601c40b280010fc60b9c42a849f104a23c415e818703f210f429d840526ba025c0b4832903260bb42b48bab0e2a08843bb87810f061bec0fe8205156e23b4579420590021f5c10284af05ee43c20fecdbf12760a620b4c07102ca00043f182e710aa127c4128058812f016404b416580e200041a08349100201645ad88f5073e15040fd81650482064c0b483e5076a0d9c0fe8ad714d22bcc25782f70cd617d443541fd83f60d040fe87e1040905a602c88f50682389c4b38169177909061a08c11139e29f417181df024a09044228f94869f30bc6308b951892319411b842b21c90d2630f8070868f2fa46e78d491b5e374c5bb82370856097c86a4097985e31845ca8a7d1892319462d8b21012e10ac11b82211e864dac858416983f607f4813907f1c2205a41a383491b7e4acc5b742e3982231845ca8a7d03be1f8207ad2b1292501c6000807110aa0b8c0c380f5265e1514193c62700b20c9a171c071000203d42a2818710aa515c42e82e3045601644008969274e0cb62dd8496840b08145f442e380e2215407a83c50002408c2b9821700722b94117871d116903d6038800101ea061c1718545064f25a40fb85c705db0bb45744323a366123418b42ed9b9236dc6c18e4314690b8e0c680f528ad08165f08e43136d064e6dd8a3b1b122bbc7218dce81eb01c442a8001030e03d41df824103261514a49853b1c4e1a1c98a85f1040a0b8c6f38de91b822e2c5fe8c6715ea08dc0b4930285c70ca49ca83dd0b762eb46ab8dbb1bca19045c242978b76373a147c4af0ac508160008071030e01640c9c60907321a1a0c3c4e710a901c6038913900020a5c5fe8c6715ea33342a08dd5064605a42a28dc080e30a5c10282ed052e08140c9862716262da45ad8187051e0af403882e285db171c66042e385b22dec1d285c717e1081614b8193040a0b8c99785d318ed0b8e14b82e3040a332c2f98a91118e2da45ad8193000232140c38cb90906115464a83bf078616ac3308029044e2cd439d86c4840b0a5c1718193030e538410242e38c4e064a14bc18d032712240c941f58b762fda0c9c859030e064c0fa832d1bce2ff46338ccd148638ca0fac19305c6061c0c980010a8a21ec16a939d03ea0a5c5bd42e38b76331a14bc165073e2a540ef8661074507d62ff854510f5064e0c385d1120a21640c98bf51612299c5f3866305a64d2a0c9c667236e1e8c3d686fd0e4a1ecc404931b24520da453d41878a820002031c5b70c0a0db2006c5d118bd0006000862300c600040c9800d29c207dc1b08af50b8e2ba2006c19303ea01c40068063000253844a8862716d207dc14b81871bc22ff45a88da6830f171c5528186852f222c6ef428f94fa314c6f68c6718b630440ef8902801b07d40c9806300020034147836115ea53842e38766851f0004031819303ea00349c394e1057a1d9c3138b13051e15ac2e38dc117fa2bd46d3866d22e90a3e57985db1b7d0036a70800c83eb14f40008063229a189ca70819303ee07d42e38dc115ea363c6f48d5d02d202720fbcc670b8e316a0fac0011c4e018c313914d087a53840c98ddf15d236dc6a88169085621cc51a892b1fad06b60d68ad70a3e2ada0d6c52d0a4234fa0cfc327157212c455d40638002188c031418780e2360c5748d9d146a0494010406380c613ca091c5ab0cf502de32b881480c7064c0318a8b0b8e360c5748bf11b3a3df451a40638002061c01e88550b6614f40c98e2710e6048c8ac85710abe16ac07a843d016e23bc315823d129e150c96b852f01a607d41c8884b0e26258c9b1806302ae1fb20c9c12300b1061e00086230002061c0c68123032608146664193a74e2da40388859071a2abc10282d50cc22a445d38c111946332c34182f704be12b437d870f069e0a5c0c988de831b189c02c41878002189c3f84139966a332c16a81ac8247189c000c001031a048c42a8139080a0b8c28c818705da2da41a6828f21d6001c0c882f7176215ac2da8da11b121d0420f418785c6184c42a822b11e2238418385a0827313cc176818d024600048a6894f28ae0f74a668e5516d2185c11580f51fe6532c9c3808f026e001c09c856d030e0fcc5ed41878ada0bdca06893082732bbc51d8dbb06c2067a09bd4cd0d79048e0c6800100b2123c202851903ee048c5e78b9517d229a45d3813712a2194209bc059179e)) (q (ReplayFast.packedGroup 6 0x37c094c619229613ca06fc0df00020bec0cc817b06a5037e05e855f09e502f609c862300020bec0cc835301be05a402881390c4e01649c381a104b606b44778567299a047c05e84c30e9a1e242f181291bbd068630b822b0ae2043c27d41998d3a00020bdc85b02d351d400041679db6515a0b2c0930846006a09cc00105f60d048c083b506a604e40b2829d06aa00041a094970f62484c75c416580020d048c082fb292e0d4c106861f166d04e600083412302037c091c22b28ad037e000834123020beca4b8353041a01444058b370ae623ba04ed1731d71024610781aa80e3207c9f9406b8a6605ec06f406385fa20aa024c2f707762d02003c22304520c2c00840018002001c2ee403d8a4a148c5a3400d8c1246a2003c53d0003003454a806b0002001c9388539232e458c8cf93a7007a018c0388049057a02749c381f7024651f4094856b0b8e29045fe80911b4d048e51a8bf11b6e2dfc6ce835f289e466a048c2f701210276315886d233a07bc05284c7025e050a038c62b03e6150c09c40638002001c938919728ad00760b28bf0800f01c43118001000e018c006801d14a22a540fb80bd024604a404e85c71ab90276a3e84af27420eec21585c711ce02743a687890f6e0d149be41298b8e37a2091c0bd1b9236dc6a88ddf1bc2120c257842b221102f633e8d82812319b41a14071800201ac0318a5110aa515c34b849f038d0076313800100d6018c0a98e5d29c2068400e4063801a001c9d080bd00c601c45aa8b6316de2e245bf84af08560eec2c2407180c602f400680710c464ecc54a834d024604a40488d570b6a3542048c2bd085602445f88ddb1b0615b4335828e825351fc6db41239762377a048ca570e2901c60fb80711bd2378453c8221150d01c61af82bd0b8e36dc6a88d8309be377a031c00d017a4ecc000806b000e00f49d08a9510aa018c03885710b56048c8ac865b28ba12ac0948b2108162d545b18b7716de2e24215913116d627c498e809127f6131c08f841b20ca22ec1a2910a82530004035803d10aa003400380bd00c601c42b881230cb60e9c33793b3274204a46f48d8f1aba319c6e0825f085617943c384f30e96250c048412980d621540068007000200f405e806300e215c4091865b074e19bc25593b327422a5416a816706be04a40b481990eaa1e443198ac3145a120c45d8bc3023e466c0488d3483331e1439386610c7e363448085e282d334fc6b884830cc24b7a094c35f274235246d78d7b1ba610ac0944167a74230bc6298c3b18923194241842b226218cc621879101221d244a141298cc245aa038c07103ea2ff2038d3b300e22ebc5c54071952a04a46f48d8f1bce357463380711b8104a69d085bb05aa31846dd8de51aae36241af8b7d04be1984a60915b22a60ec42b393fc817b187c0b4806b10aa11f476d83c111f1024645a8316800f001c035800115fe07cc1dc400780d6000457f85f110aa139c29b81f3001a001c5ca8bc3179e2f845858bdb06be02445fd825f085625543da87610eca047c3c4870f036a179c0b192f88123000457f86090c0e05a2003c00100d6256c0948001001a01ac0f9853710aa256c273816726e62bfc54a81990c3610f449180070ae216ac091865b074e0242003c2f7270e1ebc00381f903fa081410b856d017a10ac2dd8d5c842f36845a28a3a840b28fc5a28da483fb37042dd8dba83f335c46c48d2f0e2236320ccc00103232bfc30481698c4e515a0b3cb1b139d059651a8db71b062d146ce400d8002003429c919f00b104e62e7819901a5033602682f2801b063400640a98c0217f46a040978c4e188c30d400d801a2614a2b400d831a0032048c65b15fe061c13084bc801b003402c406390aa23c4307894d0ea650643b78393016607ac09793b6801b0244000806b204634dc0d0801d0c3e003403185d10b6e19e41af85bf1e262fd2006c61f001900762b98855003a0994115887500720c3472286a8812300041ea8afe80eb1c9c37f8f8e80e315b4257842b0cd619842b1406391fa018a035c0750c4601ac000805900ea49c404b80a901220d0440083b5171a10f41a7835d057a1ebc393879d0dfe1d2c06681911f1e01c46c48741063903365f88f8f1bb502a69a7842c812301d42a0862300ea0004376809700d601640548091004a022c0098087258e24a43ff8883294e21441188248815301ac0008059068201d4938809703fa1bb447d93b3076a00b4440827f17561c54110843d0eee42dc1a786fd04be2c62048c06b000201641a0807524e2025c3768921043e1b74054811f012102a629b88b1009a030a04bc001068201d403580590c1e2bfc1ec866f005a00ac00c894709f101d60358801000201641a08165012e14e406682bd00ea0f64024813902ce02b446d802b0f3612d405480c282cf2c4c5af828902ce51ec0f183a282cf171c6ea413980b20812054c30f119101d6000806b00b2059404b80cd06822bfc8a6854122b240b403a8139199901d602c8167155e2c4c4008af1057a0d0454c83a3023e075c9de80a900e90336000853906824cbc2af8615259a05a204bc00102ca01ac02c8801068253343d78097057a07e41ec81931242236ca4c82eb15f62b04066813982723042066c5c7019908165ab85c7167107e604b806b00b215040fc81fd8bd2) (q (ReplayFast.packedGroup 6 0xcdc95c82cb0f3603ac13d82290b521f32091d2610a8a4caa07fc2f908f6138401b404f89a600da00ec04f0c46004c2a28013009e048c00e822b01fd048e02786230026013c0918001071e05142a2862700b22c142e389688247000417c801d009e004c117800f13e103fe2a08326803b013c31180130a8a013c00e8145064d00760278571003a255c9fd404f809e03fc10593dc81ff013c00e884527b9013e00082f901fe05ec00981230c4a152407f8129108a0a040278613056604dc04386a6809f03fc42288650252000400982f9009e160c0999482809f03fc09481230c1e054c42e91b509f22194027415381fe004c091815307321d120a9c86500261e9c9fb41298c3e048e0a9812328ae054c30b8129000203fc00982f90a8213e42d0885d00a6206430b884503220fa416282b6832321144708137111a1cd20a9c0ff00020be40a9817b862223ac1994153a8ae004c2a281290026150427c885d10022e1c02c832d12d104a607f842728ad03fe00980ff028a04a4202854509f2152429d8493111105162a080128267138419b40ff8002007417c80ff0dba04e2094d45701ff000400e88dd0027000417c801301fe1b1c930886525520cdc09984f281ff13cc07f8623000203fc00982f90a7a21dc10980fe8223156c04940ff8026000417c80ff0222014418888ef11d615c423d812909e504ce29e917b006d044600091ed01fe004c17c84f310ca14f48bd92e9025103fe009800105f203fc18888eb066103fe00080ff0026044427982f90a7a452c30a8440822303fc000801310ca0be41e9917b032103fe00080ff00260be4088813309e504de15782ad0c2e012c3d54133908a14f4a4984410c2e0fa2088c60d0a1613ca07fc013000247b40998137170e2164432811f09e6044407f4137802604cc0bd810e8267515c00988650266014c01c8b87000247b442c811f09e614f407fc8010b86016454c8136819f076c0ef89fe810b022c04380c10196364a01cd4f7093a00e2031c00f0f9d004e000806324ba004a036c0d10c59019601180270979017630a859a802713cc00091fd05f2004c8be853d02a5004e00e808500da004c99784f4802701b400091fd0c460bac00986550a860194315801d05f24dac27a800f070e034c06783370b5a0172067d2210b2e156407f406d89e6007400082f900da0514114914d09ea515c30988a32896033ca264145803a01b4042c6dd11020214009406d8002004c32a801d043e018c8fe82f922fa157c9b5806d0a7a389c0a286250c1e4c643a288a30c764ab42e192210ac20b4402f93b313ca1af4489874d0df2281c243825108bd05160318013003a000417c86550a8601942af891100db53dc23e806d0e561a92094c53d034104260a283368027004c0c9800109e613d408482f90cb6453424881290af24e7c18b8231009a14f41d684688253453400082f9062e3fa444080908027064c279810900020be432d91fd0a7a007410781290af21b9c21d801302a706842ab8404802713cc315854309ea4dac36e8231029a004c023838700be144c3fe8b1d230a2adc69f94d9185d04a6000801d041e13cc17c865b0a8604240a98129114622220a9c88102a6160a0d0c05f0db2171c582419983ce0c8a0c9c4f309ea04240c9914d078e48f400e419380020be40f381090645061e062854a82d323549914139a46e0cda094d457021313cc000801d05f2196c2c9850a80c7000403192610212000417c806310c60cdc01b86c680c7000417c8317041a524c00082f900c645f4313815280c7000417c80630d8e498495483370dd603ae2bc866480c71ab400082f92772195400e92a501a203aa00ec00123fa4ef2000c0011d16000417d8063076e00749e7812904da21b409c82db276104e6094806300024f3c00e826d027209bc17d806f0d9e150427c81e7284a15d43cd83b717a60a8ca2b886f289904a609c8063003a000417d81290682061c19a801e82730074000806305f60edc9e7949706820d4c16687d909a64eea031c01d0a8a000417d8353000205a409c800122da0a7410f949705f645f4136827304b6018c00e93cf06820dec42a8355072215240b1818307ea21b4079858909ee196c31186e30ace108c1d880590b162c4c2f187870ee6163c6e48db7282e360a0c8c65b02f715cca2b412985f64f3c8c0949700a2083438588e3101d018e2a0801d80020bec031835302520edca29801d0a962bfc14f920c803b000417d80630252514c0bd8539232e1e54485828d03e6016400e417b80020bec0949453076e152c00082fb00c604a4a2983b706a64f3c57f920d05be05ec30d93b5278105ee000806302520bec1db920d279e0b7c0c84129800205ec09480a682f7000417d806306a604e40bd82a3053a0e4434382fb06aa1564286853a82f700048b6831502d30bec1aa94dd0f6104e60538000817b0d946f84063862a018a04ec2eb00f9018e279806300020bec05e8bd3279e04e4376809c8273000405e853700c60bec5e993cf027211ac1119253295e00bc0c994568273000405e806305f62f4c9e7809d91020664037917b041d018e00082fb017a2f4c11580630c1e187c595406389e6000417d80bd17a60664188822b05d65064031880d15fe18241a9827b018e027206fc363052a1f0c98d40bd817a) (ReplayFast.packedGroup 6 0x8c0008013007214e400493c922de0e3a004c013007214e4938801d00020be42368025015a009c09781310ff20164034833d063e00240db82c505e212545834059825e0be4111806f0fbe0eac5f94009815a14e4034833d063e06dc1629323098a002428a83a0804f00e40098025015a1864000846d0a72008c9de92570372088c0e581ff018e016c07c811b21761e540724025802600e49388001003a0be4012879b00b2018c09887e700de1fe411d8067113a009a033c001003a08ec233927280c7009402c800105f211b400980390a72008c9de889d0a8a030c036804d0292496c19b4039803a188c012803900460074000801300c6019c19c80ff2909019e04593c90d0a22f2031c025003a004c03187e7000200e4a7082f90f3601bc11d802680c70094000801305f2007401c846d277a08a411187ef00461e6c0178df902e627e4a70832309f21364a49806308461b048c5925508521d62031c1692406129c41180a3085100e637b803900460004009838f07b2063400e4039803a009402c862300710166000838f003a004c17c8015025e12dc09193bc8073000400e82f9004a1e6c00980590fce01bc11d802704760be43cd849d09ae230c86b803922b1016600e802500020e3c00993bd113a0be43cd84c7091a18ac02c804d036615242728047003a0fb4122405d8dc6059202cc01d004a00041c793bd113a1fa492d8027a7ce0912012c4f300470074000801305f214dc57f85430c56008c9e79261121249742a0846d026a058c0bc825b1086189c01b85a906b612ac0cd914d262a01643d7802512861d343a387890eb6054c2818bcb1b7d00966b88d2f0d623632011c53d004a004c57f80630a6e494c8a6805d003a0004315854305f21c346d18023004e0304082914106460c4403384e700360a1c4664067897a00dc197406380260094376801d000218ac2a191ed010a14f4386402580ba007431585430026018c03386dd004a14f40c440258a6e207c8d08231004a034a033c53d0002004c2a182f9062e04bc00e805d00c618ac26591a1001e034a031c09715fd017600e801315fe14dc00082f9283215c430b86230abe098402e82270b2e04a4188853d00c620a4060917309ce129440280930119018e974862b0a860cbc27a857100ca07442e5405d80020be400e92e9062e4fec29e854107410076000801305f20074930925d02f24ae409c401d80ba0074009927128ad017600e91970025007602e800105f2019c31292ad02660004009805d003a019c05980c900c60c0c2794063800247f4009805d003a019c059862500c61a1429981130446524c2798549098e045c353911901a5045e04380c126e9044e00980630a661a14064800123fa017400e80670166189417c888101220c8c25e8549022613e443784d52899018e06480010026017400e806701660be420281171102018c04840c9800201740338625255a0be406489150002004c02e8067003a02cc27940c98026019c3a2853300ba08ac00091fd003a02cc09b80c9022504de000805d00ce004c11382f9283222a2059c625255a0be429b86ed0e8a220436e8091016604ce188832e816714dc0388511022d019e033945680db06249e3406780ba0004009806d025e003c188822704560be444e880f065e0d5c033406d800204cc00e801305f202cc342853300da04dc0a3891080db000400e806d00260174115838f044e0be4a0c81130f9e1f7c2cc4113810e03040ff82148167004c000805d04560e3c099822705f25064038812902e6044c0a2813f016505160dd81ff027f031c39c413789e604ce02e82270456004c00082f9283214dc57f85430b26196c130812906221504033c06706ed04a608b810501d5007600082f9003a49743638273257204cc9dd401d8c3e004c000805d003a515a08bc07101860134586401d85f2506411582270ae600749ee865b022e0cda02ec00100260be418b805d24c2497436381a7034606942a08129003e101400082f900260c5c02e92610346069c0d2925d0d8e150409482750c5904a69e782770b0e20ea02ec01300020be418b805d026e04a43128b790bb210143098adb05ca14cca4980f510da0df2094c12928ad04de30f801300ba183457f800105f20c5c098812f23da021409f8137294213ca09bc01300020be418b812f026201748f68085027e183457f84f30b0e2044138831f087104a602e875700250176009800105f20c5c08f91ed026e051402e927102f606442ee94b327662da457881290dad0646009800105f20c5c098812f23da183ca5691a907b21f3a0bdc14500b1017602e945682cf2dd42918b6080bb00048f6813700260be418b831300ba14cc9e48a5300c712cc279405d8002004c17c8317026204bc031805d00020be409b8d37028a2e1c32d84ab100247b418b811f00b22bc445d843f1b1d051630f8166826f003c09b801300020be418b814524e2145c29b86250a8604bc2a081f1289614f40c481b709ea1b045a541539b3a36dc6ef89551aa10516a2b81378a8200040098aff0c1e182417c8543062e04bc0a6891082534d7415e879f0efa1c545d54123a5d248f200ec609003903ae3e78010803b53dc59f4013803a0004930801305f203ac08694dd0a8a060a075c001003a4f3c009926124ba0be48b6820d0246))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0a384eb03ae053c3608047062245cc0dd80c504c5051e3698146829f1b0441882be829b3ea40aa8ffc817f053c05f84ed0da502fe0a786c103ae1ba491084ed09d244ec03d91d3017e031c0628017002a2a8411f814d00f20cdc32b83010b72167495e83bd1539053e0eb873d029d06167d081551fe101ce86490b9218a3cd47f890c305720c94039414f8dd248840a8814f083216ec2da816b0c9e183ca2693f682a325fc01281dd1965053e09a864f0b6a17340128c708297053c275807b23a6031400a814a829f05440a780c50dbd05ee32785c702d71bbc0ee816a82eb04d420a910282d720cc65b4141a10e093c83a408b997e2b9c0ef8dc680af0c6418b831b00ae01de20c80a080af0c5c0008319067e0bf418d90cb0c4618ac03b808b00ae028626c807880af104c02b814101420bc403e4141a46601f2084caab13aa27744d089d313ae27840b584ad1645022e007871c80ef01dc1f7807880ef0fac18d405380ee1e3c31d401d803e09f200cc01d1016011c02a801900a60834045849b286218742738188811700744058051009a05ec029814104ea061400c804700aa022c08484eb0c3a062443781751da506261fc8422830b022c0c281b302ea1f920c2c1eb03de1a52084c01d02f60424180880b008e01540298189093e061427941898116136a0c2c4230de22012084c341003a202c028949702f500763078aff00a6050423e820d011600740844141803e5262029c00101160504307817b24e22cac2b9847d0d4244d49c883cf0c3a0beca1280530ce505ee106818e82a706241ff840d1d1105060bd818502a621541068141031a063e13c862129310636412801e830b14dc90b944682f7202c0288855009a054c0bd82bf03da480a0bdc855028205eca4c860704cd05ee00f92710c0e51e20a9c0c70c3e39e208cc66126dd03ce02692530461032e1be820e816302c40658988815f034405740cb85b20b4c4ce40b185aa0b4c4f140af818a0bc203cc855068203cc06580790ae202c40bd4079819601e405786d306164a7c2788185031a006a088c2a705d502be0658079062e0bfc8b684f10a6e235a03cc855068203cc03c80b10ae202ba058c30b0e5e211c29a40af80f20c2c94f80790616211c27880790da6044203cc0cb01e601e41e8831b062d01e6079815306363ffc065815309e203cc42a831b00f20bf40bd862301620bac1f880190232063c0cd80ae831f13c42ad84688233189c30d850a816303cc42a80cb02f6006c0a98623031e45b417f84f10cb20c6c03c85910232053c17e914d0c4e524c1f88019156a156c0c882ad0162066e0638193847a01f20c8c2a91d8202540c889830b8a25f20c8cb1d0b9a204a0c7c55d09e10636423809282f717240ea83cb280504fe09f88271941037e16980de82a70c5c065c0f3061a054c278817b0196196c1d3853d22f5032e32a87e70196002a0bdc17b001e1f9a0bdc65b074e4eb20a9c0f302a6265c278801b0ab605ea0c4d09b080e3a1a0bdc86522760fc404941538622054c9fd417981960304a5385d905e103ce00780f30616014c94f87330da613c4088c1110035046e4c9898d0856266a079c4f100a605e40799271028e06340bd40f382f6014c0c4916d031e01ec07b80f307a21b04a6491d3002a03140c0811b0b821734571418f89e205ec0bc80530d6606361e6855b017e024a0c4c4f102f6014c4cb886507be44ec088418595fe15940c282ab057d061657f8565057e118ca3540f99142034407c4147a2761b0403d814722da0c5c06280f30a664dea0bdc053003505e602981718036057e2e985c10b9a376207cc0f905e1054e266855f09e1052606384a280a72c4402941478d82519c03d4145a2fa08ac32b8206827f0b64417413983f604da029c13500a6156c2784135a2761b4ca6485c880a7215402984f1026a0c442d093f70c2e027209ac0bf012611f49b985c9045e089c115830b0abe04d457f853727e6183c2c9801104c2132ca2a862c826f2d3411c930104b2093c0aa8e5a826b14f49b5843d026a268c4f989e713da262c4b98a7313e904d658e8ba91526333c66c844f19a1014e278885526e602fc02981370aba14f42af93ed231a132c0b88edb0272524c09a860f07ae52b49b68aff2466159c09f809514b625cc54f8a970c92291a09fc1af033e170456a8aeb06ea2ac209ac55f10aa04fc029c30d00a604d209fd3ed231a05c404e8139940245f209bc6ab05f604d62af863882672cbca248b7082530474134412385a6470208dcb81013e0ff408bc18f2062063c78d8f8a822701343c54109a2b217ac2f69432820b08ec90a40ff996e148c6494081a746020430140ab8cbe02aa072c32f255a0cc4068814c819328342918a28816719e433a89ca815b12b43348930815712fc325864d20b6163a01ec03d110a2d62037cca500dd025e2948c8a811b057c3f9406f9912146c645405b84e61ad4055805b0ce1004e009881c80db17ec30040698432524a033c3050211018e0e2800080b715fc21940598cc213fa01cc2930309009e1b085da804b0dec45940138096004a011c6790cea30fa00ec3c907821db2009cab50e6a031c14040098cae15d42bb89188003000417c8013003a008c00493cf24c249740bc802508d609bc3f487ef09e50096313801e8013) (ReplayFast.packedGroup 6 0x1c4c4744133839e228490183d680bf00043c9800123a205d46bc86231aea04cc02f8b59045605d46bc805f16b2184c47f8b1100be2d649fb8c8b14a228249108abd03f6076c2ef41758b8e35cc02f8b590c2e08ac47f819e826716d46b9405f826635e402f85d11af5017e02f91d1191504ce000805f1916019c42a405f80be2f140ba8c3306d219e41b1800d05a604cc6bc81e908ae0e0c31e825f0e4235dc3808627291e2512099c05f178a05d461982f706c6187c3118d771aea15b40994175800205d46bc80670c4633942e08d7482eb05d433a8d770c4e067e2dd8d7482eb00341b1805f0c5e0dec14182eb05ae067c0d0818f0cbe384c6b9880d0b76182470b8d7504a205d46f941a1843e088476d8d72833f00341b185ff0c5e0dec14182eb05ae007c55e8a0903f60aec0ed871f1c1a1c9a02fc79300be35ea033c0670c4635d20b3c90f259e1172033c61f0b6a35cc30783092666349448386250b4628246bb84eb1abe059c5ac822d044a4f740cf80670a8e2f149b98d69291e04ec361419f90de1a9c1eb405ba2da016c5a786be82cf13ac6af860f08860a0c3398a0902164ccc3128793178a2c449b9813b291e400419f8c8b05a63fe40f092332006112477e410b8c1e2474209879311d1041e3118b10820b4ebc5b985ff1ba103fe2768000811716d42dd808a81cb32742da8c9a81c308244b9409b81ba1f4404d409782762962047c50f020e1fd4100818680df0024a56403d9412077c4bb400d807a037c0d6800d033e01bc07280fe807b041401e809704be023c1698456812f037c04b800d033e038407281a0820b037c0cf803d0506025c00f800d02162cec072c6112351037e0cf803d0506025c00f800d01be465c2e3816681bf06b4006819f01be465c2e3881a81bf023c04b800d007a067c16b845704be465c2e381aa812f00343ca819e811f01ac04784c9012e171c1d74097833e465c006408f833e49c4006406b8f260002006c001007a06b404b82d31a6e067c340806b043e088441b8893125e069c1c1871f0e0e00340d7406b807a06b404b82d31a6e0a0c0cf806b003e1f1432e81a512b21bcc90281af125e0cec17c889e80d700f40d6809705a634dc141819f0a3219fc340806b2792039449781a70706037c38f825b0dea1c1c14d808f22fe06946fe824d0e32058c30e81b905d642f4188910c81cb0cec17c9225237201440828269096603920d7c1ad012e00f4141819f003e1f1422e81a4835b474400041ab9b8a148c6bf41a19b16148c6e84167967a30d201ec1ab0342059c0cf803d232e171c190410586760be43e981050f7506ae0d0819f22c6146447993150b8e20da0bec17d05f6538c49e41a7833e0da4a2081a4812f52a404b8c7c834b069452a8c28834b148c43e41a3839e07fa0d0c519080a0682085c857021506860cf92710079067e9ad8519033e1a4c177419f833e171c29f419fa6b61464942419d82c201f20b5c16b1491066e0a88a1a8323077c1b287250db60e245769326831f17fca159150831b154c1bf8632830b1b0403e40d18d9603261888136811b19cc046833f13c102363fb84eb011a03443118625030a28c41eb884b01920ec4211818907524c62064c7f7011a03440c28a3107ae1a9c4cd83630c1e13b4514837b141a13ac50b80c9231e48ac2a591a9123d061631185b5146d03463fb849f0edd02362768a0d09d603240e78185018a03445148661142e188c0e98547143e19dc0c78191031a02320c8c6770cc212b423c84930a9e44248978a030ed6112c4a0418f8be21c0c3d48980811b19dc50b8a370cd228a41bd84ad0c5e0fec31d82d10712079448f808d231e46ac96087470e920f8c1f0875b0ed614042a78435085d023631d8677142e0ec40c781b3023e014c01087b5011a112c501418f942e12b4935921f011a16845018b271461063633b8661095a1c7c39187490eba1c9c3b8918f0a0217c422594cf0762109450187f3130106161ae86d1139505ee32a865702390556402944a829f12c41ba414d829a101c2018e8c829b428c2078e88828b0004339833b00f21504684854519fe146c42a8c7513ee078c00d855119da1dac3ba84af0e921c94260891b24520ec408f81451685048e0918000829719cc00041338bf20672091c79300f219ca086c123197e0b5459740f781ee09641278ea881ef3afc12890dc80e701cc12c825121b101ce75d824f1d490076192824700e5005e0008673003a005c36981c901ee106496b40f7808e45cc07b80c501821b4c27681c903ae106427585af25de19543f48311247a222439e833b02f6052c429854a802f0cec0a5810d030a04cc276807b23a6031c00b823d04960532099c14b021a061491081330b1a00749fd814f0c9e051c18b84190635053e0eb873c826740540aa8fbc821b052c00e922127f61ba400785a30d82075c418913b008a44dc3c78419018e0c6c0a785af0af215f43f4810d056e04ca0a7c83127f6168c36081d726b204ce15680730722053c099858d04aa44420a7c325051644148808aa31e9102fe2e3864e803b1b040eb80bf0dd2488419d814b029e051c2758419031a063c02291370f1e484c186812f0182031c121854b0a6651040db809904d2113400e80730496095486c418f83ae06cc8b68317037614cc0e99288831b)) (q (ReplayFast.packedGroup 6 0x108443980d0806700040a5833b10e600ac188800502da183c2cc81a700721894462817a80570014938814b061600048e881e700ce13ac276841b091a183c11583d7235200468f0854a800b052c18580010676474400281e700224a1422d802b00f24ddc11583d70b2a529c45a402b8002052c0028011250a14c422c845b23a218448a580e7088600ac02a830b03ce0c4419d862f07f613ac30f90eb0612104c9b6887301963b0449b86230462024414182e501d201940698e27037a020ca6d81fb01120494041809f011e00cc1608f971e4e426401d809a811f023c07180dd1c5d023e74680d71e5d00ce39f808f1d1a00cc797409f813e11cc8fc409fa14611dc852408f8e7e1f047974089822e027c243845f257a11d4071943e8023015418581e723a2019c276841b091a08ac11385950e8a1a1431d853b294e0042033c055079d00ae002814b0616079c043802b26aa4dac06380c5080a08ac08a937680571194942400580560014033887f08c24a12033c02b000a1b0490e806121d600e4309936a80c3028404983d7003500ae00091d10dc9001600080050112019c276802b093e01842a3876e80570014033802b0a8e001403380390c26183c36e8181000a019c01c86130c3e18946b64039800213ac0a5830b0c460482015c00109da187c71386d1030600ac01c868708e214ea01cc60f0c2600e2033c00102960cec18580790da602842a284e900c2187c0499223003611a429d874480c3022471386250da212640c183f50a760054202874524790016769814b061600040a984eb000a188ca254005800247440a5833b02a621cc276861f09d60fec18880670dd2011c0e4918b289a4c4c87583d70c260fdc06a8623247a24fc0df808f00c2049405e908121123ca48158005212902f645680bd14ba25d45408aa914de059c55940bd817a1cda092c64f0b6a25fa05ec451088a3d541278f4280c3045c5c0809f08be4af4030839708ea0b0c357873109020f9a033c00102960cec0a9887306160c44211819f0002054c30f814b0926474419d887309da13ac188863700ce193c4168125011a042c555897d144a27744d78867017904965a68125036a2afa092c157024a298c5658a89091629da0abcad9024b04946234067800247440a5831102a60cec43984930c3e18dc23c84ed001a13ac10f81af169a019c0da8157002629845648add155a19e4024415783720eec0ab81e312f2096452c813b1cc9055e7f38e8702ae3e620dcca5d1502149c0dc8a6e80cf0004276800d02960cec8e88067036a3b1c5418a7114be06e61b48ad2836b096424341af8cbe124c23c84ed23a2023408585d50166219c2da94f1035e1a444bb87c713a906be4d289d312ea02f61b480bc807b00f44ea41538296000419d80790da613a405081af02960c2c188800106764744439819f0b9a193c0a9419f8c1e089c117819e835f00040a5830b06220cec00d860f044e08bc439819f8b3205ec45540a18002052c19d80a0831b1004750414f93ba16d44ef4119890617f429286610232459c347818c821700044df8661033e02cc0da89c7021627340a785d30b76037c4e4932f09da4744a7089bd002626e44c384831249053e0da89c7137e14a428e852b137a270c4b786152351042e0d789bf036a271c07f800d033e272c0598661000206e406f8309137a042c4e4856d0bee03fc009860f000247444dc814f138646a44b785d50f91042e0858000837303fc79581af8002270427581b901be27342e081ae837313ac2e980de836b06d42e389cc836b16d40d7c6231391067e0cf861f1399067e2dd86271391048e2da8a24822b1a14437888680eb0d7403a40e18c1215cc0cf8edb0e5e08ac11384b7096a44d43e6858081bf037c4fa80e10c3e0512070c0df13ea189c09140df800204540a285f30266262c16a806b134621544e88673034a27bc4f480df0cc253a407089ba826704540a288f7024716ec4f94115822a006a070c9d11316175c2a6801f12e6038442041158c1e229407f8623022a262c11293dd10aa04cc1158a5101c2177a08ac1af0246045442a89d0835f19844f4412381fe003208ac36301fe27bc1bd85f90506188c4f9856d0c1e175c08a9317088e038412f8b2b137500d601a8122835715c4a6f40598cea01620d3c22f0725069619d84ed09d201e20d0c36917a1056e72f8255049e39647c08e5a824f097c8024121a8965132054c60b232a03c4237406d80da02a2009c0010026474460340138026312c0d081a6802700040098b1703560b4c1bd8869001a01ac5c881a5113204842758c4d00be30f42dd8237095a31443078127162230a44e2813b10e6187c09993331bfe3fe43128fdd11764b048f0863710960ba4077815b09a1004e0d28617045629441128a1d1db6217400941ab834a17e43028c4f1c4230a20d2c1a50356188c62641a5834a306a0d5c5c11835068631185b51899049e5c884eb187a017c9388a751efa2712090cc070c46314416c89c51722189c4398c4f29c22c5c43482eb22b206842f98675112a225c275932f00be003461e8c290cc204ec256802122ce249480292c10242049c1b8836f090a11fc12e83b30d15069e2e38c50834b174c62841a18ba6306a091c03b008238e207fc0ff000213a4091419fa936166a0bac5710b32) (q (ReplayFast.packedGroup 6 0x2c000837b13fe010c17d865b0296015c36893cf009613ac439857b00ca21e4496854a80d3171c56f8dd108a6351a033c37b00a501962119203026d012ea2a806300160bec1bd800500f2006c26c804b00ae1b4c94f80618126128499480fd121601769808053817e05aa025c00510720c4489d805d01fa01f2021d4e1003e029a01cc67900be1984006806d29d201d416c8dcc8057073c81a401d837606cc2998394803305ac16a803a8023370c56c895d17c50016311800102960cec5888011000247443608019003a0014015868700721184a3840398d8202d403e402b800a18d403e401180221a1c000814b06762c448e8801d034a07ec01580050c6a00cc01c819a807700ec02140338066092c12a9070806741ac127906680230074000814b003206948e8803309d6012c29d801121d5012e34280190002187c00e800502960ac4a188e8b06762c448e881a503f600ac029831705fe4e04025863b26da529c8f0884b0bbe0254092404b800a012a029c02b000214c400e86850066052c19d84eb16220014186805310ca145c0c4804b8c6e1b2a019c02b003600040a5833b00f21a148e8801d034a07ec019927b0a8a14ec312804b0c6e10440a685cd0c9d012e31d800f093100ce00091d102960cec5888019000a03148f0807b00f9006630f801d000a184c20288b90c4a00cc35386d100320ac440e4019800a188c30f802b003a006402582b110ca160c4774019803a000420280050c3e052c30988b923a20cec01586230c4a00cc17283070d821a9c43981cf0c6e041c2ef8019007228bc51b89df0b9a04cc2768024807316d42e0864f09da006a00cc019003613b432785b502a100ce309863b056a0abc83b87a480570074002860f00560de401580050c1e22e420294ad0aee168474d801d05ca1a9c18386d1103900ae000814b000a183c2d0922106764fe458894ad0aee195c2b391d1003a03fc0fd8e9b286200ac16894a723c21dbc077803310e63ffc2ef891f0072042c02185f904be178c3c686fb12b2092c73f40398bbe054401c824b0b4a094474c404392da26240ef8994807300e401dca4d109a291201cc96102b23a7c49a8e8e806745b44a48358805700040a5833b000a183c2d093f91622488403e401d800a0074007806e803b00cc07f802b24e20014000814b067647442f886850c0e007c01c915910e618d437481470832010c91084eb0c4600ec18b811f228206dc0b180990736196c2b3806500ce007403080e502762e842da8b9e80cf042c03382f7134e26844d7816f13490196275800d00ca023408580b321de04244c8898f0c8a0082032c00d003a245c03080e502762e6c5d08b9f17320eec0564061850a212459240238cbe2e8a00ec00d003a197c330890d178e0da461a401d803a008c14282d306c604ec27e8be30b6a2f92011c21d004604ec467941d1605008e424883e803b008c00e8b01162a1b845b2401da83e00740d08012807700ac938804301fe00040a591d1061a0bfc9c780c3037605dc81a4039800a18d403e800102960cec0834033806600040a5833b020e001401c86cb0c7500e6002831722da00048d4802b0296474431b91e126da4a241c59233036500ce000814b0676041c8d48aff005649c400291d1061a145c029807d0c6e47842a584d9006500ae93880050296184c20288b9235201bc015830d0362145c56d8b790c6e1e3c172814b061a001430988b90002188c30f876f0da20b7407a802d043645ec0aa803389d624e2015c001000a184c45c806f080a14640a5833b020e188c8d492710c4a1bb48e8916d062e187c17a82fd00d21f5440e82af03461b04168802b09d600cc2ef803903c6017c0308065007637142da8dca80cb350c2da8d4080c336a42da8daa807712bc38885551b8500e621b85b51902330c6548555191d00ce275880123a202340858aab10ce04241ae94e9135626a492889a4805700040a5833b10da01e200cc821081e10242de8e4c800b00040a5833b23a2087c1888005031649c4015803300f21b4c05084e9001a00e423c86370946052489180d501e23e040d980bb0c46006430f822b00362c3c0688283029e4c0411c80f700ce1c5c0ec837f006a01fc20e818d0a9e1a8c34f82c30ed61aec1ed8779025a28bc9508a36803300e4019800524e200040a5833b00f213a425180f12246527c2a2831100321b7430f82148033001400c800102960c440b68039006649c419d807909d2128c078912303761a1431181b3017605247c080d50c6e0284369802b031608bc2cc861f26661f3c00f80830202034406f810b161e4c0411c80f7038600d409591db0d6e0da41b583db136100e6000800502960cec019807909d200348e880a10da600ac188927100c2024c16880cd01be006c307822b0c3e4ccc00f887301f62c7466a84fd18d100ce015800102960c4400292710616187c2768033007600e43428613003e220403880990c46024201dc00109da0014938814b0622474424f81a300761a14309839c807700140a580012352187c24f831102da18dc3b786d110020cec08391d109da49c42108479006600ec046806513aa27644ee855513a50196000886715561b44085833b001a0192033c123144d01961ae807306d244bc4d6403b893e00040a586370676041c8e884ed0346) (ReplayFast.packedGroup 6 0x13640b2804b265203f425480f1260200540b585c50c9d012e01c801b02961b4c022801700020cfc002806080874c042e9816a807300040a5833f000a0c2c188917d05d6005c23e86d300d601e44398a4f0ae2136431680c7034612a45a6809301bd005e035814b00f2005c185929f006f1654527401780d6052c03c8017162248840028037062e20e476d819c806f01ac0a58079002e2c4491080050cae05c4000814b067e0014a6f809c802f136418d879b002e4b5c974804507960d2a00bd3770522015a009c06b000a03e406d88068023004c00880050002474465b85c71961004e008800100d606b44ed8b9d006e19cc2b8862b001a017c00b82331f0208f49fd8057079621144a184eb14221d1c64c80130dfa04ec3368350802f00dc2b880010ce601ac00b92d7007201e409a8805061601f201cc001006e4b5c0d68011000a32dca708b2d05aa19cc313857113b622dc035801709d64cbc2d5841908260fac20b817500fa21cc63e843b0e3a12741888b1d04c2044c5a64037835a00440028cb70b7632ca00bc005000200a4035801680534744a724017800a0004588814b067e0bac11582eb25b63b6c910819c802300141bd8011002e0bac11581ab1db6058200bc06b0022010c009835d000a00044398017162200a43398051009600b403e8311169a53c46fe89ac805b0014910847d005a17241178b6722e500b60028b67226d00a6000801706f6004400281cf03f607fc06080c70c5a18248d4854b09d6038200bc37b0002010c4398011002627fc339800d00be00a496b801700ee073c0ff807d01820c2c113822f09b2223c0c340298c56001431394e1020a15c41ae86791f02002c2ce84ab2821005e000867325ae01dc064807c8023010c009837b000a00040a5833b10e6017c00b821f006e00b40148045002201dc8c586d3008e45cc27580c50a9600e4313853500ce48f40a0895106d201a45f1403980020dec0a5833b002e010c4398005002600dc01680290022011c8b980c50da613ac2a580c7244218b4054803917ce2f8c2d88be480230114188800106760014007813705d602bc088921d0d0e1b54032806f16da0042032c22904460c2c18880b70fde001c2a5404580020cec472402d800a0dec02180130002052c00b833b039e03e481a81ff018e3e04039836917ce171c5f140298002052c00b831102da00141bd8043006e0c2c19d8873002a00a4360804d005a1a1c929811124b604da01bc9ff14da28aa016c5330a72066401b802d0196083c10888050a6a011201bc04d000a08c401780a30d9e129c0b240298086052c00b80150d820c2c1888001067621cc00280290dba03cc8b182a5014606a40cc84a702f604740b284b702aa27fc3f58136802b0c2c1888001000a06ec0a1801d036614cc0cc801502e600dc032816509b2152a032c4a109d60dca01bc6d322e600962758186802f052c021837b002e00dc03286c10056009400e82ff062d0096000814b0676005c588837b006e019401580750066001401285bb02d501d600282c914950196000833b1622010c009837b000a01f416880f905d60c5c0b0862905fe1efc3068385003a1b54159809504b62ee201bc00102960cec00b8b11061a00dc03c801b227620e4038807c806f052c18680010676005c588804306f60014275944b006e04bc09880650d8200ac9099137001e031c2a5862d235240e404c826880cb01f4175916303322a1201bc37b03f6052c000833b002e2c4400280370bbe022c012403786f607ec000814b0676005c588878f006600942da864e802f00040a5833b0086004c1bd89ff00ae00dc03b802b0f1e44ec89b84eb018201d42d780330fce033c00b836914c100de0a580010676015c186811f00be0034021801306ba19e4027801b09d600dc000814b06f6013c00d84eb0676015c186800500ca01f40bc812f026203e405782c90ff2152c1c285110a1206da03ac0010676015c186811f00be0034021801306ba19e401bc62b0b5200dc11e810f09560e9c25e82b1235217c445d404f80020cec02b830d07f601e441c8071009e01f2038c3fb000a03f44f5406f8b76171c6e1406394a208ac0b585de80a3238411581848087515402180050c5a4f3c36882fb00a215cc76d865b116a1cac2a54051808600140288dc70b76370a028c005008616d42e38dcc80970b641698b74808b0014000865502aa0594a3084a08087189c03189ff28aa1b4417d837b000a010c0258655008a40d40fd868d2406242c00f846b033205f421e805100ae14d42718b1d1a82171c6a340518caa11ac0be890b00d9011602586550086018c022890b003e11ac0be805100db000403182fb0332195400283a722f613ac402801b2276257a028c46b279e015c0e68223074e00ba022c04b0caa010c03189ff28aa0dec002804505d6292c03688ef108a014411e806480db19549e786d105f6525c02b800712a5011632a806328aa1b4402280571f0214d41d384d507e2138c20c8136808b23bc4228051008a064a025c04300c64f3ca2a82fb06f6001432d800b0296012c18887e703f601943c78053006501961bd81fb00a6177a025c06306f6001402b804b01d20baa025c06300ae0dec4ff804305f6196c4399455001615ec03286e3009501962469221121604e2025d45500c6)))) (q (q (ReplayFast.packedGroup 6 0x8ac00a919710e60c44113822f02da008c017801b000e0014175804510e645dc09b401b800a02c401b801b13b2274c4eb8483226216ec21589df0c4e278201bc993131a264424191310b76046c3138998803717fc1b1803113f626944fe866129d219dc00d40318906153c2ff92dc805f0004035814b001613ac43983110616000c113822f002a05b40119197000e0cfc002822b05d601140068011005e075c09b8a05141e278c50c8a21133a181433084ad06c619dc3b1402f800a0004035814b001613ac43983110616000c113822f002a05b40118007067e08ac175804522ee4c02011c85301d50056003800102960cfc002800304560bac02281fb002a05ac98040158002052c19f81fb000e0014001822b05d60114035800b10e64c0411582eb045e089c188821f001a006401d85ff1eda178401e8661002a11f448f867522a2097c00dc18f021500561e285970d0e1e5c29d84bb117d001e001822f029601140058005244210648b9847d25ae2d9a001c14b008a0c44000806b001613ac1fd833f0022001400186e924421b04015918b0832011c00a800711021b7491e8231101614d425e82030102006c05f8873004a008c59885b1165d008e16a8e75211642247c98fe1211e3c8c1cb80410206120c2e3807f27fd006e000814b001a0cfc008800502d629fc3d093171c16093c7074007802a000c910800b083200040a580470dd24c4c06380c123160cfc01586c106160c440358873001a004400282230036254400384b9005e38fc011816b14fe00c449687e90c5900d666285b5197d00c6002913910c24c5a017c7bf0a1a04a2011c0010296002c98980c7018201ac439800d067e004401780bf0046001471f862d016e1fa40bf8917262e171c267402f8002052c19f8027817e009616c85c7211642248478f230b7600fa00dc0032442002c20c8001008e1ba40129312802b000c910800b083200040a580470dd24c4c062833f00561b0418884eb04c606ea001c14b06160c44000800b09d60cfc00181e70332015400a91630a721b7491e938f0a2212f200ac0030002052c1858199006a254419f81fb00d6002c27588730622006c0228005002a04da00dc00102960cfc0fd80030762011410f800d000a006c17589330bc24c0432780ab0079006e000814b067e07ec185800303320114188800b09d600148b7895108ca00e400ac0af0a95000e00d8031000600040a5800b061613aca25800f0b4e001a001c00102960cfc00a81fb006208a4111806b0616002c275801b2896189c20b83eb008a0c444398005006e000c043921d054200bc7458e27023a12ac09b81fb155629ac085930100ce25c401389d8806f00040a5833f002a07ec018806b0616002c275801b2896189c022831110e6001429d868724a6044409b9301032e26044bd89750c9e155401e4015806208a41118001029601ac185800b09d6006ca25862707d601141888873001a0cfc008800502da458c0178e3f10a600dc0e680151002152c1528173023a12ac09b8aab0216005c1ae80430e4e0da43c889b5032a269200bc005002e278a021caab29ce0d7416c8a33141e2c9c502403782960c2c188800100d6002c27588730062088c00d944b07d608a40b6802f10a61b32018c00102960c2c00584eb0036512c313841706220cfc0028031006a007c00a81cf0a9646a4299938f0736236201ac0010296001419f82eb008a00d2018c00102960c2c00584eb2896001436e833f05d60fac0228087009a1fe425e8031006b07ec02e40318002052c043862706220cfc00291a90a66186c9c780a502ee20f200dc00102960cfc002801b05d6002c211803700d621cca6d804506220fec00680d101ee08e49808aab016200c4a358717032e012c01a80d90086397c6fa8ebd1d42040c0e08e3b0256476c35b80b903d1010ea2886990d7204ac081832a806300040a5833f000a00dc1758045062200e4026803108c6458201cd3010286014a00dc00102960cfc0058423006e0114188806b10e60fec00282830036010c027861922de118402888c100710146a6d804b01ed013e000814b067e01ac00588730622108c01b801b00860a0ca6d804507f600140b480f7009603c4253404ba60208e438b8197006a01fc3de841d1cbe3af4750869f09ba040c1cb82350d11010e0028b4d001e00e6057872c803700040a5833f0016108c00d8037839e480a00dc2d10296011410f800100d621cc006833f000a4c04068801b02d628cc4f18a0f22c60e045328e3b0155006e16c80178b8e2772005c00102960cfc035800500f2002c16880170616011436984d9006e006c94f816509424ca401c9163008500e602282d100020cfc00280b10dba48bc068403780d6052c03c80170616136436980450016000419f8005045600dc01c82d101261284994919700324c0201cc14505aa50a200bc00b05a201ac0a58017061a015c5888039026a01f201cc06b0296005c1868057000a05c200bc0170036002c16888cb029601ac03e804f1621002e035814b00f2136403580050072006c005831b02bd00e601c8017802e00040a5833f00d6001409a92db27f60bac588807c801700e4465801b0072005c035814b00f200140b2807109a612a4063800b0d9500e600b806b029601e4000833f000a011436980390036) (q (ReplayFast.packedGroup 5 0xc00f8a110c4e28ba00dc0150022000c000814b001613ac006833f00d6001400c801b00ea001c4bc803d095a008c08f80270162178401d85ff117638541258e18804f00040a5833f003601d400584190d82488437481fb002a000c96d8027002d008e000814b067e000c0358019003601d400392210b9202fa00dc06b0006006403e82c9003600040a5800b09d60cfc00881fb002a000c03580190bbe25e401e84ad0cc2001403e82eb05a2003499182f1030e2544011916d143a042c5328af729d2005a011c11f061a130ca2587510e92108c3b581991f5e185c4ba819113a5006e000814b067e07ec001806b0032177c002807d005202fa00ccb1100ae21140194015800600040a5800b09d60cfc0358011002a008c0fd80190562006c017802d2806177a019c62b047900b6001800102960cfc03586c100ea0ab49ac8006803700040a5802300060064158833f03f601ac00d8ec100ea177c2e385bb0c9e53840a8401b8046000c000806b029621cc19f85c70b7600b4318825904aa39643748ff4803300040a5833f004607ec00a800300d6002c275887300220014175801b0b8e16ec016801904aa3f6a016c1fb1fc23fbc327815104ae4fec9108e5e80370bac016802f003641ac2dd86e924421b0420c908f21123c8c551908a805f25e40ee80968047171c011402d827e0b5409d8af88047008c000814b067e001401782eb002a000c035800b09d621cc0088b2f19362e7c086803702761e544858cbd1812456409340238002052c19f8005005e0bac00a8023000601ac00584eb10e6003476d8a11005a01f4588805727f60b3c08f83b10072056c019863104ae3fba01cc9171ac600e45948c0500b2321a01cc13b1736233c010402da4424fec016403380fa2c449fd82cf083600ca01bc2eb18fe326c5cf810d090604ec7f7900f04ae1ba472f402f8002052c19f8015002201ac00584eb001a29448b1802f0906171c6468c9b173e12b4964403382b6403c1298ff4805f171c63f40238be217f42ff85fb22c22c945288c7e802b00440f180030002052c00584eb067e01ac0118025002a00bc03a85de805f00140578b11005e015a00ac2d90006005400d402fa6b20b1c760894b108a0df409e917f013240e2012c0030002052c19f806b000a073c81a80f903fe01f407693590559008e16c801103c6000c000814b001613ac006833f00d6001417580071622015c08f8015003607ec313801f09fa0d8c321835d23862c5200dd06b04ae3a0200ac00b0002052c19f86e924421b0401584190049001e03e802b0065000e008806b0296000419f800d001613ac10f830b0006) (ReplayFast.packedGroup 4 0x31046508d9b02de34ca00ac8611c7e00546418cbf174a33240248c0e802b078c45d815d06ba04ec5c940138012000c000814b001613ac006833f00d600440028a0f13c628643fd86610026015c08f830d20f6189c3a78a3d0cea4dc44ce94e114d61ee41ae83650216260c485869b0fce04bc0114013802a00240028a39000201ac588814b067e004c175807500c616d4519401580d600240028a3900022c443fd800302960cfc03e8007244205ac2da89651465002600180010296003419f806b0022001400a801b001229448b18aab14ca005c16c80210216515402d862d00020054008806b0296003400d800922c62944555800514ca0cfc00b82d90042042c00e812f02620c3400180850fce008e3fc817d00d9008633c94e906ba269408c89a6803b0054000814b067e006c0048a5122c6005c16c800514ca2aac001800d00d6015c8b68af729d2042a004c01b000600040a5833f00d60014175800900ae45b418b8b1105fe01f4360802b0039002600d80150006001409880090be217f449991610fba1da2004c14b061a047c000833f002a0014058801b0022000c00584eb001a003c2e38023021619e4010885d0012259432d83b10956009c45d82e1124d009e4c7803113f5008608586791416285438d8020804700542dd85c70036))) (q (ReplayFast.packedGroup 3 0x1f4003922103c6259401a400b802e004c0028009000600040a5800b09d6003419f806b00ae047c313801529c2217450893fb170e218446883b1109e2d845e68c931aca362c0b38c38802f001400480030002052c19f806b03f600640b585df00ea001a00ac0050002052c0048a7f00d6000c02b830d0c4e047c009800b09d6003419f8011026204bc00a801f274621844688017003614e49e48acd0ff1006e00f88d110c24e8c08f861b235232ac45d401796c2507c649401580ae04bc098830d0c4e000419f8005010a458c3f387f909560e9c8bd817d002a2f346498d65091630e200ace3f023e250c3a886c9002a) (q (ReplayFast.packedGroup 1 0x44035814b067e000c0048013002e002c5888007004a294401a81e3005a177a003c00100d6002c588801700260014004800302960cfc00882eb001e) (ReplayFast.packedGroup 0 0x7f80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35634 : (runProg 6 (evenMask 217) (s35634,get4 s35634 0) p35634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s35634 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,Z7221,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R Z4853 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R u62 Z2789 62),(R Z6195 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,Z7426,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z4980,Z1075,Z1075⟩,⟨Z2041,Z5603,Z2041,Z2041⟩,⟨(R u62 Z3193 62),Z6782,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z387,(R Z4558 u106 106),(R Z7653 u95 95),Z387⟩,⟨(R u121 Z1274 121),Z5213,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2316 u47 47),Z5685,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3575,Z6906,Z3575,Z3575⟩⟩,⟨⟨Z646,(R Z4747 u76 76),Z646,Z646⟩,⟨Z1620,Z5303,Z1620,Z1620⟩,⟨(R u121 Z2551 121),(R Z5776 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3783,(R Z7058 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4094,Z7294,(R u65 Z27 65)⟩,⟨(R u20 Z877 20),(R Z4880 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 Z1862 108),Z5528,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u119 Z2855 119),Z6469,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z285,Z4408,Z7468,Z285⟩,⟨Z1108,Z4998,Z1108,Z1108⟩,⟨(R Z2077 u103 103),Z5622,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨Z444,Z4608,(R Z7769 u95 95),Z444⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨(R u62 Z2358 62),(R Z5708 u106 106),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3616,Z6934,Z3616,Z3616⟩⟩,⟨⟨Z678,(R Z4800 u76 76),Z678,Z678⟩,⟨(R u65 Z1694 65),Z5438,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5809,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3854,(R Z7086 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4212,(R Z7322 u28 28),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z4901 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u103 103),Z5556,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z2936 57),Z6732,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4458,(R Z7523 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5016 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u44 44),Z5641,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3427,Z6833,Z3427,Z3427⟩⟩,⟨⟨Z518,Z4654,Z518,Z518⟩,⟨(R (R Z1445 u76 76) u84 84),Z5254,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5732,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3690,Z6964,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z710 7),(R Z4817 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5460,Z1741,Z1741⟩,⟨(R u52 (R u20 Z2676 20) 52),Z5835,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3881,(R Z7140 u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4328,(R Z7364 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,Z4959,Z1038,Z1038⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4504,Z7583,(R u7 Z340 7)⟩,⟨Z1222,Z5040,Z1222,Z1222⟩,⟨(R u111 Z2228 111),(R Z5663 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3471,Z6885,Z3471,Z3471⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4704,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u62 Z1510 62),(R Z5274 u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 Z2493 108),(R Z5756 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3738,Z7009,Z3738,Z3738⟩⟩,⟨⟨Z775,(R Z4834 u76 76),Z775,Z775⟩,⟨Z1779,Z5486,Z1779,Z1779⟩,⟨(R Z2740 u55 55),Z5860,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨(R (R Z4012 u76 76) u106 106),Z7191,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4068,(R Z7239 u95 95),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4861 u76 76) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1830 52),Z5515,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z2803 126),Z6269,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4376,Z7436,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1081,Z4985,Z1081,Z1081⟩,⟨Z2051,(R Z5609 u106 106),Z2051,Z2051⟩,⟨Z3317,Z6786,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),(R Z4566 u106 106),Z7667,(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),Z5219,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2322 111),Z5690,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3593,Z6918,Z3593,Z3593⟩⟩,⟨⟨Z651,(R Z4771 u76 76),Z651,Z651⟩,⟨(R (R Z1632 u28 28) u64 64),Z5308,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u52 Z2563 52),(R Z5781 u106 106),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3806,Z7062,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4102,(R Z7298 u95 95),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),(R Z4885 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1877,Z5535,Z1877,Z1877⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6713,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z291,Z4422,Z7490,Z291⟩,⟨Z1118,Z5003,Z1118,Z1118⟩,⟨(R Z2081 u103 103),Z5627,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3380,Z6811,Z3380,Z3380⟩⟩,⟨⟨Z458,Z4616,(R Z7777 u95 95),Z458⟩,⟨Z1369,Z5238,Z1369,Z1369⟩,⟨(R u62 Z2365 62),(R Z5712 u106 106),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3632,Z6938,Z3632,Z3632⟩⟩,⟨⟨Z687,(R Z4804 u76 76),Z687,Z687⟩,⟨(R u65 Z1701 65),Z5443,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2652 119),Z5817,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3861,(R Z7098 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4232,Z7326,(R u65 Z65 65)⟩,⟨(R u20 Z973 20),Z4926,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1928,Z5564,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6737,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4470,(R Z7534 u95 95),(R u71 Z324 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5022,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2162 u44 44),Z5647,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3439,(R Z6842 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z538,Z4666,Z538,Z538⟩,⟨Z1464,Z5259,Z1464,Z1464⟩,⟨(R u127 (R u111 Z2446 111) 127),Z5736,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3708,(R Z6973 u95 95),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),(R Z4821 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5468 u106 106),Z1754,Z1754⟩,⟨(R u52 Z2680 52),Z5841,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨(R Z3974 u76 76),Z7158,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4338,Z7399,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,Z4964,Z1047,Z1047⟩,⟨Z1972,Z5587,Z1972,Z1972⟩,⟨(R u57 Z3032 57),Z6758,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4516 u106 106),(R Z7599 u95 95),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5045,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2274 108),(R Z5667 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨Z609,Z4722,Z609,Z609⟩,⟨Z1554,Z5282,Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R Z5761 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,Z7040,Z3758,Z3758⟩⟩,⟨⟨Z780,(R (R Z4839 u76 76) u106 106),Z780,Z780⟩,⟨Z1791,Z5492,Z1791,Z1791⟩,⟨(R u119 Z2749 119),Z5869,(R u119 Z2749 119),(R u119 Z2749 119)⟩,⟨(R Z4022 u76 76),Z7196,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R (R Z7248 u28 28) u95 95),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R Z4866 u76 76) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,Z5519,Z1845,Z1845⟩,⟨(R u126 Z2812 126),(R Z6309 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z263,Z4388,(R (R Z7444 u28 28) u95 95),Z263⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨Z2067,(R Z5613 u106 106),Z2067,Z2067⟩,⟨Z3337,Z6794,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4578 u106 106),(R Z7697 u95 95),(R u65 Z422 65)⟩,⟨(R u90 Z1328 90),Z5224,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 Z2334 111),Z5695,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3606,(R Z6922 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z655,(R Z4775 u76 76),Z655,Z655⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5424,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2592,Z5791,Z2592,Z2592⟩,⟨Z3827,Z7070,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,Z4112,Z7302,Z35⟩,⟨(R Z913 u84 84),(R Z4890 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5543 u106 106),Z1897,Z1897⟩,⟨(R u52 Z2897 52),Z6718,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z295,Z4434,Z7495,Z295⟩,⟨(R Z1126 u94 94),Z5007,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z5632,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R Z6819 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z483 90),Z4632,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5242,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u126 Z2382 126),Z5717,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z6947,Z3645,Z3645⟩⟩,⟨⟨Z696,(R Z4808 u76 76),Z696,Z696⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R u52 Z2667 52),Z5823,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3868,Z7112,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R Z7334 u95 95),(R u65 Z69 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4932,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1937,Z5569,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4482,(R Z7568 u28 28),(R u71 Z330 71)⟩,⟨Z1182,Z5029,Z1182,Z1182⟩,⟨(R Z2215 u47 47),Z5654,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3446,(R Z6850 u95 95),Z3446,Z3446⟩⟩,⟨⟨(R Z544 u76 76),Z4680,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1490,Z5264,Z1490,Z1490⟩,⟨(R (R (R Z2477 u44 44) u47 47) u64 64),Z5741,(R (R (R Z2477 u44 44) u47 47) u64 64),(R (R (R Z2477 u44 44) u47 47) u64 64)⟩,⟨Z3715,(R Z6983 u95 95),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),(R Z4826 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,Z5474,Z1761,Z1761⟩,⟨(R u52 (R u20 Z2684 20) 52),Z5847,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,⟨(R Z3992 u76 76),Z7176,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4346,Z7412,Z163⟩,⟨Z1056,(R Z4969 u106 106),Z1056,Z1056⟩,⟨Z1976,Z5593,Z1976,Z1976⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6767,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4532,Z7618,(R u71 Z364 71)⟩,⟨(R Z1233 u84 84),Z5051,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z5674,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z4738 u76 76),Z625,Z625⟩,⟨Z1559,Z5292,Z1559,Z1559⟩,⟨(R u121 Z2535 121),(R Z5766 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,(R Z7044 u95 95),Z3762,Z3762⟩⟩,⟨⟨Z799,(R Z4843 u76 76),Z799,Z799⟩,⟨(R Z1813 u103 103),Z5497,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2772,Z5979,Z2772,Z2772⟩,⟨(R Z4030 u76 76),(R Z7206 u95 95),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,Z7266,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4873 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1853 108),Z5524,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2818 126),Z6407,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z268,Z4396,(R Z7456 u95 95),Z268⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨Z2072,Z5618,Z2072,Z2072⟩,⟨Z3352,Z6799,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),Z4590,(R Z7741 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5229,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2348,Z5700,Z2348,Z2348⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨Z664,(R Z4779 u76 76),Z664,Z664⟩,⟨(R u1 Z1669 1),Z5432,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5802,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3835,Z7074,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4200,(R Z7311 u95 95),(R u1 Z39 1)⟩,⟨Z943,(R Z4895 u76 76),Z943,Z943⟩,⟨(R Z1919 u103 103),(R Z5548 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2920,Z6723,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z304 7),Z4446,(R Z7503 u95 95),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5012 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z6829 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z500,Z4642,Z500,Z500⟩,⟨(R u90 Z1421 90),(R Z5248 u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2394 126),Z5726,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3670,Z6959,Z3670,Z3670⟩⟩,⟨⟨(R Z703 u94 94),(R Z4813 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R Z5454 u106 106),Z1726,Z1726⟩,⟨(R u52 Z2672 52),Z5829,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3876,Z7123,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z88,Z4320,Z7347,Z88⟩,⟨(R u52 (R u20 Z989 20) 52),Z4953,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1955,Z5574,Z1955,Z1955⟩,⟨(R u121 Z2963 121),Z6750,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4491,(R Z7579 u95 95),(R u7 Z336 7)⟩,⟨(R u20 Z1200 20),Z5036,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z5658,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3454,Z6863,Z3454,Z3454⟩⟩,⟨⟨Z551,Z4688,Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5270 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u111 Z2484 111),Z5747,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3722,(R Z6995 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z768,(R Z4830 u76 76),Z768,Z768⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨Z2725,Z5854,Z2725,Z2725⟩,⟨(R Z4002 u76 76),Z7183,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4354,Z7417,(R (R Z191 u76 76) u84 84)⟩,⟨Z1070,Z4974,Z1070,Z1070⟩,⟨Z2030,(R Z5598 u106 106),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6773,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4546,Z7637,(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5681,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3531,Z6901,Z3531,Z3531⟩⟩,⟨⟨Z631,(R Z4742 u76 76),Z631,Z631⟩,⟨(R Z1579 u63 63),Z5298,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),(R Z5771 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3776,Z7054,Z3776,Z3776⟩⟩,⟨⟨(R Z806 u76 76),(R Z4847 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1817 u103 103),Z5503,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2781 62),Z6001,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4038 u76 76),Z7216,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,Z7222,(R u1 Z5 1)⟩,⟨Z811,(R Z4855 u76 76),Z811,Z811⟩,⟨(R u52 Z1824 52),(R Z5511 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u62 Z2790 62),Z6209,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,Z7428,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4981 u106 106),Z1076,Z1076⟩,⟨Z2044,Z5605,Z2044,Z2044⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6783 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4560 u106 106),(R Z7654 u95 95),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u47 47),Z5687,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3579,Z6909,Z3579,Z3579⟩⟩,⟨⟨Z647,(R Z4748 u76 76),Z647,Z647⟩,⟨(R (R Z1628 u28 28) u64 64),Z5304,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2556,(R Z5777 u106 106),Z2556,Z2556⟩,⟨Z3801,(R Z7059 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4096,Z7295,(R u65 Z28 65)⟩,⟨(R u90 Z895 90),(R Z4881 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1867 u116 116),Z5529,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z6493 u28 28),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z287,Z4412,Z7469,Z287⟩,⟨Z1109,Z4999,Z1109,Z1109⟩,⟨(R Z2078 u103 103),Z5623,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z447,Z4610,(R Z7770 u95 95),Z447⟩,⟨(R Z1363 u28 28),Z5235,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),(R Z5709 u106 106),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3618,Z6935,Z3618,Z3618⟩⟩,⟨⟨Z679,(R Z4801 u76 76),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5439,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5811,Z2613,Z2613⟩,⟨Z3858,Z7089,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u106 106),(R Z7323 u95 95),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z4923,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6733,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4460,(R Z7531 u95 95),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5018 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),Z5643,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3428,(R (R Z6839 u28 28) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z519,Z4660,Z519,Z519⟩,⟨Z1447,Z5255,Z1447,Z1447⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5733,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3691,Z6965,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z713 7),(R Z4818 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z5462,Z1744,Z1744⟩,⟨(R u52 Z2677 52),Z5838,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3898,Z7146,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4330 u106 106),(R Z7365 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z4960,Z1041,Z1041⟩,⟨Z1966,Z5581,Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R Z6755 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4506,(R Z7590 u28 28),(R u7 Z341 7)⟩,⟨Z1223,Z5042,Z1223,Z1223⟩,⟨Z2230,(R Z5664 u106 106),Z2230,Z2230⟩,⟨Z3472,Z6886,Z3472,Z3472⟩⟩,⟨⟨Z599,Z4712,Z599,Z599⟩,⟨(R u62 Z1515 62),(R Z5275 u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2495,(R Z5757 u106 106),Z2495,Z2495⟩,⟨Z3739,Z7022,Z3739,Z3739⟩⟩,⟨⟨Z777,(R Z4835 u76 76),Z777,Z777⟩,⟨Z1782,Z5488,Z1782,Z1782⟩,⟨(R Z2741 u55 55),Z5863,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨(R Z4014 u76 76),(R Z7192 u28 28),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4070,Z7241,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z4862 u76 76) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5516,Z1831,Z1831⟩,⟨(R u126 Z2806 126),Z6299,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4378,Z7437,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨Z2052,(R Z5610 u106 106),Z2052,Z2052⟩,⟨Z3319,Z6787,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4568 u106 106),Z7673,(R u65 Z415 65)⟩,⟨(R u90 Z1316 90),Z5220,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2323 111),Z5691,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3594,Z6919,Z3594,Z3594⟩⟩,⟨⟨Z652,(R Z4772 u76 76),Z652,Z652⟩,⟨Z1649,Z5310,Z1649,Z1649⟩,⟨(R u52 Z2572 52),(R Z5783 u106 106),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3808,Z7063,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4104,Z7299,(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R Z4886 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1879,Z5536,Z1879,Z1879⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6714,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z292,Z4428,(R Z7491 u28 28),Z292⟩,⟨Z1121,Z5004,Z1121,Z1121⟩,⟨Z2083,Z5628,Z2083,Z2083⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩,⟨⟨(R Z461 u26 26),Z4624,(R Z7782 u95 95),(R Z461 u26 26)⟩,⟨Z1375,Z5239,Z1375,Z1375⟩,⟨(R u62 Z2367 62),(R Z5713 u106 106),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3633,Z6939,Z3633,Z3633⟩⟩,⟨⟨Z689,(R Z4805 u76 76),Z689,Z689⟩,⟨(R u65 Z1703 65),Z5446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z5818,Z2655,Z2655⟩,⟨Z3863,Z7100,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4236,Z7327,(R u65 Z66 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4927 u106 106),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1930,Z5566,Z1930,Z1930⟩,⟨(R u57 Z2942 57),(R Z6738 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4472,Z7539,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5023,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z5648,Z2189,Z2189⟩,⟨Z3441,(R Z6843 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z540 u76 76),Z4668,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1469,Z5261,Z1469,Z1469⟩,⟨(R u111 (R Z2449 u103 103) 111),Z5738,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3710,Z6974,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R Z4822 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z5469 u106 106),Z1757,Z1757⟩,⟨(R u52 (R u20 Z2681 20) 52),Z5843,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨(R Z3976 u76 76),Z7173,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4340,Z7400,Z141⟩,⟨Z1049,Z4966,Z1049,Z1049⟩,⟨Z1973,(R Z5588 u106 106),Z1973,Z1973⟩,⟨(R u57 Z3033 57),Z6759,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4524,Z7605,(R u71 Z361 71)⟩,⟨(R Z1230 u84 84),Z5047,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2276 108),(R Z5668 u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨Z620,Z4724,Z620,Z620⟩,⟨Z1555,Z5283,Z1555,Z1555⟩,⟨(R u57 Z2512 57),(R Z5762 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,Z7041,Z3759,Z3759⟩⟩,⟨⟨Z787,(R Z4840 u76 76),Z787,Z787⟩,⟨Z1794,Z5494,Z1794,Z1794⟩,⟨(R u119 Z2758 119),Z5961,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨(R Z4024 u76 76),Z7202,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R Z7251 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4869 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1846 108),Z5521,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2813 126),Z6357,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z265,Z4392,(R Z7447 u28 28),Z265⟩,⟨Z1093,Z4991,Z1093,Z1093⟩,⟨Z2068,(R Z5614 u106 106),Z2068,Z2068⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4580 u106 106),(R Z7699 u95 95),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5225 u106 106),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u111 Z2336 111),Z5696,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3608,(R Z6923 u95 95),Z3608,Z3608⟩⟩,⟨⟨Z657,(R Z4776 u76 76),Z657,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),Z5428,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2593,Z5792,Z2593,Z2593⟩,⟨Z3829,Z7071,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,Z7307,(R u1 Z36 1)⟩,⟨Z917,(R Z4891 u76 76),Z917,Z917⟩,⟨Z1903,(R Z5544 u106 106),Z1903,Z1903⟩,⟨(R (R Z2902 u55 55) u64 64),Z6719,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨Z296,Z4440,Z7496,Z296⟩,⟨(R Z1127 u94 94),Z5008,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),Z5633,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,(R Z6820 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4636,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1391 u123 123),Z5244,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2384 126),Z5722,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z6948,Z3647,Z3647⟩⟩,⟨⟨(R Z699 u94 94),(R Z4809 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1717,Z5450,Z1717,Z1717⟩,⟨(R u52 Z2668 52),Z5824,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3873,(R Z7119 u95 95),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4314,Z7337,(R u65 Z70 65)⟩,⟨(R u20 Z982 20),Z4933,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1949,Z5570,Z1949,Z1949⟩,⟨(R u57 Z2948 57),Z6743,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4486,(R Z7569 u95 95),(R (R u71 Z333 71) u103 103)⟩,⟨(R u20 Z1193 20),Z5030,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z5655,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3447,Z6856,Z3447,Z3447⟩⟩,⟨⟨Z545,Z4682,Z545,Z545⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5265,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5743,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3716,Z6984,Z3716,Z3716⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4827 u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1762 u106 106),Z5475,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z5848,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,⟨(R Z3994 u76 76),Z7177,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4348,(R Z7413 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1058,Z4971,Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z5594,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z6769 u28 28),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4534,(R Z7633 u28 28),(R u71 Z365 71)⟩,⟨(R Z1234 u84 84),Z5052,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5675,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3527,Z6894,Z3527,Z3527⟩⟩,⟨⟨Z626,(R Z4739 u76 76),Z626,Z626⟩,⟨Z1574,Z5294,Z1574,Z1574⟩,⟨(R u121 Z2538 121),(R Z5768 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3763,Z7047,Z3763,Z3763⟩⟩,⟨⟨Z800,(R Z4844 u76 76),Z800,Z800⟩,⟨(R Z1814 u103 103),Z5499,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2774 62),Z5985,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R Z4032 u76 76),Z7209,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4088,Z7267,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4874 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1855 108),Z5525,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2821,Z6449,Z2821,Z2821⟩⟩,⟨⟨Z269,Z4398,Z7461,Z269⟩,⟨Z1102,Z4995,Z1102,Z1102⟩,⟨Z2073,Z5619,Z2073,Z2073⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),Z4594,(R Z7742 u28 28),(R u65 Z431 65)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R u62 Z2351 62),Z5702,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3613,Z6927,Z3613,Z3613⟩⟩,⟨⟨Z675,(R Z4780 u76 76),Z675,Z675⟩,⟨(R u1 Z1672 1),(R Z5433 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5804,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3837,Z7075,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,Z7314,(R u1 Z40 1)⟩,⟨Z958,(R Z4896 u76 76),Z958,Z958⟩,⟨(R Z1920 u103 103),(R Z5549 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6724,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4448,Z7506,(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5013 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,(R Z6830 u95 95),Z3415,Z3415⟩⟩,⟨⟨Z503,Z4644,Z503,Z503⟩,⟨(R u90 Z1424 90),Z5250,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2396 u106 106),Z5728,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3675,Z6960,Z3675,Z3675⟩⟩,⟨⟨(R Z704 u94 94),(R Z4814 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5457,Z1729,Z1729⟩,⟨(R u52 (R u20 Z2673 20) 52),Z5830,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z3877,(R Z7131 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4322,(R Z7354 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨Z1961,Z5575,Z1961,Z1961⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6751,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4492,Z7580,(R u7 Z337 7)⟩,⟨Z1210,Z5037,Z1210,Z1210⟩,⟨(R u111 (R u108 Z2222 108) 111),Z5659,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3458,Z6864,Z3458,Z3458⟩⟩,⟨⟨Z557,Z4696,Z557,Z557⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5271 u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z5748,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,⟨Z3733,(R Z6996 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z770,(R Z4831 u76 76),Z770,Z770⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨Z2726,Z5855,Z2726,Z2726⟩,⟨(R Z4006 u76 76),Z7188,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4356,Z7418,(R (R Z192 u76 76) u84 84)⟩,⟨Z1072,Z4976,Z1072,Z1072⟩,⟨Z2031,Z5600,Z2031,Z2031⟩,⟨(R u62 Z3182 62),Z6779,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4548,(R Z7646 u28 28),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5210,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2295,Z5682,Z2295,Z2295⟩,⟨Z3534,Z6903,Z3534,Z3534⟩⟩,⟨⟨Z632,(R Z4743 u76 76),Z632,Z632⟩,⟨Z1606,Z5299,Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z5772 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3778,Z7055,Z3778,Z3778⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4849 u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,Z5504,Z1818,Z1818⟩,⟨(R u62 Z2783 62),Z6005,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z4040 u76 76),(R Z7217 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,Z7227,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4856 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨(R u62 Z2792 62),Z6245,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4372,Z7429,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z4982,Z1077,Z1077⟩,⟨Z2046,Z5606,Z2046,Z2046⟩,⟨(R u126 Z3207 126),(R Z6784 u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4562 u106 106),(R Z7655 u95 95),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u47 47),Z5688,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3589,Z6911,Z3589,Z3589⟩⟩,⟨⟨Z649,(R Z4749 u76 76),Z649,Z649⟩,⟨(R (R Z1629 u28 28) u64 64),Z5305,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2560,(R Z5779 u106 106),Z2560,Z2560⟩,⟨Z3803,Z7060,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4098,Z7296,(R u65 Z29 65)⟩,⟨Z897,(R Z4883 u76 76),Z897,Z897⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z6497 u95 95),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z288,Z4414,Z7474,Z288⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨(R Z2079 u103 103),Z5625,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3376,(R Z6809 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z453,Z4612,(R Z7771 u95 95),Z453⟩,⟨(R Z1364 u28 28),Z5236,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),(R Z5710 u106 106),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3619,(R Z6936 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z683,(R Z4802 u76 76),Z683,Z683⟩,⟨(R u65 Z1698 65),Z5440,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2623 52),Z5812,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3859,Z7095,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,Z7324,(R u65 Z63 65)⟩,⟨Z969,Z4924,Z969,Z969⟩,⟨Z1925,Z5559,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6735,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R Z7532 u95 95),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5019 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u44 44),Z5644,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3430,(R Z6840 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z531,Z4662,Z531,Z531⟩,⟨Z1455,Z5256,Z1455,Z1455⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5734,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3696,Z6971,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),(R Z4819 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5466 u106 106),Z1750,Z1750⟩,⟨(R u52 Z2678 52),Z5839,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3899,Z7147,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4332 u106 106),Z7383,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z4962,Z1044,Z1044⟩,⟨Z1968,Z5582,Z1968,Z1968⟩,⟨(R u57 Z3021 57),Z6756,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4508,(R Z7591 u28 28),(R u7 Z342 7)⟩,⟨Z1224,Z5043,Z1224,Z1224⟩,⟨(R u111 Z2233 111),(R Z5665 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨Z602,Z4714,Z602,Z602⟩,⟨(R u62 Z1516 62),Z5280,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 Z2498 108),(R Z5758 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3741,Z7037,Z3741,Z3741⟩⟩,⟨⟨Z778,(R Z4836 u76 76),Z778,Z778⟩,⟨Z1787,Z5489,Z1787,Z1787⟩,⟨(R Z2743 u55 55),Z5864,(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨(R Z4018 u76 76),(R Z7193 u95 95),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4072,Z7242,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4864 u76 76) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1834 52),Z5517,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2807 126),Z6305,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4380,Z7438,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,Z4987,Z1084,Z1084⟩,⟨Z2053,(R Z5611 u106 106),Z2053,Z2053⟩,⟨Z3321,Z6788,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),(R Z4570 u106 106),(R (R Z7688 u28 28) u95 95),(R u65 Z418 65)⟩,⟨(R u90 Z1317 90),Z5222,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u111 Z2325 111),Z5693,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3595,Z6920,Z3595,Z3595⟩⟩,⟨⟨Z653,(R Z4773 u76 76),Z653,Z653⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5418,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u52 Z2576 52),(R Z5784 u106 106),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3809,Z7068,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4106,Z7300,(R u65 Z33 65)⟩,⟨Z909,(R Z4887 u76 76),Z909,Z909⟩,⟨Z1893,Z5537,Z1893,Z1893⟩,⟨(R u119 (R Z2874 u103 103) 119),Z6715,(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩⟩,⟨⟨Z293,(R Z4430 u106 106),(R Z7492 u95 95),Z293⟩,⟨(R Z1123 u94 94),Z5005,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z5629,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩,⟨⟨(R Z466 u26 26),Z4628,Z7798,(R Z466 u26 26)⟩,⟨Z1381,Z5240,Z1381,Z1381⟩,⟨(R u62 Z2368 62),(R Z5714 u106 106),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3642,Z6940,Z3642,Z3642⟩⟩,⟨⟨Z691,(R Z4806 u76 76),Z691,Z691⟩,⟨(R u65 Z1704 65),Z5447,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2658 119),Z5819,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3864,Z7101,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4240,Z7332,(R u65 Z67 65)⟩,⟨(R u20 Z976 20),Z4930,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,Z5567,Z1931,Z1931⟩,⟨(R u57 Z2943 57),Z6740,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4474 u106 106),Z7541,(R u71 Z327 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5026,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5650,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3443,(R Z6848 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R Z541 u76 76),Z4674,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1470,Z5262,Z1470,Z1470⟩,⟨Z2454,Z5739,Z2454,Z2454⟩,⟨Z3712,Z6976,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z736 71),(R Z4823 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u106 106),(R Z5470 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u52 (R u20 Z2682 20) 52),Z5844,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨(R Z3982 u76 76),Z7174,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4342,Z7405,(R u20 Z158 20)⟩,⟨Z1051,Z4967,Z1051,Z1051⟩,⟨Z1974,Z5590,Z1974,Z1974⟩,⟨(R u57 Z3034 57),Z6764,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4528,Z7607,(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),Z5048,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2285 108),(R Z5669 u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z4734 u76 76),Z621,Z621⟩,⟨Z1556,Z5286,Z1556,Z1556⟩,⟨(R u57 Z2518 57),(R Z5764 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3760,Z7042,Z3760,Z3760⟩⟩,⟨⟨Z788,(R Z4841 u76 76),Z788,Z788⟩,⟨Z1799,Z5495,Z1799,Z1799⟩,⟨(R u119 Z2761 119),Z5963,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R Z4026 u76 76),Z7203,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u106 106),(R Z7257 u95 95),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4870 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z5522 u106 106),Z1848,Z1848⟩,⟨(R u126 Z2815 126),Z6359,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z266,Z4393,(R Z7453 u95 95),Z266⟩,⟨Z1098,(R Z4992 u106 106),Z1098,Z1098⟩,⟨Z2070,(R Z5615 u106 106),Z2070,Z2070⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R Z4582 u106 106),Z7712,(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5226,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2339,Z5698,Z2339,Z2339⟩,⟨Z3609,Z6924,Z3609,Z3609⟩⟩,⟨⟨Z658,(R Z4777 u76 76),Z658,Z658⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨Z2596,Z5793,Z2596,Z2596⟩,⟨Z3830,(R Z7072 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,Z7308,(R u1 Z37 1)⟩,⟨(R u20 Z919 20),(R Z4892 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1905,(R Z5545 u106 106),Z1905,Z1905⟩,⟨(R u119 Z2908 119),Z6720,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z297,Z4442,Z7501,Z297⟩,⟨(R Z1128 u94 94),Z5009,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),Z5634,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,Z6822,Z3390,Z3390⟩⟩,⟨⟨Z493,Z4638,Z493,Z493⟩,⟨(R (R Z1392 u95 95) u123 123),Z5245,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u126 Z2388 126),Z5723,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,(R Z6950 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R Z701 u94 94),(R Z4810 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,Z5451,Z1723,Z1723⟩,⟨(R u52 (R u20 Z2670 20) 52),Z5825,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3874,Z7120,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4316,Z7338,(R u65 Z71 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4934,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1950,Z5572,Z1950,Z1950⟩,⟨(R u121 Z2961 121),Z6748,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4489,Z7572,Z334⟩,⟨(R u20 Z1195 20),Z5031,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u108 Z2217 108),Z5656,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3449,Z6857,Z3449,Z3449⟩⟩,⟨⟨Z547,Z4684,Z547,Z547⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5266,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5744,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3718,Z6986,Z3718,Z3718⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4828 u76 76) u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1763 u106 106),Z5476,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z5850,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨(R Z3996 u76 76),(R Z7179 u95 95),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4350,(R Z7414 u95 95),(R Z189 u76 76)⟩,⟨Z1064,Z4972,Z1064,Z1064⟩,⟨(R u7 Z1984 7),Z5595,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6770 u95 95),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4538,(R Z7634 u95 95),(R u71 Z366 71)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z5677,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨Z3528,Z6895,Z3528,Z3528⟩⟩,⟨⟨Z628,(R Z4740 u76 76),Z628,Z628⟩,⟨(R Z1577 u63 63),Z5295,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2541 121),(R Z5769 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,Z7048,Z3764,Z3764⟩⟩,⟨⟨Z804,(R Z4845 u76 76),Z804,Z804⟩,⟨Z1815,Z5500,Z1815,Z1815⟩,⟨(R u62 Z2777 62),Z5987,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4034 u76 76),Z7210,(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,Z7278,(R u65 Z25 65)⟩,⟨Z859,(R Z4877 u76 76),Z859,Z859⟩,⟨Z1857,Z5526,Z1857,Z1857⟩,⟨(R u119 Z2852 119),(R Z6453 u28 28),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z270,Z4400,Z7462,Z270⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨Z2074,Z5620,Z2074,Z2074⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩,⟨⟨Z436,Z4602,(R Z7743 u28 28),Z436⟩,⟨Z1352,Z5231,Z1352,Z1352⟩,⟨(R u62 Z2354 62),Z5703,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3614,Z6932,Z3614,Z3614⟩⟩,⟨⟨Z676,(R Z4781 u76 76),Z676,Z676⟩,⟨(R u65 Z1689 65),Z5436,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5805,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3840,Z7076,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,Z7320,(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z4898 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1921 u103 103),Z5552,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u57 Z2933 57),Z6725,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4450,(R Z7513 u95 95),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5014 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u106 106),Z5639,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3422,Z6831,Z3422,Z3422⟩⟩,⟨⟨Z514,Z4650,Z514,Z514⟩,⟨Z1427,Z5252,Z1427,Z1427⟩,⟨(R u127 (R u111 Z2430 111) 127),Z5729,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3677,(R Z6961 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z705,(R Z4815 u76 76),Z705,Z705⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u52 Z2674 52),Z5832,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3878,(R Z7137 u95 95),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4324,(R Z7356 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1030,Z4955,Z1030,Z1030⟩,⟨Z1962,Z5577,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6752,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4496,Z7581,(R u7 Z338 7)⟩,⟨Z1212,Z5038,Z1212,Z1212⟩,⟨(R u108 Z2224 108),Z5660,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3469,Z6869,Z3469,Z3469⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4700,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 Z1504 62),(R Z5272 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u111 (R u108 Z2487 108) 111),Z5750,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩,⟨Z3735,(R Z7001 u95 95),Z3735,Z3735⟩⟩,⟨⟨Z771,(R Z4832 u76 76),Z771,Z771⟩,⟨Z1773,Z5482,Z1773,Z1773⟩,⟨Z2729,Z5857,Z2729,Z2729⟩,⟨(R Z4008 u76 76),Z7189,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4358,Z7423,Z194⟩,⟨Z1073,Z4977,Z1073,Z1073⟩,⟨Z2032,Z5601,Z2032,Z2032⟩,⟨(R u62 Z3183 62),Z6780,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4554 u106 106),(R Z7647 u28 28),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5211,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2304,Z5683,Z2304,Z2304⟩,⟨Z3572,Z6904,Z3572,Z3572⟩⟩,⟨⟨Z635,(R Z4745 u76 76),Z635,Z635⟩,⟨Z1609,Z5300,Z1609,Z1609⟩,⟨(R u121 Z2548 121),(R Z5774 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3780,Z7056,Z3780,Z3780⟩⟩,⟨⟨Z808,(R Z4851 u76 76),Z808,Z808⟩,⟨Z1819,Z5506,Z1819,Z1819⟩,⟨(R u62 Z2786 62),Z6007,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z4042 u76 76),(R Z7218 u95 95),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4066,Z7232,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4857 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1828 52),Z5514,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2800 126),Z6265,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4374,(R Z7435 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨Z2047,(R Z5608 u106 106),Z2047,Z2047⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6785,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4564 u106 106),Z7661,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5218,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,Z5689,Z2320,Z2320⟩,⟨Z3591,Z6912,Z3591,Z3591⟩⟩,⟨⟨Z650,(R Z4770 u76 76),Z650,Z650⟩,⟨(R (R Z1631 u28 28) u64 64),Z5307,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2561 52),(R Z5780 u106 106),(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3805,Z7061,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4100,(R Z7297 u28 28),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z4884 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1874,(R Z5532 u106 106),Z1874,Z1874⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z6577 u95 95),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z289,Z4416,Z7489,Z289⟩,⟨Z1115,(R Z5002 u106 106),Z1115,Z1115⟩,⟨(R Z2080 u103 103),Z5626,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3378,Z6810,Z3378,Z3378⟩⟩,⟨⟨Z455,Z4614,(R Z7776 u95 95),Z455⟩,⟨(R Z1365 u28 28),(R Z5237 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),(R Z5711 u106 106),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3620,(R Z6937 u95 95),Z3620,Z3620⟩⟩,⟨⟨Z685,(R (R Z4803 u76 76) u106 106),Z685,Z685⟩,⟨(R u65 Z1700 65),Z5441,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2651 119),Z5814,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3860,Z7096,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4228,Z7325,(R u65 Z64 65)⟩,⟨(R u20 Z971 20),Z4925,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1927,Z5562,Z1927,Z1927⟩,⟨(R u57 Z2940 57),Z6736,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4464,(R Z7533 u95 95),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5021,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z5645,Z2161,Z2161⟩,⟨Z3437,(R Z6841 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z535,Z4664,Z535,Z535⟩,⟨Z1461,(R Z5258 u106 106),Z1461,Z1461⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5735,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3707,(R Z6972 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),(R Z4820 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R Z5467 u106 106),Z1751,Z1751⟩,⟨(R u52 (R u20 Z2679 20) 52),Z5840,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,⟨Z3966,Z7153,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4334,Z7398,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z4963,Z1046,Z1046⟩,⟨Z1971,Z5584,Z1971,Z1971⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4514 u106 106),(R Z7598 u95 95),(R u7 Z343 7)⟩,⟨Z1228,Z5044,Z1228,Z1228⟩,⟨(R u108 Z2273 108),(R Z5666 u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨Z605,Z4716,Z605,Z605⟩,⟨(R u62 Z1520 62),Z5281,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2507,(R Z5759 u106 106),Z2507,Z2507⟩,⟨Z3756,Z7038,Z3756,Z3756⟩⟩,⟨⟨Z779,(R Z4838 u76 76),Z779,Z779⟩,⟨Z1788,Z5491,Z1788,Z1788⟩,⟨Z2744,Z5866,Z2744,Z2744⟩,⟨(R Z4020 u76 76),Z7194,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4074,Z7243,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z4865 u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1837 52),Z5518,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2809 126),Z6307,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,(R Z4384 u106 106),Z7439,Z247⟩,⟨Z1086,Z4988,Z1086,Z1086⟩,⟨Z2055,(R Z5612 u106 106),Z2055,Z2055⟩,⟨Z3335,Z6793,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R Z4576 u106 106),(R Z7691 u28 28),(R u65 Z421 65)⟩,⟨(R u90 Z1322 90),Z5223,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u111 Z2332 111),Z5694,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3596,Z6921,Z3596,Z3596⟩⟩,⟨⟨Z654,(R (R Z4774 u76 76) u106 106),Z654,Z654⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5419,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2585,(R Z5786 u106 106),Z2585,Z2585⟩,⟨Z3823,Z7069,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4108,Z7301,(R u65 Z34 65)⟩,⟨(R u90 Z910 90),(R Z4889 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,Z5540,Z1894,Z1894⟩,⟨Z2878,Z6716,Z2878,Z2878⟩⟩,⟨⟨Z294,(R Z4432 u106 106),Z7494,Z294⟩,⟨(R Z1124 u94 94),Z5006,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z6818,Z3385,Z3385⟩⟩,⟨⟨(R u90 Z472 90),Z4630,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5241,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u126 Z2377 126),(R Z5715 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3644,Z6941,Z3644,Z3644⟩⟩,⟨⟨Z693,(R Z4807 u76 76),Z693,Z693⟩,⟨Z1706,Z5448,Z1706,Z1706⟩,⟨(R (R Z2663 u116 116) u123 123),Z5821,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3866,Z7107,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,(R Z7333 u28 28),(R u65 Z68 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4931,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1936,Z5568,Z1936,Z1936⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4478,Z7567,(R u71 Z328 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5027,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5653 u106 106),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3445,(R Z6849 u95 95),Z3445,Z3445⟩⟩,⟨⟨(R Z543 u76 76),Z4676,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1472,Z5263,Z1472,Z1472⟩,⟨(R (R (R Z2475 u44 44) u47 47) u64 64),Z5740,(R (R (R Z2475 u44 44) u47 47) u64 64),(R (R (R Z2475 u44 44) u47 47) u64 64)⟩,⟨Z3713,(R Z6982 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4824 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1760 u106 106),(R Z5471 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2683 52),Z5845,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨(R Z3990 u76 76),Z7175,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4344,Z7411,(R u20 Z161 20)⟩,⟨Z1054,Z4968,Z1054,Z1054⟩,⟨Z1975,Z5592,Z1975,Z1975⟩,⟨Z3071,Z6766,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4530,Z7613,(R u71 Z363 71)⟩,⟨Z1232,Z5049,Z1232,Z1232⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5670 u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3522,(R Z6892 u95 95),Z3522,Z3522⟩⟩,⟨⟨Z623,(R Z4737 u76 76),Z623,Z623⟩,⟨Z1558,Z5290,Z1558,Z1558⟩,⟨(R u57 Z2522 57),(R Z5765 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3761,(R Z7043 u28 28),Z3761,Z3761⟩⟩,⟨⟨Z798,(R Z4842 u76 76),Z798,Z798⟩,⟨Z1805,Z5496,Z1805,Z1805⟩,⟨(R Z2770 u125 125),Z5977,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R Z4028 u76 76),Z7204,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4084 u106 106),(R Z7259 u95 95),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4872 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1849 108),Z5523,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2816 126),Z6405,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z267,Z4395,(R Z7455 u95 95),Z267⟩,⟨Z1100,Z4993,Z1100,Z1100⟩,⟨Z2071,Z5617,Z2071,Z2071⟩,⟨Z3351,(R Z6797 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z4584 u106 106),(R (R Z7735 u28 28) u95 95),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5228,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2346 u125 125),Z5699,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨Z663,(R Z4778 u76 76),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z5794,Z2605,Z2605⟩,⟨Z3833,(R Z7073 u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,Z7309,(R u1 Z38 1)⟩,⟨(R u20 Z926 20),(R Z4894 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1914,(R Z5546 u106 106),Z1914,Z1914⟩,⟨(R u119 Z2914 119),(R Z6722 u95 95),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z298,Z4444,(R Z7502 u28 28),Z298⟩,⟨Z1129,Z5010,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5635,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,Z6823,Z3412,Z3412⟩⟩,⟨⟨Z494,Z4640,Z494,Z494⟩,⟨(R (R Z1393 u95 95) u123 123),Z5247,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u126 Z2390 126),Z5725,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,Z6953,Z3663,Z3663⟩⟩,⟨⟨(R Z702 u94 94),(R Z4811 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z5452,Z1724,Z1724⟩,⟨(R u52 Z2671 52),Z5826,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3875,Z7122,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,Z4318,(R Z7344 u95 95),Z87⟩,⟨(R u52 (R u20 Z986 20) 52),Z4935,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1951,Z5573,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z6749,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4490,(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨(R u108 Z2219 108),Z5657,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3451,Z6858,Z3451,Z3451⟩⟩,⟨⟨Z548,Z4686,Z548,Z548⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5268 u106 106),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u111 (R u108 Z2481 108) 111),Z5745,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩,⟨Z3719,(R Z6993 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z758,(R Z4829 u76 76),Z758,Z758⟩,⟨(R Z1764 u106 106),Z5477,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2719,Z5853,Z2719,Z2719⟩,⟨(R Z3998 u76 76),Z7182,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4352,Z7416,(R Z190 u84 84)⟩,⟨Z1067,Z4973,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5596,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6772,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4540,Z7636,(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5680,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3530,Z6896,Z3530,Z3530⟩⟩,⟨⟨Z629,(R (R Z4741 u76 76) u106 106),Z629,Z629⟩,⟨(R Z1578 u63 63),Z5296,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2542 121),(R Z5770 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,Z7053,Z3775,Z3775⟩⟩,⟨⟨(R Z805 u76 76),(R Z4846 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1816 u103 103),Z5501,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u62 Z2780 62),(R Z5995 u95 95),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4036 u76 76),Z7215,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,Z7293,(R u65 Z26 65)⟩,⟨Z864,(R Z4879 u76 76),Z864,Z864⟩,⟨(R u108 Z1859 108),Z5527,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z6457 u95 95),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z271,Z4404,Z7463,Z271⟩,⟨Z1106,Z4997,Z1106,Z1106⟩,⟨Z2075,Z5621,Z2075,Z2075⟩,⟨Z3372,Z6806,Z3372,Z3372⟩⟩,⟨⟨Z440,Z4604,(R Z7754 u28 28),Z440⟩,⟨Z1355,Z5232,Z1355,Z1355⟩,⟨(R u62 Z2356 62),Z5705,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3615,Z6933,Z3615,Z3615⟩⟩,⟨⟨Z677,(R Z4782 u76 76),Z677,Z677⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),Z5808,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3841,Z7077,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4210,Z7321,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z4899 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z5555,Z1922,Z1922⟩,⟨(R u57 Z2935 57),Z6726,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4452,Z7516,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5015 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5640,Z2145,Z2145⟩,⟨Z3425,Z6832,Z3425,Z3425⟩⟩,⟨⟨Z515,Z4652,Z515,Z515⟩,⟨(R u90 Z1433 90),Z5253,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u111 Z2431 111),Z5730,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3689,(R Z6962 u95 95),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4816 u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,Z5459,Z1739,Z1739⟩,⟨(R u52 (R u20 Z2675 20) 52),Z5833,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3879,(R Z7139 u95 95),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4326,(R Z7357 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4956 u106 106),Z1032,Z1032⟩,⟨Z1963,Z5578,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6753,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4502,Z7582,(R u7 Z339 7)⟩,⟨Z1217,Z5039,Z1217,Z1217⟩,⟨(R u111 Z2226 111),Z5661,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3470,Z6884,Z3470,Z3470⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4702,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u62 Z1509 62),(R Z5273 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2491 108),(R Z5754 u106 106),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3737,(R Z7003 u95 95),Z3737,Z3737⟩⟩,⟨⟨Z774,(R Z4833 u76 76),Z774,Z774⟩,⟨Z1777,Z5484,Z1777,Z1777⟩,⟨Z2738,Z5858,Z2738,Z2738⟩,⟨(R (R Z4010 u76 76) u106 106),Z7190,(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4360,(R Z7424 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z4979,Z1074,Z1074⟩,⟨Z2033,Z5602,Z2033,Z2033⟩,⟨(R u62 Z3191 62),Z6781,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z386,(R Z4556 u106 106),(R Z7652 u95 95),Z386⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5212 u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2313,Z5684,Z2313,Z2313⟩,⟨Z3574,Z6905,Z3574,Z3574⟩⟩,⟨⟨Z644,(R Z4746 u76 76),Z644,Z644⟩,⟨Z1614,Z5301,Z1614,Z1614⟩,⟨(R u121 Z2550 121),(R Z5775 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3782,Z7057,Z3782,Z3782⟩⟩,⟨⟨(R Z809 u76 76),(R Z4852 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u52 Z1821 52),Z5509,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2787 62),Z6183,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z4044 u76 76),Z7220,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35634 ok35634)
