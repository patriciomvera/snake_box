import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s40166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 7674539165976971395084) (lf 57349)) (node (lf 2617548835) (lf 981884783385329718) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128261) (lf 126457528238156) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832738461) (lf 8855473085556978401338) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3350935) (lf 882787994900365334) (lf 1138699)) (node (lf 26941055131685) (lf 1080980468130512980) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 8043645201829859950636) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906414757) (lf 1053965465221333064) (lf 15906414757) (lf 15906414757))) (node (node (lf 11879456905) (lf 3285391) (lf 1044953867785797664) (lf 11879456905)) (node (lf 12282405043) (lf 7896017197248293535772) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573325) (lf 8855301945472603127860) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177963) (lf 666609718516678668) (lf 16175177963) (lf 16175177963))) (node (node (lf 118757323341960) (lf 13691314252) (lf 8560262138778398425162) (lf 118757323341960)) (node (lf 104466155389082) (lf 123156845821996) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311441649815) (lf 963870381587365942) (lf 119311441649815) (lf 119311441649815)) (node (lf 958517) (lf 747672307484590088) (lf 958517) (lf 958517)))) (node (node (node (lf 1597573) (lf 3522845) (lf 8191093036038052151308) (lf 1597573)) (node (lf 1351717) (lf 963872580610506763) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321423) (lf 8486421113790339317824) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293082253) (lf 3195211) (lf 7674737329858134196246) (lf 95118293082253)) (node (lf 130304007577765) (lf 1053962168901124186) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 8633995055385167888428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638257891) (lf 8634085144969901506636) (lf 15638257891) (lf 15638257891))) (node (node (lf 12013756563) (lf 3449251) (lf 7674728331454972461094) (lf 12013756563)) (node (lf 12148162724) (lf 837755297430192156) (lf 12148162724) (lf 12148162724)) (node (lf 6107619411) (lf 8633995059783214399540) (lf 6107619411) (lf 6107619411)) (node (lf 1974447) (lf 114357464334368) (lf 1974447) (lf 1974447))) (node (node (lf 120409073868947) (lf 16107044875) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893935570990) (lf 131953475846196) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332287348821) (lf 8265096208204882935862) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 8191102041038283653128) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 8560262104693537964044) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1035933476740448320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 6715425585324827770924) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401054597152) (lf 8265123235300205346880) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647199) (lf 3490133) (lf 7453250302382673575962) (lf 647199)) (node (lf 12819243183) (lf 1117021359777448042) (lf 12819243183) (lf 12819243183)) (node (lf 8117504253868195217548) (lf 8855491092258906521644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642343) (lf 8855419056655101018196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537312389) (lf 10469212171) (lf 7674701315354766327856) (lf 10537312389)) (node (lf 105015642742935) (lf 918820090991411228) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308434414017740820) (lf 8265123228703135580212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312604388730732592) (lf 972888578441543754) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 121506572230805) (lf 1053936877918584843) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 112162668904506) (lf 12819292335) (lf 12819292335)) (node (lf 16711885013) (lf 8634085132875273601078) (lf 16711885013) (lf 16711885013)) (node (lf 1711434936395595836) (lf 7674755336560062316552) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 882786895388737556) (lf 7231862348606289805445)) (node (lf 58827831861283) (lf 128652189450312) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663051) (lf 7822239236948668891180) (lf 1663051) (lf 1663051)) (node (lf 1925347) (lf 1053954470104891464) (lf 1925347) (lf 1925347))) (node (node (lf 1695919) (lf 3375457) (lf 972870983906312224) (lf 1695919)) (node (lf 132503030849709) (lf 136349911810076) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 7527109350565335220276) (lf 13893198023) (lf 13893198023)) (node (lf 109412288167125515646877738) (lf 9150621006130030886998) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12282159251) (lf 1116978478823964700) (lf 7969885260326791331908) (lf 12282159251)) (node (lf 171531867521076) (lf 8855446047466539712540) (lf 171531867521076) (lf 171531867521076)) (node (lf 52232775721031) (lf 8043618185729653817398) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 666607513789169672) (lf 974931) (lf 974931))) (node (node (lf 4228112407) (lf 981883680853491723) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 128655746220096) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 1053944574500208698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548869) (lf 3326231) (lf 765688905285763084) (lf 548869)) (node (lf 3422871587) (lf 1035927979182309430) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 117661971955796) (lf 14295802051) (lf 14295802051)) (node (lf 53332690001999) (lf 918839882200711232) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 614411) (lf 3195205) (lf 7010501420816051503126) (lf 614411)) (node (lf 24741897609229) (lf 981902372551442443) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 8855301941074556616748) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129757540286628) (lf 1080992560946430024) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1204243) (lf 3457393) (lf 7969786163542802956324) (lf 1204243)) (node (lf 12550856883) (lf 8855247889082935050268) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 963869282075738164) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974509) (lf 936825696562053132) (lf 1974509) (lf 1974509))) (node (node (lf 32437673631771) (lf 14362402902) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 136350985551916) (lf 4094124085) (lf 4094124085)) (node (lf 118211661586583) (lf 1080963973643829302) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 936823494652723208) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597575) (lf 3277089) (lf 7969759128750899150860) (lf 1597575)) (node (lf 1315079680977813508) (lf 1080966174210916410) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 963883583311200390) (lf 131956025983066) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14967070927) (lf 7896161332227578953792) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479093893) (lf 3457357) (lf 747682203089240090) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 1080983766665396314) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 8634031084182186917932) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 8855473095452583051340) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509587) (lf 3219847) (lf 8560262118987189125158) (lf 46731190509587)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 8043735278220454035508) (lf 14698586323) (lf 14698586323)) (node (lf 1925295) (lf 792727000757698602) (lf 1925295) (lf 1925295))) (node (node (lf 8043618171440365453450) (lf 16644137080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405495) (lf 12214403126) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526963769431) (lf 9150539923744552026166) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 7674638242969750470664) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 6272586620770541846548) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080969472745799744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 123709890961617) (lf 9150566950839874437184) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187975) (lf 3424599) (lf 7453340374375221149722) (lf 1187975)) (node (lf 1433771) (lf 100066027552796) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898083468) (lf 7084369478396991160372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621357445551800392) (lf 9150593983432754987092) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14295408773) (lf 819740903148535836) (lf 7969876242132420296752) (lf 14295408773)) (node (lf 855784546461073558) (lf 1080949679992668188) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330785989) (lf 9150566944242804670516) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175145169) (lf 999917872787210328) (lf 16175145169) (lf 16175145169))) (node (node (lf 120956816408724) (lf 1116987274916986924) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362592305) (lf 123157785346106) (lf 4362592305) (lf 4362592305)) (node (lf 52232909840411) (lf 9150620988537844842550) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023615) (lf 8560262102494514708488) (lf 2023615) (lf 2023615)))) (node (node (node (lf 581639) (lf 3277113) (lf 7674638249566820237332) (lf 581639)) (node (lf 102816082665643) (lf 1053954470104891403) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 8633895976193365557292) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504007363) (lf 1008922871206674504) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 3490145) (lf 972874282441244704) (lf 2214731789)) (node (lf 132503030833297) (lf 7084324429206577840156) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695943) (lf 8486340042399976734772) (lf 1695943) (lf 1695943)) (node (lf 15772442827) (lf 8634085152666482901082) (lf 15772442827) (lf 15772442827))) (node (node (lf 14429905047) (lf 12080734260) (lf 7969930296323065118788) (lf 14429905047)) (node (lf 34638576050203) (lf 8855491083462813499420) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 9150422830154240180278) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 6051207670890045292552) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 1080962875944468532) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 14227767368) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 8855355991966666555450) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 936825693675978764) (lf 286739)) (node (lf 12013838499) (lf 1080963975456096310) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 128657088397396) (lf 14295801989) (lf 14295801989)) (node (lf 12913153249393488019486) (lf 1008911876090298432) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1663115) (lf 3260743) (lf 8560036930209727168534) (lf 1663115)) (node (lf 90673421238059478307651596) (lf 1053959967663112203) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 963864884029227052) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273482279) (lf 8855392030659290234956) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 3422740499) (lf 3424627) (lf 7969885242734605287460) (lf 3422740499)) (node (lf 12550824083) (lf 819740898920677404) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 1053941275965325364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941677) (lf 936830094608564244) (lf 1941677) (lf 1941677))) (node (node (lf 85232590831888008332066826) (lf 15033491552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575917) (lf 12080185396) (lf 4362575917) (lf 4362575917)) (node (lf 135804116066455) (lf 8043699250522946633782) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040055) (lf 7305649318299359805448) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 3309861) (lf 7305793435686459179020) (lf 1335443)) (node (lf 11611185315) (lf 105562176553024) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 131956428636256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8265145767599913156766) (lf 8855392024062220468288) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7526974222789667537028) (lf 3211601) (lf 891797393312579610) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1080987065200279648) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 8855401020266358947884) (lf 121509793849485) (lf 121509793849485)) (node (lf 15504007335) (lf 9150666036628746534988) (lf 15504007335) (lf 15504007335))) (node (node (lf 46732801122309) (lf 3441021) (lf 7969876238833885413418) (lf 46732801122309)) (node (lf 3691307031) (lf 7822284264148849655836) (lf 3691307031) (lf 3691307031)) (node (lf 14430134467) (lf 8855392017465150701620) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 936845487771353136) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 864785695515344940) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 119858981978166) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426865737) (lf 8634040096878999814198) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905708339416) (lf 7969876220142187741192) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 7453178241490100633620) (lf 11074084997)) (node (lf 819750800901554310) (lf 112159514787912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 8264952087519248678956) (lf 57729259970569) (lf 57729259970569)) (node (lf 123709958062288) (lf 9150593972437638709312) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1302667) (lf 3440987) (lf 7969930273233320935450) (lf 1302667)) (node (lf 1450033) (lf 112160655638556) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 7896026217641687826484) (lf 6376005711) (lf 6376005711)) (node (lf 136355549880550) (lf 9150639019429028773972) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 117110136283269) (lf 954848892238331932) (lf 7969903263730184568880) (lf 117110136283269)) (node (lf 1107989974220062870) (lf 8486457122796149047324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307415701) (lf 9150620987438333214772) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 5682227753418909384712) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 864790093830291508) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 136351925076026) (lf 4362477601) (lf 4362477601)) (node (lf 12765696389844702937114) (lf 864793387868880954) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3440955) (lf 7674755343157132083220) (lf 1630343)) (node (lf 129205167055019) (lf 1117004867103031372) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455107) (lf 7527109346167288709164) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638225093) (lf 981902372551442504) (lf 15638225093) (lf 15638225093))) (node (node (lf 3288473609) (lf 3457383) (lf 891820483057057824) (lf 3288473609)) (node (lf 1080961229026328720) (lf 8855211860285916020764) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395977) (lf 864790089333997620) (lf 53331750395977) (lf 53331750395977)) (node (lf 1062978719843958954) (lf 9150621008329054142554) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7896026205551422750854) (lf 12483354682) (lf 7674755370644922777670) (lf 7896026205551422750854)) (node (lf 94905178124558541550600218) (lf 100067101294636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151174) (lf 7896071254737473241142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7305586267904576503816) (lf 2023635) (lf 2023635))) (node (node (lf 14966841503) (lf 837769595309211702) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 15435874376) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 8855392020763685584954) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 7453160222693544607756) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 6272631652368769122316) (lf 1106053)) (node (lf 15235080355) (lf 864793392365174842) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 123159664394326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321435) (lf 1116998268757803072) (lf 15101321435) (lf 15101321435))) (node (node (lf 81000833945388945089052676) (lf 3424585) (lf 7453340372176197894166) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 1117010363385823243) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 1116987273641525292) (lf 59928551710733) (lf 59928551710733)) (node (lf 65427854647335) (lf 9150548943038434689100) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14161191059) (lf 3252619) (lf 7305766428382346068006) (lf 14161191059)) (node (lf 4094074917) (lf 8633895967397272535068) (lf 4094074917) (lf 4094074917)) (node (lf 1080987069898653840) (lf 7896125296833490157620) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175161551) (lf 765696607303057434) (lf 16175161551) (lf 16175161551))) (node (node (lf 102814874558611) (lf 15436177510) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 119858847760436) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 8855355989767643299894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 6272640657369000624136) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 3260711) (lf 7674737324360576057356) (lf 1089541)) (node (lf 11611185285) (lf 981890280943468608) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 136354877866086) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332689952801) (lf 8486466149786613104704) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385041) (lf 3375445) (lf 999883785980084250) (lf 385041)) (node (lf 4228243499) (lf 1080990363466727526) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301325) (lf 9150566939844758159404) (lf 121510062301325) (lf 121510062301325)) (node (lf 15503777959) (lf 8855401042256591503444) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408787) (lf 3383707) (lf 7969903260431649685546) (lf 14295408787)) (node (lf 93696104730988573316399126) (lf 8486367050803601473564) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8043744303020015894674) (lf 8486466143189543338036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657386792527921232) (lf 972881981371777086) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10478020867438799962124) (lf 918828887084204043) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105015911309471) (lf 131953610063926) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564384981) (lf 8486484158687564480566) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 7674737322161552801800) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 738671705165398036) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 119856096297032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 6863008545114027376684) (lf 57730333745161) (lf 57730333745161)) (node (lf 6913024067) (lf 9150639008433912496192) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 3162463) (lf 855775192826560544) (lf 1433735)) (node (lf 11215908654132681342992) (lf 123155772080156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 8633895980591412068404) (lf 14027448523) (lf 14027448523)) (node (lf 58830516477995) (lf 9150566962934502342742) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10256777031044682629126) (lf 1053928083772227612) (lf 8560262124484747264048) (lf 10256777031044682629126)) (node (lf 8120705079) (lf 8855401011470265925660) (lf 8120705079) (lf 8120705079)) (node (lf 972894631594852500) (lf 7084387493895012302902) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958563) (lf 7305541231908302716936) (lf 958563) (lf 958563))) (node (node (lf 6375612447) (lf 954862082686615563) (lf 6375612447) (lf 6375612447)) (node (lf 1581246) (lf 117660629778496) (lf 1581246) (lf 1581246)) (node (lf 121510733439179) (lf 8633941019886220738618) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 7010429357724455305228) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205138888510980100) (lf 3162431) (lf 693636808134836246) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 981901276059746388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 864785691287486508) (lf 129206375243971) (lf 129206375243971)) (node (lf 15235326117) (lf 1117010363385823304) (lf 15235326117) (lf 15235326117))) (node (node (lf 5436219409) (lf 3391851) (lf 936857579513495584) (lf 5436219409)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 8043645206227906461748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315742765) (lf 9150639026026098540640) (lf 7315742765) (lf 7315742765))) (node (node (lf 14563844233) (lf 12885426187) (lf 8560226107782356140102) (lf 14563844233)) (node (lf 105015911211163) (lf 112161729380396) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 8633941017687197483062) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 6125012661583527231496) (lf 1728691) (lf 1728691))) (node (node (lf 10625612834976808796176) (lf 100064886849590) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 116561923440716) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 8634058113476532584506) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 90117) (lf 3227927) (lf 7969687071156861091852) (lf 90117)) (node (lf 2885984291) (lf 981884783653765174) (lf 2885984291) (lf 2885984291)) (node (lf 11953832472922519257092) (lf 128656551526476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8265136760400524181660) (lf 8855491099955487916090) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 106507) (lf 3408193) (lf 891795194289324054) (lf 106507)) (node (lf 33538393350187) (lf 1117009263874179083) (lf 33538393350187) (lf 33538393350187)) (node (lf 129207314768067) (lf 8265006130714777223212) (lf 129207314768067) (lf 129207314768067)) (node (lf 129757943185604) (lf 1080987063388209224) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 14026940553) (lf 3375473) (lf 7010510435711887654948) (lf 14026940553)) (node (lf 12550840499) (lf 8043591149838238384156) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 9150449850652492824628) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941739) (lf 666609718919331852) (lf 1941739) (lf 1941739))) (node (node (lf 14496743560) (lf 14228185172) (lf 8191327260602071187536) (lf 14496743560)) (node (lf 102816283967642) (lf 126455380754476) (lf 102816283967642) (lf 102816283967642)) (node (lf 135804250415255) (lf 981884780365283382) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 792708304429383688) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1138823) (lf 3178785) (lf 7674593209172499939340) (lf 1138823)) (node (lf 10773132750418740527108) (lf 981886979388424203) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 123159932829786) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321375) (lf 8633995066380284166208) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479126669) (lf 3342667) (lf 8560226081394077073430) (lf 112710479126669)) (node (lf 130304007577741) (lf 1080983764853276679) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531337228) (lf 8855355984270085161004) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108608643271) (lf 8855446073854818779212) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161240211) (lf 3473785) (lf 7453376409769309945894) (lf 14161240211)) (node (lf 12148162708) (lf 7822257242551085383708) (lf 12148162708) (lf 12148162708)) (node (lf 6107586627) (lf 8855355988668131672116) (lf 6107586627) (lf 6107586627)) (node (lf 1925351) (lf 936838890701586468) (lf 1925351) (lf 1925351))) (node (node (lf 6862900449933387776138) (lf 16107266160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935570974) (lf 136351522422836) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 48934106603593) (lf 8486457137089800208438) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 7674611221371986198536) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 5682272796012252938260) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1053947874981527616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 6862999537914772619308) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025212121) (lf 8486484164185122619456) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 647215) (lf 3539285) (lf 7674611231267590848538) (lf 647215)) (node (lf 1450159) (lf 1117024658312331376) (lf 1450159) (lf 1450159)) (node (lf 8707800064226900869260) (lf 9150638997438796218412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243913) (lf 9150566961834990714964) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12147990677) (lf 10470121500) (lf 7969849220534656024624) (lf 12147990677)) (node (lf 135802505322663) (lf 954848888547246108) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308436063486509076) (lf 8486484157588052852788) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175177961) (lf 972891876573773904) (lf 16175177961) (lf 16175177961))) (node (node (lf 121506572230797) (lf 1053936880133685292) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 116560715481146) (lf 12819292319) (lf 12819292319)) (node (lf 16711950553) (lf 8855446061760190873654) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 7969930263337716285448) (lf 1941725) (lf 1941725)))) (node (node (node (lf 73735) (lf 3424567) (lf 891794094777696276) (lf 73735)) (node (lf 90067113590792198824411146) (lf 131950724382792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174317131) (lf 7896026213243641315372) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859779) (lf 1117004865827602504) (lf 1859779) (lf 1859779))) (node (node (lf 7600842271574581133446) (lf 3408225) (lf 882802288551657504) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 6641602571436743295004) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972619) (lf 7822257255745224917044) (lf 14966972619) (lf 14966972619)) (node (lf 15906726091) (lf 8855491115348650704982) (lf 15906726091) (lf 15906726091))) (node (node (lf 14429642899) (lf 11543863340) (lf 8191246189211708604484) (lf 14429642899)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 8264979114614571089974) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 7674512142180183867400) (lf 974899) (lf 974899))) (node (node (lf 6375596055) (lf 981883684142137396) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 131954281152576) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 1080966172667084858) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 7969660049559096819724) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 855760899175350284) (lf 155659)) (node (lf 6644097059) (lf 1053942377423388726) (lf 6644097059) (lf 6644097059)) (node (lf 14295867589) (lf 119860995244116) (lf 14295867589) (lf 14295867589)) (node (lf 53332690001951) (lf 954868679756546112) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1155211) (lf 3162439) (lf 7305658333195195957270) (lf 1155211)) (node (lf 26941055082509) (lf 1008923970718318603) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 9150449846254446313516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129757942939812) (lf 1117021358502264904) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1543675923) (lf 3482023) (lf 7674728330355460833316) (lf 1543675923)) (node (lf 12282388643) (lf 9150395794262824747036) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 981883680853655604) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 972854493581082636) (lf 16175177933) (lf 16175177933))) (node (node (lf 32437539397651) (lf 14362435670) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124077) (lf 100067638165556) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 1116992771199664182) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 999873890375434248) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3178789) (lf 7305703363693911605260) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1080966174479351866) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 136354072559706) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 14967070879) (lf 8265096213702441074752) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552835717) (lf 3490125) (lf 765696601867157530) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 1117012562409111563) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849541) (lf 8855392013067104190508) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805324288199) (lf 9150621000632472748108) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46732801122323) (lf 3375485) (lf 7969786166841337839658) (lf 46732801122323)) (node (lf 3691405351) (lf 9150422815860589019164) (lf 3691405351) (lf 3691405351)) (node (lf 14295916739) (lf 8265096207105371308084) (lf 14295916739) (lf 14295916739)) (node (lf 1892559) (lf 891809491497566256) (lf 1892559) (lf 1892559))) (node (node (lf 8043618172539877081226) (lf 819749693805658123) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 112162400469046) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426882121) (lf 8043744286519220420662) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 7305793433487435923464) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 7010456383720266088468) (lf 4630814725)) (node (lf 100617059360931) (lf 1080969473014235200) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120437257) (lf 7822230229749414133804) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013431976714764496) (lf 8486511185782886891584) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1302673) (lf 3490135) (lf 7969885237237047148570) (lf 1302673)) (node (lf 12819226791) (lf 102265050841116) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 819754093060210740) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 8855473099850629562452) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295670933) (lf 819740903416971292) (lf 7453376415266868084784) (lf 14295670933)) (node (lf 1107989974220161190) (lf 1116978477548503068) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 117112149942421) (lf 8634085131775761973300) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145137) (lf 1044953869060997208) (lf 16175145137) (lf 16175145137))) (node (node (lf 120956816408716) (lf 819754097288069172) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592289) (lf 126456320278586) (lf 4362592289) (lf 4362592289)) (node (lf 50033349713947) (lf 8855491097756464660534) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577716415) (lf 5534689831825006821388) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1122439) (lf 3309881) (lf 7453367392674450538516) (lf 1122439)) (node (lf 102815948431523) (lf 1053954472319729740) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 8855256905078282829868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007331) (lf 1053958868151468104) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 3514795) (lf 999895880608120864) (lf 3288473613)) (node (lf 132504104607889) (lf 774704902646890524) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827023) (lf 8633913994989921583156) (lf 1827023) (lf 1827023)) (node (lf 15772442795) (lf 8855446081551400173658) (lf 15772442795) (lf 15772442795))) (node (node (lf 100615985488019) (lf 12214919222) (lf 8191291225207982391364) (lf 100615985488019)) (node (lf 32439015923739) (lf 9150638988642703196188) (lf 32439015923739) (lf 32439015923739)) (node (lf 65427317907527) (lf 864791188845625398) (lf 65427317907527) (lf 65427317907527)) (node (lf 679987) (lf 6124994647185017716744) (lf 679987) (lf 679987))) (node (node (lf 14966579355) (lf 1116991672695062580) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 14362001480) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 9150503897146556252218) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 675616912067182604) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3293467) (lf 972854491231813644) (lf 548883)) (node (lf 15235063971) (lf 1116992772206690358) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 131955623329876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12913148743045081579550) (lf 1035933474257174592) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155085) (lf 3293511) (lf 7010555464011580047382) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 1080981567373705302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 1008900880974020652) (lf 44535388921869) (lf 44535388921869)) (node (lf 65427989127239) (lf 9150539935839179931724) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10134659219) (lf 3473779) (lf 7969930278730879074340) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 7527091322972686172188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080978823360118928) (lf 1080962874132201524) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15906480301) (lf 972858891627593748) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897410068490) (lf 15033524320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 112162266251316) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061571270) (lf 8265060179407863906358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 7453223270889304653832) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3162407) (lf 7674728317161321299980) (lf 1597587)) (node (lf 12148056227) (lf 918839886428602432) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 136354475212896) (lf 44535120453701) (lf 44535120453701)) (node (lf 1843297) (lf 9150539929242110165056) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3244369) (lf 909811792090497050) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1117015860944044039) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 9150548925446248644652) (lf 121510062301381) (lf 121510062301381)) (node (lf 127008828350631) (lf 8043744303011894837332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182981046450943836164) (lf 3473789) (lf 7453376411968333201450) (lf 10182981046450943836164)) (node (lf 34638307680295) (lf 7896071240443822080028) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 9150539922645040398388) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 972874284790382640) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944730714125) (lf 864785690750451723) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 123157516910646) (lf 12953575607) (lf 12953575607)) (node (lf 66526963769417) (lf 8855401025763917086774) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712007896) (lf 8191237149027105013768) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 7674539170375017906196) (lf 13221568645)) (node (lf 1035923583015338118) (lf 116557561364552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 8633886968994110799916) (lf 57730333810761) (lf 57730333810761)) (node (lf 123709823844560) (lf 8634112159970596012096) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1433739) (lf 3473755) (lf 8191327230915257237530) (lf 1433739)) (node (lf 35737416622125) (lf 116558702215196) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 8043600170231632674868) (lf 5302214727) (lf 5302214727)) (node (lf 1925227) (lf 9150666041026793046100) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 981870486713761803) (lf 7969930285327948841008) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 8634031075386093895708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 8855491096656953032756) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506789224625) (lf 630578716770140168) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214846491) (lf 98960878764043) (lf 2214846491) (lf 2214846491)) (node (lf 11806208975238779502624) (lf 12885491776) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12765696388194831515674) (lf 7822284280641524072506) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3473723) (lf 8560199058696801173524) (lf 1122313)) (node (lf 129205167022243) (lf 963886877550231636) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416455883) (lf 8633913990591875072044) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638225061) (lf 1008923970718318664) (lf 15638225061) (lf 15638225061))) (node (node (lf 5435957257) (lf 3506535) (lf 936856480001851424) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 9150359765465805717532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 7527136372163099492404) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 8855491117547673960538) (lf 1941613) (lf 1941613))) (node (node (lf 10134659209) (lf 12483387450) (lf 8191264204709729747014) (lf 10134659209)) (node (lf 94905178115550791936065562) (lf 102266124582956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215151126) (lf 8043645207327418089526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 7674521149379438624776) (lf 2023603) (lf 2023603))) (node (node (lf 999903581552459926) (lf 864791193073483830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161600707) (lf 15704342600) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 9150539925943575281722) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 7674521151578461880332) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 7231862344203410636812) (lf 1138821)) (node (lf 12013887651) (lf 102259413696523) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195679) (lf 7822338327135587500096) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 7969849206241004863510) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1117010364661170262) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400238713586335814) (lf 8634058123372137234508) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 10403111059) (lf 3375481) (lf 7453340380972290916390) (lf 10403111059)) (node (lf 3557072917) (lf 8855256896282189807644) (lf 3557072917) (lf 3557072917)) (node (lf 1728595) (lf 8043699249423435006004) (lf 1728595) (lf 1728595)) (node (lf 1974503) (lf 936833393143447578) (lf 1974503) (lf 1974503))) (node (node (lf 120407060603027) (lf 15704612970) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061472918) (lf 9150503894947532996662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 7231871349203642138632) (lf 2023639) (lf 2023639)))) (node (node (node (lf 872488965) (lf 3309863) (lf 7969903243938975268876) (lf 872488965)) (node (lf 12148056197) (lf 981890281211904064) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 131957099724906) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332287299617) (lf 8634040102376557953088) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647185) (lf 3391829) (lf 6494001596149522546714) (lf 647185)) (node (lf 4228243495) (lf 1080990363735162982) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 8634085127377715462188) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805189808295) (lf 9150548947436481200212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516339626131) (lf 98965375057927) (lf 7969930282029413957674) (lf 99516339626131)) (node (lf 105015642841255) (lf 8633941003393546321948) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 8634040095779488186420) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921200) (lf 936857582399258694) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10478020865789331144716) (lf 981879282806915083) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325111) (lf 136351656640566) (lf 12819325111) (lf 12819325111)) (node (lf 15101272279) (lf 8634058111277509328950) (lf 15101272279) (lf 15101272279)) (node (lf 1007725) (lf 7969885227341442498568) (lf 1007725) (lf 1007725)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 747678904554356756) (lf 11074183301)) (node (lf 1400875) (lf 123151745351691) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 7084369473998944649260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6913024035) (lf 9150666030031676768320) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695879) (lf 3277151) (lf 882796790993436704) (lf 1695879)) (node (lf 11216124826914795126800) (lf 126454307012636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 8855256909476329340980) (lf 14027448519) (lf 14027448519)) (node (lf 13355992207901063921738) (lf 8855446079352376918102) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 10256777044238822162438) (lf 1053928081825431563) (lf 7453376422963449479230) (lf 10256777044238822162438)) (node (lf 8120705077) (lf 9150548916650155622428) (lf 8120705077) (lf 8120705077)) (node (lf 990909030104334484) (lf 7527109351664846848054) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958547) (lf 7453115184498247565320) (lf 958547) (lf 958547))) (node (node (lf 2080595991) (lf 954862086377865268) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 119859653066816) (lf 12953567408) (lf 12953567408)) (node (lf 121510733373595) (lf 8855301948771138011194) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989884648439812) (lf 3244351) (lf 6493947550754970746902) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 981901273039798283) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 7527136367765052981292) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906709701) (lf 1053962166686400584) (lf 15906709701) (lf 15906709701))) (node (node (lf 9731940489) (lf 3441003) (lf 1044943972181000224) (lf 9731940489)) (node (lf 3691421747) (lf 810733699665920028) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 8265006135112823734324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 9150666047623862812768) (lf 7584194637) (lf 7584194637))) (node (node (lf 10067542152) (lf 12886040640) (lf 8191327255104513048646) (lf 10067542152)) (node (lf 102816351084699) (lf 116559775957036) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610110881991) (lf 8855301946572114755638) (lf 122610110881991) (lf 122610110881991)) (node (lf 135255098540210) (lf 7305604282303086018568) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10625756950164884652048) (lf 918834388870463542) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 117661435084876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 8855419042361449857082) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 7010456379322219577356) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 738667307118886924) (lf 155653)) (node (lf 3422855203) (lf 1008906381418037302) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289283) (lf 131955086458956) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 9150639005135377612858) (lf 1826911) (lf 1826911))) (node (node (lf 221195) (lf 3522881) (lf 999881586956828694) (lf 221195)) (node (lf 26941055131661) (lf 1117009265149542484) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 8486367059599694495788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757943185572) (lf 1117015860944044104) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 14027202705) (lf 3408241) (lf 7969759141945038684196) (lf 14027202705)) (node (lf 12148170915) (lf 8486313007608072929308) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353743) (lf 918833285130944564) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906726093) (lf 693631316683603980) (lf 15906726093) (lf 15906726093))) (node (node (lf 14496727176) (lf 14227767307) (lf 8560262142076933308496) (lf 14496727176)) (node (lf 855786745484361882) (lf 128654404042796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122609976631495) (lf 1008906378532159542) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 882780298318970888) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204359) (lf 3211553) (lf 7453250294686092181516) (lf 1204359)) (node (lf 1315079681447600162) (lf 1053944574500093963) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 127008023044291) (lf 126458467762266) (lf 127008023044291) (lf 127008023044291)) (node (lf 14967070935) (lf 8855355995265201438784) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552868493) (lf 3391821) (lf 8560262110191096102934) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1080983766396960858) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 9150503889449974857772) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 9150593979034708475980) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7674737338654227218470) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 8264979100320919928860) (lf 99517749035156) (lf 99517749035156)) (node (lf 6107586579) (lf 9150503893848021368884) (lf 6107586579) (lf 6107586579)) (node (lf 15772475599) (lf 972867687720615972) (lf 15772475599) (lf 15772475599))) (node (node (lf 8043492070650799079562) (lf 16644104312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 102266795671606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882133) (lf 8634031089679745056822) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7231916385199915925512) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 6051225691885624573972) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1053947873035026443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 7084360466799689891884) (lf 57729259986953) (lf 57729259986953)) (node (lf 123710025212113) (lf 8634058116775067467840) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81605370723245044590002182) (lf 3359063) (lf 7969759136447480545306) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 94568469331996) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 9150666019036560490540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755017) (lf 8486511196778003169364) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295474325) (lf 774704900767711243) (lf 7305793455477668479024) (lf 14295474325)) (node (lf 135802505322647) (lf 1008892084880998428) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307530437) (lf 8634058110177997701172) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177937) (lf 972891876976427088) (lf 16175177937) (lf 16175177937))) (node (node (lf 121506572181645) (lf 1080958477897957420) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084410014100092207262) (lf 117660227125306) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454570708) (lf 9150593966940080570422) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1933532) (lf 8191291192222633558024) (lf 1933532) (lf 1933532)))) (node (node (node (lf 188423) (lf 3178809) (lf 936830091722489876) (lf 188423)) (node (lf 90068884478223274941366282) (lf 136348770959432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829040083011) (lf 8043600165833586163756) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859747) (lf 963886874261880904) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 3440993) (lf 891809487940616224) (lf 1187857)) (node (lf 106114751766673) (lf 6715389547731715719196) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695947) (lf 7896044232040197341236) (lf 1695947) (lf 1695947)) (node (lf 15906726059) (lf 9150639020528540401750) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 12080701492) (lf 8560181070686570725444) (lf 12282224791)) (node (lf 33539064422427) (lf 8855473069064303984668) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106488855) (lf 8633913996089433210934) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007699) (lf 5682272789415183171592) (lf 1007699) (lf 1007699))) (node (node (lf 6375858207) (lf 1008905281906409524) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867210) (lf 1116994970222919738) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 882782497342226444) (lf 286731)) (node (lf 11208532131) (lf 1053942377691824182) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 123159530176596) (lf 117111747289221) (lf 117111747289221)) (node (lf 105784551419033653416149022) (lf 963875879145504832) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1269899) (lf 3211591) (lf 7453232285785140805654) (lf 1269899)) (node (lf 59926672416805) (lf 1008923973604081750) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634058124478159274122) (lf 918828887084433452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892455) (lf 1117024657037197384) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3506545) (lf 7453376408669798318116) (lf 1812111379)) (node (lf 12282388627) (lf 6863008536317934354460) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353681) (lf 1008905279020531764) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177901) (lf 1044912087619141644) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 102266661453876) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 7822338321638029361206) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 1044909887320227848) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3195173) (lf 7674638245168773726220) (lf 1335435)) (node (lf 1315079681447600132) (lf 1116994970222805003) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1035945575395639430) (lf 126458870415456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14967038159) (lf 8486457142587358347328) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552966797) (lf 3539277) (lf 855768595756744730) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 1117012563684425818) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 9150539918246993887276) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608413863) (lf 8855491109851092566092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46731190509573) (lf 3391869) (lf 7969849217236121141290) (lf 46731190509573)) (node (lf 4228309031) (lf 864776895194464284) (lf 4228309031) (lf 4228309031)) (node (lf 14295916691) (lf 8486457135990288580660) (lf 14295916691) (lf 14295916691)) (node (lf 1892527) (lf 909823889604427824) (lf 1892527) (lf 1892527))) (node (node (lf 1286173) (lf 819749699509993516) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 116560447045686) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287332425) (lf 8265105215404137693238) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712122600) (lf 7453367386077380771848) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 7231817312605183361044) (lf 9463472261)) (node (lf 127005875298467) (lf 1116998269764829248) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 7896017206044386557996) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709958095064) (lf 8634085138372831739968) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1433745) (lf 3359067) (lf 7674755346455666966554) (lf 1433745)) (node (lf 1433767) (lf 105563585773596) (lf 1433767) (lf 1433767)) (node (lf 5436465227) (lf 7527091336166825705524) (lf 5436465227) (lf 5436465227)) (node (lf 16712016103) (lf 9150621005030519259220) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626117) (lf 864776899690758172) (lf 7674737344151785357360) (lf 99516339626117)) (node (lf 1107989974220161174) (lf 8855355975473992138780) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510599237829) (lf 8855446060660679245876) (lf 121510599237829) (lf 121510599237829)) (node (lf 16174948529) (lf 5460866824533992112136) (lf 16174948529) (lf 16174948529))) (node (node (lf 990878240020267148) (lf 819754097556504628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 128655343566906) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765696389844703002698) (lf 9150639002936354357302) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1827007) (lf 5682263784414951669772) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1237127) (lf 3359035) (lf 7674728321559367811092) (lf 1237127)) (node (lf 129204227498147) (lf 1080976069815566412) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 7084387488397454164012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772442819) (lf 1080980466318344264) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957261) (lf 3309923) (lf 936853181466918944) (lf 5435957261)) (node (lf 864788446912544912) (lf 7527046286976412385308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 8855274923874838855732) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 9150593986731289870426) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145171) (lf 12214255627) (lf 8560226106682844512324) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 9150666010240467468316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641372183) (lf 7527136373262611120182) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 6272568599774962565128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819095703) (lf 1116991671687872523) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 14630469704) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 8486457139288823463994) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 6051207673089068548108) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3326235) (lf 999876089398689804) (lf 548899)) (node (lf 11476983971) (lf 1116992772475125814) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 123710025195735) (lf 1053947873035092032) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 42334217805837) (lf 3342663) (lf 7969786155846221561878) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 1080981567642140758) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 1053936877918814252) (lf 59928551710789) (lf 59928551710789)) (node (lf 57731273252903) (lf 8043744298613848326220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 3506547) (lf 7010555472807673069606) (lf 10403094675)) (node (lf 1482805) (lf 8043600157037493141532) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 1116991671688036404) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175161575) (lf 972859991139221526) (lf 16175161575) (lf 16175161575))) (node (node (lf 102815008792731) (lf 15436144742) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 8486421108292781178934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 7674584199774221926408) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597603) (lf 3211559) (lf 7969876222341210996748) (lf 1597603)) (node (lf 99517413499013) (lf 954868683447631936) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 128658296356966) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690018385) (lf 8043744292016778559552) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046286980976582794) (lf 3293521) (lf 936833390257373210) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1117015860944044043) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323589) (lf 8634058105779951190060) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 8265105231896812109908) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312403) (lf 3506557) (lf 7674737340853250474026) (lf 10537312403)) (node (lf 34638307581975) (lf 8043645193033766928412) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 8043744285419708792884) (lf 14698569923) (lf 14698569923)) (node (lf 62129722499121) (lf 1044931878828441648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143888187405) (lf 864785695783780396) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 126456051843126) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509781) (lf 9150548930943806783542) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 8560172030501967134728) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 7969687075554907602964) (lf 10000375941)) (node (lf 1035927981061849222) (lf 117656804573256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 8855247897879028072492) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859683) (lf 8855473088855513284672) (lf 1859683) (lf 1859683))) (node (node (lf 1695883) (lf 3490139) (lf 8560262112390119358490) (lf 1695883)) (node (lf 35737416605713) (lf 117658213859356) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 8264961099116549947444) (lf 6375989323) (lf 6375989323)) (node (lf 59930565173323) (lf 8265123247394833252438) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1237015) (lf 1008892084880637963) (lf 8560226095687728234544) (lf 1237015)) (node (lf 4362526773) (lf 8855392004271011168284) (lf 4362526773) (lf 4362526773)) (node (lf 990910679573217476) (lf 9150639001836842729524) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1085497268139327664) (lf 6124949611188743929864) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214846487) (lf 98965375221812) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 112163071557696) (lf 12953567408) (lf 12953567408)) (node (lf 122610379350219) (lf 8043645209526441345082) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188959098322862084) (lf 3506491) (lf 7969930269934786052116) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 963886874261880843) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 8855274919476792344620) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906660549) (lf 1053959967663112264) (lf 15906660549) (lf 15906660549))) (node (node (lf 3288604689) (lf 3309929) (lf 1044942872669356064) (lf 3288604689)) (node (lf 1080969475564880016) (lf 6715425576528734748700) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192781) (lf 7822284277342989189172) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194667) (lf 9150639022727563657306) (lf 7584194667) (lf 7584194667))) (node (node (lf 14563860629) (lf 12885426183) (lf 7969930297422576746566) (lf 14563860629)) (node (lf 105015911276715) (lf 105564659515436) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511405016791359471638) (lf 8265006136212335362102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 693629111553441800) (lf 1859795) (lf 1859795))) (node (node (lf 53328528777233) (lf 864791193341919286) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 16107044936) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 8855401027962940342330) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 6051225687487578062860) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 7305649320498383061004) (lf 1204357)) (node (lf 15235113123) (lf 102263910105146) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 128657222615126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321431) (lf 7896125303430559924288) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3490121) (lf 7305793441184017317910) (lf 86321394720901)) (node (lf 130303739125901) (lf 1008926169741606923) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386436) (lf 8043699245025388494892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13208400238713586335782) (lf 8855419052257054507084) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 12013723795) (lf 3408249) (lf 7969849215037097885734) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 9150404801462079504412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 8265060178308352278580) (lf 5839167571) (lf 5839167571)) (node (lf 16175128783) (lf 96764875374624) (lf 16175128783) (lf 16175128783))) (node (node (lf 120409073885339) (lf 16107044871) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 126455917625396) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798001593970114710) (lf 7896161326730020814902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 7305658325498614562824) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 7969930265536739541004) (lf 1409359877)) (node (lf 810742502000967812) (lf 1008911876090232839) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 136355146301546) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401457315920) (lf 8855401031261475225664) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 385035) (lf 3424597) (lf 7969741122048971030554) (lf 385035)) (node (lf 11879702699) (lf 1080992562489983082) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 8855446056262632734764) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076843046387410583718) (lf 8486484175180238897236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670547) (lf 9060286475) (lf 8560226092389193351210) (lf 117108525670547)) (node (lf 105015642841239) (lf 8855301932278463594524) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486623812) (lf 8855401024664405458996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657386792527724592) (lf 972886379418288198) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10478020867438799912972) (lf 981879286095626284) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325103) (lf 105565599039546) (lf 12819325103) (lf 12819325103)) (node (lf 16711885015) (lf 8855419040162426601526) (lf 16711885015) (lf 16711885015)) (node (lf 1007677) (lf 8191246156226359771144) (lf 1007677) (lf 1007677)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 765693303332274196) (lf 13221666949)) (node (lf 58827831877675) (lf 126452897726536) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135754527527676485877768) (lf 819749695013699628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13060772241828601151522) (lf 954875276826345544) (lf 13060772241828601151522) (lf 13060772241828601151522))) (node (node (lf 1433759) (lf 3318163) (lf 891803990382395424) (lf 1433759)) (node (lf 11216124835161333678096) (lf 128653330300956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 7084387492795500675124) (lf 14966989007) (lf 14966989007)) (node (lf 13355992207901063921706) (lf 9150593984532266614870) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 10256777044239291965446) (lf 1080949681804935196) (lf 7453376426261984362564) (lf 10256777044239291965446)) (node (lf 171528109342772) (lf 8855419025868775440412) (lf 171528109342772) (lf 171528109342772)) (node (lf 990910679573102740) (lf 7822257256844736544822) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007735) (lf 7674476113383164837896) (lf 1007735) (lf 1007735))) (node (node (lf 4228112411) (lf 963869282075574283) (lf 4228112411) (lf 4228112411)) (node (lf 1581232) (lf 123158187999296) (lf 1581232) (lf 1581232)) (node (lf 122610245066955) (lf 9150449853951027707962) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 7305577262904345001996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885118226438) (lf 3277119) (lf 765694402843901974) (lf 1188989885118226438)) (node (lf 8633913991695749628042) (lf 1008922874092453972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439491) (lf 7822284272944942678060) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906709669) (lf 1080983764853276744) (lf 15906709669) (lf 15906709669))) (node (node (lf 11879456909) (lf 3457387) (lf 972891874627551264) (lf 11879456909)) (node (lf 3959857203) (lf 7527082315773431414812) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298487312) (lf 8486367063997741006900) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194605) (lf 8855491124144743727206) (lf 7584194605) (lf 7584194605))) (node (node (lf 118757323341960) (lf 1105992) (lf 8560262136579375169606) (lf 118757323341960)) (node (lf 104466155454634) (lf 117659287601196) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610110881943) (lf 918834384642572342) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 7674539163777948139528) (lf 991349) (lf 991349))) (node (node (lf 10625756967207516225552) (lf 954863185889493046) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 9150566947541339553850) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 747674506507845644) (lf 286725)) (node (lf 2886000675) (lf 1035927978913873974) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 136353133035596) (lf 13758931139) (lf 13758931139)) (node (lf 53332690034775) (lf 9150666026733141884986) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 352267) (lf 3547567) (lf 6125057705276382412822) (lf 352267)) (node (lf 59926672416811) (lf 981902375571374166) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 8633941012189639344172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 127558517031076) (lf 1080990361923141704) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 936845489248239752) (lf 3441009) (lf 7674638258362913259556) (lf 936845489248239752)) (node (lf 12148170899) (lf 8633886960198017777692) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 954862082686779444) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726061) (lf 792710508083281932) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 14228217940) (lf 8560289168072744091736) (lf 1269787)) (node (lf 4362575931) (lf 131952938975276) (lf 4362575931) (lf 4362575931)) (node (lf 122609976631447) (lf 1053942375476953142) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 891787497707929608) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335431) (lf 3244321) (lf 7674611223571009454092) (lf 1335431)) (node (lf 1315075282931302404) (lf 1053944576715079738) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 127008023109831) (lf 128657491050586) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610245099679) (lf 9150503900445091135552) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 95118293049477) (lf 3440973) (lf 738675003700281370) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 1080983764853276683) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323595) (lf 8265096202707324796972) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257863) (lf 8634112166567665778764) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3187075) (lf 8560226090190170095654) (lf 1220629)) (node (lf 12148048020) (lf 8633913981795782049820) (lf 12148048020) (lf 12148048020)) (node (lf 14430150867) (lf 7896161325630509187124) (lf 14430150867) (lf 14430150867)) (node (lf 1925327) (lf 972868787232243750) (lf 1925327) (lf 1925327))) (node (node (lf 8043618172539944263818) (lf 16643981323) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 105565330604086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287348809) (lf 8855392018564662329398) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121032793) (lf 7305703361494888349704) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 6125012668180596998164) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1053947875249963072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 810742495758942252) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025179345) (lf 8855419045659984740416) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1187979) (lf 3408215) (lf 7969786158045244817434) (lf 1187979)) (node (lf 12819226795) (lf 98966515908636) (lf 12819226795) (lf 12819226795)) (node (lf 8707854107422429315212) (lf 6863008549512073887796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642313) (lf 8855446078252865290324) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925125) (lf 810733704162213916) (lf 7674728336952530599984) (lf 12147925125)) (node (lf 135801968320663) (lf 1053928081825792028) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530389) (lf 8855419039062914973748) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177905) (lf 1044949471014486096) (lf 16175177905) (lf 16175177905))) (node (node (lf 86321998758028) (lf 1116987273641295883) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581121) (lf 119859250413626) (lf 1581121) (lf 1581121)) (node (lf 1794139) (lf 8855473083357955145782) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 8560226073697495678984) (lf 2023647) (lf 2023647)))) (node (node (node (lf 319495) (lf 3227961) (lf 972858889278324756) (lf 319495)) (node (lf 90068884532267569981440010) (lf 981896874993221643) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 8264961094718503436332) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772475619) (lf 981901273039798344) (lf 15772475619) (lf 15772475619))) (node (node (lf 1140957193) (lf 3473761) (lf 936845484885409824) (lf 1140957193)) (node (lf 132504104607917) (lf 6862963500321660567580) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 8043618184630142189620) (lf 14966972615) (lf 14966972615)) (node (lf 130307900137643) (lf 9150666042126304673878) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14429708439) (lf 12080021515) (lf 7969903274725300846660) (lf 14429708439)) (node (lf 34638576115755) (lf 9150620974244193681436) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641470535) (lf 8855274924974350483510) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 675614713043927048) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 1053941278180196404) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 13690830920) (lf 6644392003) (lf 6644392003)) (node (lf 999920078253867162) (lf 7822338323837052616762) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 8559955859918876213260) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548875) (lf 3244315) (lf 891789696731185164) (lf 548875)) (node (lf 11476967587) (lf 1080963975187660854) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 126458065109076) (lf 13758931077) (lf 13758931077)) (node (lf 12913153249393756454942) (lf 981890277923422272) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1400971) (lf 3227975) (lf 7969741119849947774998) (lf 1400971)) (node (lf 90673421238059478307651620) (lf 1035945571099918422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 954857684640268332) (lf 1679437) (lf 1679437)) (node (lf 57731273482311) (lf 8634031101774372962380) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1812127763) (lf 3359091) (lf 7674737337554715590692) (lf 1812127763)) (node (lf 12550824099) (lf 7084369465202851627036) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069898670284) (lf 1035926877187407924) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1941709) (lf 891794098334777364) (lf 1941709) (lf 1941709))) (node (node (lf 85231410240267290920763402) (lf 14630871130) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 135804653068439) (lf 7896125297933001785398) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 7231862342004387381256) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3260709) (lf 7969786150348663422988) (lf 1597579)) (node (lf 99517413499043) (lf 1116994971498381370) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442438) (lf 128657893703776) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 14967038111) (lf 8634031095177303195712) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 3178833) (lf 882790193923620890) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1053965465221333003) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8634040091381441675308) (lf 112713566560397) (lf 112713566560397)) (node (lf 15504007367) (lf 9150639015030982262860) (lf 15504007367) (lf 15504007367))) (node (node (lf 46732801187861) (lf 3416479) (lf 7674728333653995716650) (lf 46732801187861)) (node (lf 4228309015) (lf 7527136358968959959068) (lf 4228309015) (lf 4228309015)) (node (lf 14698602707) (lf 8634031088580233429044) (lf 14698602707) (lf 14698602707)) (node (lf 1080992568866095278) (lf 936845487368699952) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 18143888236565) (lf 837764092583575563) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 117659958689846) (lf 12953575611) (lf 12953575611)) (node (lf 66526963769429) (lf 8486466144289054965814) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712122584) (lf 7674728314962298044424) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 7305604288900155785236) (lf 10000343173)) (node (lf 127005875364007) (lf 112155286896647) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8043591158634331406380) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709958095056) (lf 8855446067257749012544) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1695889) (lf 3391835) (lf 7969903251635556663322) (lf 1695889)) (node (lf 1564847) (lf 10469572636) (lf 1564847) (lf 1564847)) (node (lf 5436465223) (lf 7822239241346715402292) (lf 5436465223) (lf 5436465223)) (node (lf 16712081641) (lf 8855491114249139077204) (lf 16712081641) (lf 16712081641))) (node (node (lf 117110136348821) (lf 85771235688476) (lf 7969885249331675054128) (lf 117110136348821)) (node (lf 1107986125593821334) (lf 9150503880653881835548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510599237781) (lf 9150593965840568942644) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057856689) (lf 5534653800828964536328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120956816359564) (lf 864790093561856052) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575905) (lf 131953878499386) (lf 4362575905) (lf 4362575905)) (node (lf 12765696389844703002650) (lf 9150666024534118629430) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16510599358) (lf 666609712812425228) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1368199) (lf 3391803) (lf 7969885233938512265236) (lf 1368199)) (node (lf 129205167038635) (lf 1080976070084001868) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 837764093523214380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772442787) (lf 1117009263874179144) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731785) (lf 3359079) (lf 972881979022753824) (lf 2214731785)) (node (lf 1080969475564880044) (lf 8633850931400998748188) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412361) (lf 9150422829054728552500) (lf 53331750412361) (lf 53331750412361)) (node (lf 129207851638955) (lf 8855473103149164445786) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118209782210711) (lf 12214951990) (lf 8560262135479863541828) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 98967589650476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426780905495) (lf 7822284278442500816950) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 7231799291609604079624) (lf 2023651) (lf 2023651))) (node (node (lf 14966579351) (lf 1116991672963498036) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 15033172040) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 8634031091878768312378) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 6272568601973985820684) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 6125057699778824273932) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 864793392096739386) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195727) (lf 1080969471201968192) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 80999653353768227677749252) (lf 3408201) (lf 7305766419586253045782) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1117010364392734806) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1080958476085690412) (lf 42336231399437) (lf 42336231399437)) (node (lf 56631493189671) (lf 8855401037858544992332) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013707411) (lf 3539315) (lf 7674638259462424887334) (lf 12013707411)) (node (lf 3557187605) (lf 8264961085922410414108) (lf 3557187605) (lf 3557187605)) (node (lf 1080987069898670224) (lf 7822338320538517733428) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974507) (lf 765696606900404250) (lf 1974507) (lf 1974507))) (node (node (lf 120407194837147) (lf 15435874315) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 8633995060882726027318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 8191093033839028895752) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7453376395475658784780) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 963875882433953856) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 131956831289446) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332690018337) (lf 8265105220901695832128) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046286980775231620) (lf 3342673) (lf 972862187813208090) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1117015862219309152) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 8855419034664868462636) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 8634040113371674230868) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147925139) (lf 3539325) (lf 7674755355251759988778) (lf 12147925139)) (node (lf 65425170161703) (lf 8265006121918684200988) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 8265105214304626065460) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 891817188078960702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478020867438799962132) (lf 94567328710700) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953575583) (lf 128655075131446) (lf 12953575583) (lf 12953575583)) (node (lf 136903762043093) (lf 8265123229802647207990) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 7453376393276635529224) (lf 1007707) (lf 1007707)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 8559982885914686996500) (lf 11074117765)) (node (lf 1035927981531652230) (lf 119852807815179) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 9150395803058917769260) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181492323) (lf 8855491103254022799424) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 3539291) (lf 936838887815544864) (lf 1302663)) (node (lf 62126769446957) (lf 119857237147676) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 8486322028001467220020) (lf 6375989319) (lf 6375989319)) (node (lf 59930564976683) (lf 8855419057754612645974) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10256632915856606773254) (lf 1008892087766876188) (lf 8191327243009885143088) (lf 10256632915856606773254)) (node (lf 8120623157) (lf 9150539909450900865052) (lf 8120623157) (lf 8120623157)) (node (lf 990910679573217428) (lf 9150666023434607001652) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974965) (lf 7231754255613330292744) (lf 974965) (lf 974965))) (node (node (lf 4228128799) (lf 918833289358835764) (lf 4228128799) (lf 4228128799)) (node (lf 12953567408) (lf 116561118134336) (lf 12953567408) (lf 12953567408)) (node (lf 122610379350171) (lf 8265006138411358617658) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 6493920523659648335884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3522875) (lf 8560289130689348747284) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 963886877818667092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 9150422824656682041388) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906660517) (lf 1080981565829988424) (lf 15906660517) (lf 15906660517))) (node (node (lf 5436088337) (lf 3359083) (lf 909835981346619424) (lf 5436088337)) (node (lf 1080969475564863632) (lf 6862999529118679597084) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192777) (lf 7896071253637961613364) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742797) (lf 9150621011627589025888) (lf 7315742797) (lf 7315742797))) (node (node (lf 14563860617) (lf 12886007872) (lf 8191291226307494019142) (lf 14563860617)) (node (lf 105015911276699) (lf 11543314476) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 8486367065097252634678) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293661) (lf 100064618414134) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 16643981384) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 9150548933142830039098) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 7969732107153134878732) (lf 1335429)) (node (lf 8338730055520019054755) (lf 954865381221548043) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 131955757547606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162911) (lf 8265060184905422045248) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 95117487743109) (lf 3162443) (lf 7674728322658879438870) (lf 95117487743109)) (node (lf 97318390243469) (lf 1053962166686400523) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 8265060173910305767468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13208400238713586106406) (lf 9150566957436944203852) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 14161207443) (lf 3424633) (lf 7305793449980110340134) (lf 14161207443)) (node (lf 99517816152213) (lf 7084387479601361141788) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 8486421107193269551156) (lf 6107603027) (lf 6107603027)) (node (lf 1974479) (lf 114357061681184) (lf 1974479) (lf 1974479))) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 128654940913716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1777753) (lf 8043735279319965663286) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7674593206973476683784) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 8560226075896518934540) (lf 2483101701)) (node (lf 1368103) (lf 1008911878976176192) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 136355548954736) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457315872) (lf 9150548936441364922432) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 385055) (lf 3473749) (lf 6494019610548032061466) (lf 385055)) (node (lf 11879702695) (lf 1080992562758418538) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 9150593961442522431532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 8634058127770183745620) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 10470088732) (lf 8560262121186212380714) (lf 117110136283283)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486623764) (lf 9150548929844295155764) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1657386792259289136) (lf 936859781019861066) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 86322065875085) (lf 1008900880973791243) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 12482838586) (lf 12819325087) (lf 12819325087)) (node (lf 15101272277) (lf 9150566945342316298294) (lf 15101272277) (lf 15101272277)) (node (lf 892989) (lf 8560181037701221892104) (lf 892989) (lf 892989)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 855765297221861396) (lf 13221798021)) (node (lf 58827831894059) (lf 128649974579211) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485861384) (lf 7527091331768779194412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892579) (lf 981896874993221704) (lf 1892579) (lf 1892579))) (node (node (lf 1695903) (lf 3342687) (lf 936839987327189024) (lf 1695903)) (node (lf 106114751783085) (lf 131951865233436) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712335) (lf 837768491569725492) (lf 1712335) (lf 1712335)) (node (lf 13355992207901063725098) (lf 8855473100950141190230) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 84023517546408279781031942) (lf 1116978477548142603) (lf 7674737355146901635140) (lf 84023517546408279781031942)) (node (lf 171531867521078) (lf 9150566931048665137180) (lf 171531867521078) (lf 171531867521078)) (node (lf 1761367) (lf 7896044233139708969014) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 5682263782215928414216) (lf 974947) (lf 974947))) (node (node (lf 6375596059) (lf 981883683873701940) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 126456722931776) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 954865381221662778) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 3309887) (lf 855766396733489174) (lf 79174032212100)) (node (lf 1417261) (lf 1053958868151468043) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 7896071249239915102252) (lf 129206509461699) (lf 129206509461699)) (node (lf 15637979301) (lf 1117012562409111624) (lf 15637979301) (lf 15637979301))) (node (node (lf 14026940557) (lf 3506539) (lf 999913472794427424) (lf 14026940557)) (node (lf 3959873587) (lf 7822230220953321111580) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 8633941016587685855284) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315497005) (lf 9150666053121420951658) (lf 7315497005) (lf 7315497005))) (node (node (lf 14496743572) (lf 1138760) (lf 8191291228506517274698) (lf 14496743572)) (node (lf 104466155454618) (lf 119858310889516) (lf 104466155454618) (lf 104466155454618)) (node (lf 135804250415303) (lf 954863182198407222) (lf 135804250415303) (lf 135804250415303)) (node (lf 958549) (lf 7969687068957837836296) (lf 958549) (lf 958549))) (node (node (lf 1335331) (lf 963870384875814966) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 9150593969139103825978) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 7305604284502109274124) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p40166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122203cc063018a1fcc49387e100f2001c94152ab85d2038a447c0c5255605623fbc0c50fe61fdc49389190fc2223c03b800908311236048848c911301bc15f80e288071f8c494888908054c3e22584f8a61b0cd4945530b8076026a984c2dd241a4a02983c4cd00c60f9421f841a8ffb1ff4062530580c60562981c3eb0d05477e31c91dea6031f9445952ff8fe6031297ec84d25f70f4416e5283a506090a97cc75305e94bde031803f00e94bd61b4839ea5e71f9442852f181de0acc94552ef80c601042288076a5db0f3416e52b58c7213fa945c063254a237441d82410022001c94552a580c61fa440392b4a5334a94123487d920221f2946c75305e11fd6062928d03f91f5600b80c50fea1f52421c8dd10854a560479298912b220444a481391ba204a3edc7db0189063e1b480c5252a063a8efc0c509fe477c3f952eba59207e2974c0cb05d91fc63f287f0a5cf043c0ab426386d2098a972c5210c0e173a93bc06f24ed4b8e043826290df24bc43752e180c603bc0ea81f902ae4b7e4018826a5bb167c32652db82ea0d3296cc0fd053e0bb296bc12f1c5d4b0e04580fd053e4b0a96ac2bf04a14b4e3e0891d125e24b2968c39b07b11f7e3ef88c0a4ef0afc93b48cf925e233a48fc921123d1fee3fd80c4917724bc45d520b82860c8a41fc83f24160b62495c92b0f814b3e26f80e2908303143fa8840a59b249c41f52cb923220da964c8270fcb24643f252c780ca0314955815ea58b03e4062486d927221b23f7c9290fdd49f693e82daa3871db43e091c3121d24c649887c0a587015c05752bd906a4aa64948840a54b4aa441b483380ce4af23edc7f3124e1fb23e9c83310761f4c3ed87e111264a92960c7f701894a969528078a57f246444752bd840e090a95dc3e50ada108295ccc3b04ba2f3a95bc05123ad4ad603a800502ad4ace02891e2909f025c16c87ef1252213a958c09109b2038a957d2ab01894a9e95380c49007246440152ad81ea0f4493f52ab90064aa648c87f6a54f1fe4901815690ab1f6c42a52a58012106a400c92710014a8e032803f01de49ee03a80c524f61f82408c90110214a861fe8688a53f483416c5287a50e20ca94ec1db02ad4a6e4938832901b24a44065299841e09f2445c92711154a5e0629295901a1fd649487f483f71f4c41181faa527019c1e8824103f220cc4938822a52307e4947c0c5251b49ec41141a7811a069a402c805120220e2945c15700ea4a264009287924e1f828fcc09123f14a163ed883a91f324bc47c5283907603143ed87fa835702340d55281840e09020d5c11b035549fe16c927d818a213493dc9270fe549e603782cb24ef0834128527580de0b2c106825292131cec3eec7dd121149ce0108035047949c602991d6a4df0404178526d811a06aa935c5b309ee1b1c90f52698b6e1eba933c21704321dea3efc7df124949960b4834ea4c7028c26452618f0a1b143d4525f831a06da92ec6f30f89216e497885aa4b7050c92c45718f16105c2b8525986020c8a92bc7970f5d49568fe8036a4a71e542de87aea4a3050c927c3030645493631e924b917624bc4715249828a0722923c5270b7249162ff81450aad490e181924182960c8a91fc5f30f892446488876ca47b206c45ec921117923364668939102d48ee090877aa47323544758874a46f22e491ac939119948ce2b888b9118b24e4462523186fe0e04187827690bb248442e522f85d60b8c071522b8c0248aa916c21d059209da915c0a3039548a61638274a44f0b1413b52258bfa1c3c20584bea4471c14910c5f308f612fa90fc7a90c7a146648f892111c9143e28780cf0a3148763bf85a30a3a14f290dc01d0066104a90cc211041e0e0a90bc37f07064856047820f058e09da909c3af06fd166e1f8859aa423024427083f10919483e9078fc3087a3eea907d2091f8e11047dc520d9066482e493884c90f3249c43c520988a610ec7df520780e210ac3cf8428a40b2244901c90110091a8e21586a30d561dea900c303064147fe06a80db006d47f610882130ef547ee03884e1085147e6271848ca3ef13ac07151f5823214e28f9c5f9098947c63b787750b2d00060048001087a10648f084faa3df1e4c3d848d9924e23628f6c5f9099147ae38987c4a3d31e443d751e789ba145a8f2c06b020201fa8f1c06b00fd478644591df924e22ba117c137045e00da2cdc09109c212122cac59b0ee216528eec4db23b701c41f4842aa3b3136c28b51d780d6040c03f51d580d6136c21551d389b610a28e8c5310a661de419091cf847608cc01b51cd8e26472e30087c4a3931edc23386f7238f17348e2c7c1119a470e49c892aa3830b2413c51bf842a09d28dec7b70dee119c36f51bb851e46e63e08849121624ca8dbc713236b17e43e251b38f6e119c2e951b18d7246728d7c12303493b1e8d78ec70b4a3b6a8d7c5a90b5e3ae28d6d1ad070e0e4c59451ad967a0e346ed51ab8a5614b401b51a7a34e46a637c8c3aa34f2e1c8d2c2371741468e37e91a185ae1d028cfc7b905fe0e741c3836ca33b08541628258a3371edc30385210b9946262d384f12311466637d849ca32f464c1ac9195976616a45d7519397b216a45ee519186b22ee28c7ce3f1ca2169c70c518d85ae1bf414747a98efa1ea28c5c4f309ee3a928c4c41708b5) (q (ReplayFast.packedGroup 6 0x1ad635786b50ef54eae38882aaa75317fc3e253a787ea0fcc3bd53a5896a1f120c7c0870572063a420c08705720da442053a3a50e090a9d0d2bb08254e7e26d842aa73b080497b928704814e6e274842aa7330c0419053978c024cba97cc10525f14e562a987c4a72701b40f680e2a7234a6c9bd538f8f3618743e7538d8fd622dc27f538b8e0a1bc29c4c70523954e1e1988156a70b0cc498a53838036478a9c0c6610d054cee15b8207010e019c96087fb2596210c99d482f90d220ba9bfc2c30e960bc29bec2c301c54dee1969314a6f30fa4353842aa6ef1d443e2537581ce00ec03a53738b8e064a9b8c5fd0f894dbe3f1882d044d4db638682aaa6d70eb4071536985424ca29b3c2c103e24c729b2c70b239547de0f891f6a6c71c2c3e253618e0e0aaa9afc11302e14cc602f8412904b07b403693308fdf1fbc412535da6920db29adc243002a106a9acc3e908514d5e1a2833d0ef547de16791f6a6a3139c9a85355900a091a9a9d2c900f94d462c6842ea6174c2c98a534f86624a729a6c6730ef54d2e17e836ca69321b4495534787d215ec214534587d2104a9a1c45500f94d0603b800908314cfe2b6815ea67b21dc3b6533b8482099c194836307894ce63f28076a66f13a48ed53358bf61f127f8c3311fe14c5e1f0841aa61f22143e0530b907221a41ae530989d2038a982c33125ff4c54402929c909f1f9403e44b781fe12dc059483f850a0ac4043884f000e20fa978c70705514bb60438281040620fa95dc3ef07da1dea95ac07525124a72951c2cf07894a7e48b88e90c794a6694287e900e94a4e4558916a507147c907c3ff0a790d46965931486930d243b98350a413019c94f519981ea4a4a41fc2b1107d213e041884e8137020c04d518f80ce4a0a8c6c06725311a8e03886a2927303bc98b493785664c223e9c0690fa524d60ea92a28003133c000422f828e08ba131c08704c524ce079930e925f134495a492d856a4bb2494c4d52575249e35f920e9243464c8c7407f80e201fa48cc1d5260924560ea92f09223020c985490b88aa482203ac06300e901ee031807a80ef018c03b407d80c601f236fc7b50dbd1b863da86e08dbb1ed436e46db8f6a1b6a2e8c7b70ba117363db85cc8483019c1204265810e09920c8c0850321064e0428192883b01a420e441b80d2106a04bc083012d11b6044846c883301a420c442180d2108220fc069083d091603382448493019c124424380ce090a123c067048d057e032815e82b301940ac415b80ca056a0aec06502b9055e032815688d70224235409981060262480c4f523310c763c0831c8a871dfc2a145418efe150229fc77f0a7d099e043826688df0224237436d8f720db22e9c7b70ba5173e3db85ce86e71ee41b943718f720dc21b7c7b906dd14f63bf853c91fb0e448c648f792422442464c92111912266490889890c7248443148eb925e2452452c92f1149211e4978846903324bc40c47d792321f5a433c91910cd1ffe48c87fe913f249c97f47d1924e1f42443c927113d2216443888490ef221c43b4861910e2182425c88710952086443882091d323ac47448d591d62352465c8eb1195230647588c0915723ac455489d91d6227240fc8eb103d23c648588fc91df242c47848a9921622a244dc90b11351f6649c87d891bf24e447b48dd927223ba440c88111bd22de44088b68cbb237432e48f591ba23d2435c8dd10d520c646e883091b7240446d4869920221a2414c901105120b6494882c8f8324dc3e04917926a1f0248ac92d0f81244e49987c08edb245c3b6490f922a1db2476c9130ed91f66487876c8cbb23b432e40178fb2005a3ebc7d7002d1f463e88016a5d703bc03192eaa6670da40ee82b9073d4c560339314a53b043c032929ca49317fc92452d580de4b52972c7b725c949a63ca9268a45b023c9165227811e489a914c08f2451474e03891d2a3b3040c8ec44858122121205bc08b016d02ce04580b2a36301bc8d8425180de0942243c091090d122e048848a84b301bc12c425580de0952129c06f04a5095e037825684fb023c13e4275811e09d213bc08f04ed09e60478278a37f023c8df427b811e09ea215c071085505c603681708163022c05840af811602ba05ac08b016946be04691ae834b02340d241a3811a068a0d4c08d035110b6038842c885f01c4217442980e210a28fdc3f123f54676037919ca6630b3c967483f907e0992997c70f0f894bae9758074a65b19b401b532b8e0a1f12424c90b10914ca633086f0a64f0ad407a83cd05b14bd602680fb23c54b9e0ee8067066a4b9a218c07108614a2e401887a90ff237443f528181e24a2a41dc2bb00ce077497a88372501204e409883aa58b0cc49454837906e246443d508d865a0cbc84648a39102228a405c92710154a7e940825d253d1fce1988ba683f703d404492c50c7607ec3f95325822a00da8f2c05123c94c8e2758888a643058409251c18ea6040415f83d905e9210642082668ff3023c8e045cb8b96470a062c7f901894b1626692c4a63f009c00f807ea63b041474ac4dd01c51f6e2b68e9481371f6c04d531b88ce2fb298cc88b0fc12236406888ca613018c98452dfa5be07f298bc06300ea001c1205299a532031298ac2b725014c4e0829310914324a44505311811e0af407144898122) (ReplayFast.packedGroup 6 0x4b440c2893b06ae251c4eac32712af47941ee493b85fe1df43dc838d031a49723e8c08b011a147c2d7853f0a4b42dc0da90028a470344015817122721df44f389730f7205540458081011e00b404681732a160e6c3cd9511131e255c293814b06261dec32a89d529e20bfc3c483571276251c4f2838d031a0dbc85b8f7f2006431443881f5007601d443188f70fc20ce42918525040e1f42a78c77d0f72252c4e6838d031a0bf492ec36f10ee49743e049d593aa28142d989f893ab0d5c4f285b313a9255e093877d0f721f1437994f12a0e0bfca8a951312ad54563be87b90b5e544c4a854f18de61df43dc9515129627f41c694f0aa2b0bfc4a186f30efa1ee4a89c38d031a4d241b755118c3a1932a86c091011e1be4a86550f8a2e1312a85c7c507b21bcca85814b13a1542e068802b02e244e4a7d81270efa279c4b987b92a16252c4fe89f5071a063428f8917103e23540db85cf03ee18143268a04aa1751943be87b9071a0d6451a851f271e5414a1454fb94060d6451d546586b2253289cc091011a14bc2f549e7aa1651943be802b01a253ec0b8924712e6035406980230122022c047808d27d6540c0e381cb024e050c2fa89e713fa28144fd8a030a3e16bc29f88c1227254369948a0c93cf1df43dc8091011e0bfc3c4835713b6275c4f289e30a3e16bc29f88b911821f6489c86550de2279a89cc7b90122023c04686f708ce44e48678365122d542e045808d2a131f0c0e5550793fa16bc5025505946a16bc51f5503811602342fd81ca93a327444fa835b139927461ac835713a15406a7f85af146a0e744fe54ff947e0e74502546580560344a7d817128ca26a2a7ec7df0a7d53ee045808d29f305d40e354f7836a06bc80054f585a21cf2a79c5af29e3147ca14d429126153bea33853ca9db1874328874d07b953ae82581b51ff553a60d781b11fb1404e0d99012a9cf0b1410a8252a9cb0afca6e54e380b202ca8edc1690a4e15542cb859909ce476a9aec6f904ba4d7210dc21b043a1deaa70c77b043a0e0aa6fc08705621feaa6ec20d04a5536e0828514a9b3043c44754d7890e1234a6ac5f3290d534e04484d5113d534615d81e52581533e07580f51ea5088e1008222a99b07a41bc81a2a99713a421754c9857a0a5ca63c20f04e95316297942ca98752c4071808d0705530624984911fb552fe3ee8922a7a74f4c20c54bd899e10fc9e9841ea9770fd4357842aa97310fc20f54b78b9211aaa5ac2c10789025e3f88096a96723a448b54b1811e0b1c07154af8bea0732a56c10b021e3f32a55c4bb01661c3428a488f80ca223aa54c05f006d529e33494a58f421dea41bc8370749528e05282a8a9430ac4101828104c94c7e07080cf263e094aa4fc1e7023605c2a4ec57b09ce10baa3cc4e128f14abe0ea92af02b9526e0f48379058e0f12a4cc3792451525e15182f781fa02ca177c2f7019a0bbaa4ac3a906120df2a49c5130c9d4d9e9b383dca8eb17dca3a5367a6ce194aa48c5fb28ed523e59183931ba5423e197908ea91b14742d0853ea91717dc3e254898f2e502aa43c52f0bcd521608a81a2903320644715483846e0c82a40c7c110ee0dc2a3fc5290aa951f62fa9414a8f703fc28a547987e210aaa3bc7110f8951d6329864d07ba4d9c1ec54738e121d52a38c9130fba1d02a37c0ff016551b602c84af28d70fac20954698eee1a22a33c8c1122d51963ca87aea8c71b3c34154618be214a42ab545f86060e0aa2ec5290ab5516e11b8324a8b30c0c1925457846e0c9aa2ac40b0ab5514e37c94519256237c36f544f82d251363d1859ca8971e8c1a654498a4e1562a23d1b90525511648988f10dc1510e3ba86850d06017c1f68412a883149c2ab543f86020c92a1ec40b0d1150ee3d18169069950e61378382a86f17cc23d85e4a86b17d4a165433903e245aa18c8e30c7950be3d181690b72165aa16c19d0bcd50ae3328036a85322f429f5427846e48029ddc6652775509646f892aa84714a42f254218bde1f12a0fc5f9265550762fc9414a5570b84955541b8e421c7c07194198a1a193aa0bc72101c5505638487c4a8270b3c3975411825e06eaa07c6e30f89503617383dca8171b3c3d6540985ce0f6aa03c92b05fa21b41b952d3a5a61ea2a02c8a911a5500e181837ca8030bf41b953ff85924ff61078276a7ef022404193f6a7f7053c19353f9923e23ea9fbc4f5093d446e3e5837ea1330214041839303ee06e2846d099211a0cc488d53f58e0e1f129f9c4e50e5d4fc628f85d2903b22a440e53ef80ce224c95f92852582003412153ed803a08f29f5c6012456038c04581caa7d317cc2f5469d8d3a23b647788ec8fdf07e43f78096a7cf016405853e586d20e9a9f1c489091a0fac8f653e187ca11149ea53df80ca15b4494920502bd4f7615a83cd073d4f6e02080f108a201da9ecc5fb039d4f5e020843927ab106c9e9d31900ed4f4602680b0a79f0b0c3a693cd89be1cba84cd08d21314f2e29785e4a793079c08d81a2a78f1c4c26353c58bbe46ba9e1c32f02ad4f06090830303454efe08093bd80a6478a9ddc663006d4ee60f0833502ad4ede29785ef0c2a17929dac1710afa0612994c70326514ece0d181a7024617929d8c2f101c2144a9d7c55f0c214cb6337932ca75b4eb426884d722e14eb68bf84cf22e5))) (q (ReplayFast.packedGroup 6 0x8a4e1c6010989008e06a80d301a2008c045808d0396071c9f585f5024e050c1ab89c28dab1bfc36a49878c660e2c3be87b901160234a86894b147e541c4fe89171182072c0e385f5024e261a51fc08b011a28262ff81ca93f717f499549f593f2266c3be808b011e27d24fcc091011e4ca2291c9630002148a4fac38b0f721be49a489f48a470e2c3be87b90a461f0443b896f0122023c994877d0116266c4fac2ff071609740408373065e3fbc0d8907c93af02440479329133527363bb83208a47024404793290a4521ce2f789cc83eb1c2c4eb412983ea04a41b488728933022c04782e7093127a62fb85b52881279e82c81b11fa127963be808093b71f0441081ba90e7022c04688730251275e048808b0a0e13124e8c25d03e92736048808d0c3217a20fac08f03ea27340d881b320b927360fa808b011e3f540d79008938b1afc34246d58122023c37c86d493870e2c3dc877d13ca275c4ed89e30dfe53ca4dec4670db526b623385cc931f147c29f49878a7e147c5014909812202342f889089187218446149098a5217aa439c873066a410c83c81b51fd10006000802b01a224240b846a18d421dea484d253135121ce045808d2152411c0da8ff68cbb13b4292c9130fba1ce228ac7b9011e02341b98f172691126638682a888d31be412e83730dba026e47888728093034c06382f0802f2424489400193ce25cc01580d102e2005c024839b1286000404d8469031a14941ec94fa88d30344015817112860e6c3be80d3018e022c047808d0f364e3c3e7857d08d20bcc24c85fd2a02431c8629003216e0a141e689b4893353fc1c687b901aa031c045808d0a2a263c24c839d149626d427a80952001126650889ad13ea0b5c27a89c288d30e6c06980c705e20f5a04dc04925a2026a0fac08b011e02347fc90ab036a412204dc00112e60344015817113ce01244a1838d07361df43dc8525271e1c6c38b94fb29fe063404d839d148e290424c89b48137023c04689ad13ea28340fb825d21550006069802d0116005c3e1808f0552197412881f50e6209fc068802b02e225cc4f3804912860e6c2af879b0a4a4e3c3e7871729f616342be874d0e9606340008a0d073a291a000d4ff130e022c046846908ce263c2fe9501217a42dc865900321a2435403382bb03ae03a4000809a931f28cc1ce89fa930f024404690cf216618ec866465d81a200ac0b8801700920e6c3cd87cf0b0e19723e8c4d327c119763e1808f01160aac06a80d3012200ac0169329046e1cbc189865f0ef5126632b86f904ba0dc6a1286dc8093279c024894283eb1f0c045808f05ce0aa2040c7b907164d72024c049002e1df44f389730f7200ac0688171071a1494040817302ea0f740fa871705ce0dc424c818d0fa228344d6950d0cb91f460c6838d05fe0dbc43888bd20161f440a5898689331ee45018aa1137a0bfc9ae41f5824e0f7416885250efa12644c7838d0efa1ee40c689c503ea052c2fe88630f8221dc1b782ff05fa27320fac18d078e022c015801b011a054c18a89d1140a541c85b8f7f200607d401d925c93a306341c682ff06de21c445e89930fa2261a4e2c18d071a284455882ff06ae0dbc4f48871029622f43e88a80893314941c687b90c3a17dc2fc865109da270c5088aa905fe063424c49c390c6251e489893b8fba1cf224cc38d0f720dbc43a8877103e23543e081bb10c6126455448638122023c37a86fb0dab4ca45354499950229bc24c93f086e31a444c9408181a200ac0b8897306e20204292838d0efa1ee43e0887706de06344c746918b7653b232ec25d29011496048808d06710dc600b87c306e21974045808f05521c5c292465d80920dc438b82e70a4b258c291c6f913350dc600b87c30122022c047837105524ca41f3c3e7157e1bf44e143e78dea1be44e24371802e1f0c06980c70116023c17882ab046e417a024c96f13ce519406880d3078a005c4f38973005605c4048808d009253ec19cc52f0c4a17b2094c08b011a24eca754049871a0bfc01580d102e20244045808d031a3fec864836f10e222f41ac89d1009216ec2fb85f90a4a28d451981270a3e125c2a04049811602347fd8a3f215a06d4825817502961f4451a401781a200ac0b88523002e034c1e285830afa1f3a00bc9e7128625cc01580d10a4605d4040894702e216e42dd859f0efa1ee40aa80d5018e0244045838d031a0f641cd80170a2e0dbc43b80490f821e243798a11098a53c2040c2f905fe0bf419189cc80931df4048808b10e221dc48f88bd0f821ea437984c500922a04531928314dd012636386fb14a1005e0c6838d0f721c5c38d837105fe1e241b7887110ea21dc43188d50672019c45e891f0efa02043e087a9130e147c9f888f70a7a14fc1f3820b0daa1a4402481290cba005a1b8c77d0f7227f44fc8a0d1412498448e886f119e23ac1b886d727e1417e4b7900b86ae25a24a3c02b01a205c489c898e8a47034401581712272148c4c7493ba9d2417c0d9900a8a47034401581710a4651044f3897301a624ec1e28525271e251a292c02b01a205c42928359271e5412292c52528c924ee068802b02e2544449d54eba9d642b2a78c6fb13f549761ae807510d61fa249dc0d1005605c4291944113ce25cc49d89479296541c292c18d0116023429290549277) (q (ReplayFast.packedGroup 6 0xf2416e4495815e472c05944698b92064a232c53108c70fe43bd4261856e09220c5c5c7035a0d8c0c681a71ef90626208805b0d1104b63c287890f061df4234938f0c3a0b3c0968189031616d41308e01145628a46b38df10e561c8c1e180e31c06378c2d8846308ca502c6f444658ec21d7437b89fc88c728ac51480e31bb60e448d6838f18ea33b4050864f06025194284852f19624eda130c4690efa1e243c2938f025a18740c4818b059e0eec1df8dc71422283c6bd872b01c609841c88393071e31ac58d8cdb014210060a181ce84c311a43be87890f0a4e3c096861d0312062c1dd82cf14220efc5078dc70e56038c130940b1b3109866fa875d0ebe1bdca35892b11be4faa0c5c5f90bf617bc0c583bb1bea2c6c6bd8d991b7a0e4ca35418b9c0237a46fd91ad0e4651ac7014189a19e0ebc6b3412d88d24e3c3c48363025a0e340c485fb16360ecc8d64189825a0e341c38463071611a430e938f0f0a1e240c5818923d632220c4c2cf219e0edc6e38a0f0e5606220c5c12d070e11a49c78789031636641d98e2483171e24234938f025a0e1c2da82610f7e1e143b0875f031623ec45e84010b62483a231d50312b910066c483b31c2d09866d383b31c61062e30e93e11496433c4de8df4825b0d8c234938f059e18743c287891dbe04b46fa83c304c22aec55c8efd0e4e10040c58b64880311a49c782cf0f0a098455d8789025a37d41e18ab91dfa1c9c0718edf1dde0e6c30e87630ec21d743be818d06de21c443a8877117a23543e085d308c616d4765840128163aa2231c7850ec217dc2fc8ecb1d52125429e85b11d0d0986234938f0f121e140968df507863b7c1b1839b0ec61d843ae877d0e561c8c779826116d206341b7887110ea21dc45e88d50f82174c23185f70bf23b3c75684950a7a16c47444463a71e0b3c55e8abf01c618743b085b51d9e1004a058eac8803125496e853c84c34e3c167872b0e462af455f861d031717eca75864e825b3b7c234861d0f121df40968dbd28d636642fc85bb0c9906262fc940b01c504b676f8469271e0b3c1cd861d0f0a1d8c3b0875d0ebe1df41e194ed0bee17e42fd948114da2d7477194f10e564d745518aa9154e3a7407186f701ca1f04495891710ee237c460836d06de1b6c130825f0312062c232846325821f5c200812d0a814d762fc8a6d0ec61d749ae94e90f861b4c1b1946b14de038c32880ff020a0aa4156823104f953c6777946b1d5153b6234861d1dc61932536ca6d28d62a92a75c0e301fe5192a74ccb728d6328aa40cec128d63a42a32c1cb27b204549364ee38b7611a25aecb5d28d62d3276fc4691daf17bc74bc5bb2a2137d66e387231b9532c63bd8a9589ca1ba41fc84868b6b16d4a8844698f0a1e1c3c487831b662a4c54a8edf08d23b5c30c87cf219e0e6c1e083c307761cac3918e3d1bea038c77183870bde1e1c3be8cb10dee3a5ca05c5090c9d32c63b1875d0ebe1f04495887711be0dbc36d818708c217a2234c7850f0e3b7c3c48db30efa502c71e846907360f041e183bb1bea0e1c54a8a930e561c8c0718ee30ec61d743af935d196251ac74b871328c951ae3ae875f08ce1bdc48988f10db52d6643a88d50b9d11a63c3875f0ec21e0c3b187890f0a502c71e8edf152a2a4c6d9877d0f9e181431186210e5a1c8c07184691bea0c2477185c7152a2a4c1be837f04b6061c5ac8e97236646f4915c8f111a52d66071850916b209dc052871324552d66126834a88d33b8c1c391c91d2e51943898cb116b211a2a32c5091dc6171c5ac846919620294915d3e323e52d660c3818d24562d62a05cdb31cab0ecc1ec4a4ba7c24e3c1678a491caa292c6bd872b0e460f0c1dd80e31cae376c36d86dd08ce118412e8e25191217e428480a50e2613129f0d38f27d60ecc72a8e470e464edc9f08e56a7d7371c6de8723276e372c9f0c4610db54e8e0378253005a038a466c8cd03714d263c287a8a65f1bfc24e525d8a4e44e63d1877aa20705a43d190cca1ab17ec32750cf8f3a0ecc3e750cd8a5e1794a3c859ca19724143a050ab873242aa864c7c3217b072c0e48055016542ce23d84c6a15b1a14341805f28d542ae37f809520fb244c45484a2a0f30c1c09f832492034a4c480505f8cae1b6a82ec5bf28c1412e02c80b69337008c825905d13361e4482f499b8122022c04786f30dea0aa415593691335417e82587ad12de26643c6897305fe008c3dc8091011600ac047802d26521c44821899b05560c4c4b486570ce61dec3c083890a36470a82ec4991345412e4d480232086417a824c0232087022c0478711046e0aaa805c5c10f5d40264758ffb8eca14fa7f7d3a300ed3fa63da8717144d008e01189729eff0cbc8814f17918a15ca558c5fd265d298e3c686572385008e0118a6313512a863c8940a94d713cc39c4a63818e1e443d68a41a6fe0f7251fc6fd141b13dc2924a0981aa031c502c7490a2d280e27a929e93fb0ffca774987a96618fa4a5d4672919148e3c885158b861eba011c9630a46008c4c3894b140a14544398a028a2b54341c5877d0f7224ac46f818d2a1a0e2c4fc8a0d04ba14544fac7690db907d62fc81f4930f258c2918001004627d44a14023aa06281451f8022921f243c460853c8a47258c045808d0a46261c50485231285261e4c389430c66) (ReplayFast.packedGroup 6 0x2a7c512895b0dca1b7c4dc848f0f021bcc042808309ea244c4d989bf1e0a432407f8f1a944b1b7c4dc87c3010a020c0dd8127025e29fc294855720ba167c47f89bb89ea18f240ec6df010a022430288d30ba22a7c4dc86f31039234e36f89b90f861bcc044808311a622a49fb849f11fe13b44dd8652937f1b7c4dc86f3033a18644d793f711fd26ce38380850106021c3db87b9153e28940ce8f19053a3c1240ed3f70dcb186447f464b92ce26fc40e86e50dbe26e43e186f30112020c4d793f7093e23fc27689b30c9526be45489ae903b1c0c36f89b90de6256c5228a6911fe4fdc40e909894d31f0c32689bb8dbe26e437985bf137629fa372c9b9091e1f0c372819d0bce17a43bc853507061b9c4e3c4e5090d1b9638186df0dca23fc4dc87810f861bcc042808901062a7c52287b7071e244c48b88a911aa127c9f884ed14fe16fc32546e58dbe1cc44dc848f0de618cc27a93f7115229a437289c694d31e0454f8a450f6e0e3c48949c78112020c04386e30e4e44dca3d9024937f259c36f89b90de626fc47f84f527ee22a4455890d138e26be3798a69135e1c1c5124a698f021ee41c48912935f29a41c48395135d29a63c086f312261ee43818a2494bf1dcc1be49c7875e1bcca7a83da928b0e5c1ca895b0e0e25124dfc9670f8619344d9c6df13721bcc2df89b30e0626ee52f8089010613cc1ff849f114e22f490e85bb152126ce3818a7e93571ea448f88a691ff1c0c55746dfa84a0e241c786f3137229a404480870e2226cc4d783af135626ec47f86de937718140428089115623549fb85d1137e18644dd49aba19e1f3c4d5879106ae271aac5c19d2ac5514e3b99212a84b1bcc04480870dbe1bcc3da8781284929a63da87810112021c1ca945293731e043798089010e1c0c388870f14d226e43da839528a10a468dc8290ab130c241a54997932e561e36692dcab0b0afc12b47f78fee000c00793d2ab070cc4ab855818eee1af2abfc6610e061a12abec3e100820cc403d87e111164a6c20d80c3048d4a6694c8246aa4f549c3d449f7866227daabdd28900ed55e63bc834eaaef0c0c1bf5575a6be0612ab9c0ff01694c9e1409326a7ab139416486ed0e5d1f4e9ea87d2aae308041204261840e0982ab7c79b0a5e18942c9556d8c4a521aa47c05b02a542dea478387071a2cc2809cca90dfa3b3a801d003202642daab5c5f70aad55a621f953a924f2fdc3608bf08417082c493556782020bd2a8cc383052e485a485c20b1f8e242c7e4420baa32082a04bc03b012d26f609189bcaacb20140ae53d181f64f42ab1c5290bcd55863bd92bb2abf19ac01b446b87c6124423547ef817e02e40d88289008a1fbaaaec6a72735489e10a9226812f039c04b8074aab703bc03a555984de0a9aaabc2bf04a5555602c80aeaaa7008421455518c02073aa97c06d2a5e10e421f909eaa9f17f42ad554d88663f12aa5c51f0a79552645d88e30c8152cea598640aa8f17840d255458c921f12aa1c1d501ea223aa6fc23d0d114b8e971884329bd550629c877aa00706d40d79002aa7f078ca9ec56d02b154eea9d844b08a245e2a9dd15f08ae4592a9cc029003217cc2a68412aa6f17cc26241338f460d4a021c043036604ca3ffc7ff101d54d634195338eea156aa98cf851f1210cc7c3552f80da01ac7b7952d88663dcaa7fc43d29fd54ae19a8914aa53197c3415527a97e1cfaa92c25d233d1f7e3ef87a8aa471de43b9859caa4303c4159889f111e1f840028074aa3f11042268faaaa3b54748b0845922c95476227845122f9546e21c8445088645baa8cc443087e11148c25517840e463a419c2b71065476e3d191daaa2b3efc21a8fb4aa271c343e2550d8f221ec2a85c1d503f93f067e084971eb92a9e0ce8aa69c631e747185507a1e210fc879420b8416115422b917c841745d422c91788413082c10487d8aa0b1f6448d550191224afc90192c100160562a7fc4371f5d53ee32f8684a9e71dd43b78598a9e31b4432f86888e9f0364064874f0e220bc2986c2bb261953b62fe9440a9d707547e554e9807649ea7ffcfff216206cc8074fff836a06bc7ff54558a4e17f4a2a54d98d961e7c6fa5481866a0aec957546b8e2602b426453eb83b653627b0c15302f53bf63cd8efc9ebf3d4c7b08f4d03623d7a7a9d3eb1ea606cc7ba53eb836a06bc7a853e18e161c0424353dda496150a9eac015000e4f529ebc12702f5378e6f192dca6bb1c2434144038082100c03b53398a3a15c26f1d3391bc54d063859370a673267c4c852dd8f221eb24cfc6cf12fa13dc4cf52918a3a14f2907c7971bf546b61f093d69dfb01c403685270b31378e6f191e89ddf0924402815e9dc71e5c3d64edf8bea06740e44ecb875e0f6a754c5f50f8938c6037806d07760c241a94e018e2208dca3483209bf701bc0368301069d378e3c8859f0b8216f43d686cd1bc537d6038806f1bd3197c35e4de392fa26444c48983132a376e28e88e18ae218f446288e09b8f1b344ca4b6981b603245024b6580de01b41d9834896bb007c1284abd8fce224421f93409577075c9ee4ab98566463a3e9c7d304852aa613e8aa786120dfa551c5f5039d29b627c8a4ba67222ca515d1ff085528a62578a1187d612124fec1d707964a420c8c10d036606424dec5df24d9257693382508faf)))) (q (q (ReplayFast.packedGroup 6 0x84058476984b6087475484610e365884b1387c50bb61da49da958b1a5d4ed6aac96310f024ed41ad9632a76b38b4ae98e1a8ed3570c3b493b52b4a35529dad61f0ed24f9466c47698efe587c38d825b08c253449da8769288a2d3a3b4c7690dee389caebc3551b354ed6aeb93b51a49534638d961f04b61184b1b94d106b62cbcb168b38a9a3534457c5637ac3e096c23096370ed21bdc1ad83571ad958deb0f825b08c258d49da8393171d58d66798359199958ce74995d31d9958c6aca8d172ba634b2aa4d5490a8558be1ad8be0ac5b1dfcae9838f1599511659f8b67071e574a3b4c77f072e04bca2287670ed158ae32f86cb0d094ed637b877f276958a629b81a10bcd589e1d787c50f9e176ca29562589b2121ab11c093055958863c8947b0f8a0dd42ec8cb0ac3f0eec3ce87ceaba71bdcae95467a8ce150aaddc4f12965528e18494a6a8d70fc42708486843b17cc10e89450963087452f83bf043a48fc3e284b105520aac11c8a5f046256ec04894a308e200dc18891e5070651ac08d817aac3b0d546d4561b86aa2c7252fca5f0f9d58661be81e90349528e16792ab2946038ab0bd23d291958563cd877aac272474467919aac23136428b55ed819a033caf6560f871a2beab06c3571591582e1ab8bb6ac13123426c84c8ab7b04e49905569ab7a396228cc5190f514c9604885550aae0fac9924b07aad22c1ab03c7b71de95816b028cdf070e33c2b02c38f0712374266cccd919fd48e691c83728ed31ed43bf8931288a217445e86550ed1580e15e827cac03233ca1855ff871e0e246ee55fd86b60d5c6b755fb86ae35caaddc0292b7557e62988036843b472c10e4cfd86b233f2afbcd33199f33d41ac8cceabb7576c67d55f586b2334aaddc0db091926ce27687388dc326cc3ac875b0dc248ac2e949b39256511491a89b2843b56ec10e55f38f3a0d2a981c3f92605087610e95f1859209f210ec21d041e1a2425587c4abdf08741078684abdb09f401a848cabd72c141c98cfcabd31b049a455e78d8e1ea2af2c34d2bc7079c08d81a4abc30d6c71647698ed20c742a095df84424a82aeec3551b9d576e1ac8cd4abb30d6466d53e586b64f92ad2c3bb2b4952f61d794bcabaf2c2c1c98d02a7ef4fdc59d55298d9a54a2aeac4f7296523e647c89050e71574e32b9444aba3041417a55cf87720d32ae6c397071e2cf2ae5cbe306aa2ee2addc4e52b7539962d485b31cc95726a6785a31a6d242e299877a8417082c48555c78a3e4fc491b853cab8b14cc0b6944cab7756ec91f848d07f20fdcae287730f920dfaae2c77b06ea1f3a6d2c3551b49570e3e795c18ee60dfaadfc3551b6956f61ad8c3cab7748fc2468033034a079c065802102a6478c0bd55b98b5e150aabad575030550061c4940094270d54509530fa61e0f4aadbc4170d3556d647b88fb0dc156ce1078688ab6304bca46551d8dea5472ad7c5a1025e07dcaa4948cab5b167c3d755ab86aa3702ad4c5ad0b4239d2ad3c357161d4f7e1ad93deab4b3964ad1c3551b99568658483931a01567e207959d84721a22ac5d58b1c5d566e72b959986aa372aacbcb6d025e3b4aacac77d0efe34caac9c05f055956461ad8e4c964b0e241cb8b24ab1f0d5c6e052af80ca4abaa22c7b5288956360fb94b2ab170d6c768557d8b5a16bc7455569872e0e3c59d53c3a78633741c68af8aab355641cb838f1661556657f839319e92c1e583839319fd551e2cf956f28c9547627b94709d6f39ac2d38eb6aa3716b42d08e0ca9ff2c2ca68c35915e9533e2d685a11a1120660fb8641103206daa62c215058a09f2a5ec7cf0f324f52a55c0cd019609f401881a2a8f71e443e7546b822a054aa32c5ad0b5e168473c545199fe355466cc35919b150b66808cdb06b2355a591c389072e2c8aa03c3890f72501aa12c389072e0e3c58f53f786b62daa4edc77f072e04bc4ed53e59cb24f7e1ab8d7899d71ee43da8ceaa78b16bc2d08d3ea7870e4c1c38af6a76b1ed4a2853478b5a16bc68a528d8a3a298a940cccb06b23452536c0f314d9497e2fd9464a45b07bc9da418f83ba063a420c1dd1081476e21c957c957b03cc55e47d7856a1f5a8dfc06729a144de07994bca26b16e48ed512f83c64f7a41fc2b927c903ae075883ea1930acc940493781e224da861c4ed2ad143061c6925e821b1c1caac4043821a010a859c44529fd4266a8d951c88d3077c234505f8be642ca111c03f04453fa6082928c9e3707849e142638572098a497c0f7125d24b607a892c925301a449449af8bea26ba78cc5f12b1511ae266846a9e0b07acaa34aaf8c0251aa54fc6f520bd2a4607894ce94ff17d4a62407f820201fa488c0e71221234e1c488d2937b07ac4de4a698f723fa2522c1eb27892896375922c93830b148df49b9a26a44bc21c8fa2903b20744dc80b2937f1224243803507ee50b413d49b9803e008413b80e1090d26ce3b385d2935f06742f4495b8f8625160ce88ff8bce1de41c148d3810a021ca00481d819a033c13b8035090d1b9627586df8592038a14ec29d0e122682325c4e7268d0a764b389b90f86021404480870dbe192c302870311a6174454f881d0dca0e544a289af1382067430c88ff09ea072c14e80a1014e430486184e329551b9640e88a911ce22b441086df010a022430288d30ba2) (q (ReplayFast.packedGroup 6 0x229e2748428910703740f89230903347f411e473d8b825a62255c30907760dfa24ac30907760df20dec495043a06f41f588191982271c10e8b1907d60ff425584a5081e229c39e8b530dfa2bbc64a8c87025e13dc2d681f72a911cf610e8b192d2a1e040488b532cae58a40a9873d025e22b470a84f7110522b6097878106aa22b4b0f8d86915b13dc2d68f112b191cf64ac8aef168e2cec01b84f70b5a0b5c187866506b62dac3c8877b0a361cf429e88bd120d229e717961f1b49220e2d68f1128cd20660de83eb272e271a24fc7b72ccd06f624a821d08c25644b4a8b1919824fcca3584ad037a2d4c40c812f1ff6127c72c964b0f22229c27288bd090e5234ae18e3a893f04bca358461093e328466184f50f2256bc2728caf2b86121a24fc1f705ae0d54456947b2c3e0e6c6cb83d3093e229444148ad9d5e581c04a955911593fee09787810b5e0d6c7fd964a96a7395cb0f9598837b12b4b4a8ecf19523a3c5a98e2f093e02540fb82d7115a2084425968103794fce58c870f27e61c3cb2a8e592b4a0d546e6830906fa0b24ad95655a7be594e18483bb0f3a58dab25cc87093e388ab03ccc31d5e127e27a8095093d3fee45388a9117a3fec48955ab89e23a22ac8d5910bea06742f387750ef2485c344870f12b556469cb84b0ab1f1edc65a8e451d360b5c27a8f30ab170fe434155618d7e1a1aa4aceff0dfa330a9fbc3090f2e58da96dc7992ac1206658c8b3b2c3e592a24ac21d092a330440c840b07d6271a40cc21d16323c64b4a85f10a52179c0c3855b0aaa049c2cf949519624fdc96d8eff1cb23abc27a881899631e44a3d8377196152562f885290aaa167c2ad8127043a2c6478c96950bce061c38793f327ee4b6c77f8e59103213dc74552db8aaa156c9ef830907761e7496d4cc19632562a256d4951d5a1bfc66043a987520f6224ac21d095a1252ac5ce4d2c3e56aa24ac495081652f61f5848a892b125425854958df61bf4650449588c21c3c58c969b292a4fcc77f8cc3092a396437e848d07f2581c3c09676a92b14acb2b53f3aa5251ec1de93f2963352f4b2a44958bfa156c06784d90992015424a44ad895a1e0410e84612c5e2ac4244848b01c200d413b949506ae365c6348dcb1b7613d437d83950f6e245c45588d5093e466c04a8db1248e2c62256d5912b1e17f4ac584ad0f89562eac5848d07ee156c2aa83571b8252541d48175244e0d22ac5c0df2ca6156c1ab8dc12b1604e40a281a4aca71dc43bc83571b8252541d49652ab1f122424580e1006a09dca4a958eacef24ac91a967724ba568a8b5d16b22ee10e47e2569b871e0e546435699828a1572b4bc8c90ae15a561cb839515dd59fe29085ccace30e54641421dacfe0874b385637ac6e0df2b49c38f072a322ab48c7a10cd61deaa22d4451ca15a3e1aa8e48ad1b015407e80aead1717fca0a568998a20e4467d568787060dfc1638276a68313c431e525d86124972969c77d25a508769a0821c8883114c226844122bd5a163bb837ca8eb16fca3a56838e12197c3658682ad030c6c14a567f843a59f62f89414acf71e7c3bd54518e125142b3cc3090f2e1deaad9d5b304ed0b8e17183d6870b0c241c256779df23b948cd8ef4acb317ecb2c56758a3e59ce28e8ed8acb306941c144b189ca122210ec21d0e1259cc2589658ace70874b38c71f091159a635f92dcab870fdcb344af9ab862b8c1c88af8acdf0e3c1cb839515d1498e3009262acdb070c1555613ac261ea2b35c3571b2159a62de8592ab671994ad9566189b25982b33c51f29dd12c68e584b0accb0d5c6334c6586ae319218bc3172385598e1c88916acc3141c244565f806209dab2ec35718b9596e3ca877aacb35144b2bc4e509190876384821c937f15b47f2495b8f86256c27289beacab0ebc52f5653a44e0d2ab28c01f25a9087691f821cac9f1dc43e7564d86ae316ab25c355163150ae3458685081e50aab24c3571b41591e2d98d06ac8b0b0c3aa56438f420d3a4a5c77f1af235c437c894aac83178c3bd54ef8efe53bab1fc7a302d2165ab1ec5070c9d58ee91783dcac730b241be5637a44e562210ec21d28a2271ab19c3551c4d58c61ac8cf2ac5b015c05b562786ae3632630c35718c125162fa8944ac43147429f446387ee118ab0ec35718bd514601a802128a1586e37c86f71891128604a84a0ab870e641c98c44ab4f0e3c1ca8c7cab170c241d4837eaab320840de5447812a511aa31c095122e22ac250545187f20faca6f53b588261a223b4c05701610876048821d1d521da49da94510f8a176c1c1877728c61c7c24380292556038c15480ff0d9e1d52a31c0df090e0faca315451a8a2587cb139547a9a234cca7fd61d1c655346afe8ccea8a31da452f961f2c4e5344a2893df2b49534675494212c4e587ca6894ff167e569c57c54ff9d525084a68961f29fe0d6cb0d54d18f6a1da4b13877f043a53443e285db07060be43bb871f090e0fac3448221171e04bc1cb831d10c21f0437b8bd4a9a31ed452f83bf2c3e1dfca35809107261f142ed838305f21ddc38f848700520fac95586890552088404994d1025e0c7442f8861103e1f040de86f703ee2ffaa68c3930f6a1dfca688d4f1a4a34540fb95470dee56eaa68c359171551161aa8dc4a7cb0d6c61953b5819a038417084870552) (ReplayFast.packedGroup 6 0x303e60786c517d139ee74d83ff1cf529fe3128a7ead53101c3444d6f86b635bab50d6931a060e4462b5013a0261bd437c8caaaa1f2e2c1ac8b8e9d7f1edc3da8ebeaa0b1df43c286572a0a57a277bd69d0f02371465f8ef72a1e3be417d839514c55a562d983571afd5a066e285ad1b15591e1ab8bacac6f0d5c2d79464ac0f0d5c5d95495a92a38aaa87ceed0a3e3b229a3d3471a2a353c2d68d32a68f543c9a39646aa1f34342d88d2aa92b16cc70554659b4216c46c2532f97760d545f2524986b60d5c5d34e6586b62f5a455c08b0122031c06a950e8e7b22aca328e650e7934fe8c291010c72461a688d6ad06f922ae69f8d1111553ad60e4949f02fd34fe75a8ec90b5639a2688c5a50b6239ca4d5c06d00d60602455ce850b463b7239ecebb0b4e39ba0ccc5ff0332525439e46758bfe05142e085570ee2402a0ccd6a1248e1cf420585ff0cea50540cc83fd095a26acb4a8d450bfe0514924932f030e22acb4096b31a2235546a496371a7d34462ff8145265e5a0425696532d623444b5449ab9a8234dc68e8d4b1a9e35346868dcd08ce1e1c2d584f31356127233ac5ff0ce9344668886c72c0d5ace27a84f71a0922ae68d8d190a4222aab4ad6950b66169c69f56959a2a3bc62d48d089157348469296b31de2586c3be91c48e7b1cf445548838f2256ac275863101a2220ab40cd3d1a46351c6a98d1308ce13c46515667a5ca181cb0048abad4217fcb4a92470bfe5a044559666ad5335143d492d3123a566446796992d52466c23396b398920e4467956a9989e0e4467c5699989a0e4467b56818bfe167cb4c48ab8bfe50540cc9681272e594c45596a8acab195c36e48ab915635546a48d151aae3494b2a8d3e9157146cb588df50efa351425687a9123a22ac0c392489a8b1edc3da8d44ad631e243c38cd0ad031dc41d796812b555abe3c492d2ad53576c6a74d518d8e1b0c6a856a18606053c19156079a0a3424b508d0aab33314c1c88cfea9c72e3c1c88b6e9de334847788d1a9e3303f41784ef1a5ca46cc68c4df597421b1c5c84d119aa61b1c6884dcd9a1a1b1c6a64cafa93e05ea490c6ff1a4122ae46788eb11560e4467f8cf3236633e2455cc53189246cc62741998bfe581c0cc86758a523c640ce86292b2217aa0ccd607082210242ff941511561e443e2867b0cea5434657877b0aa2552418896ab23fe24840cc4d79811a023c1c0492181b237d439748ab9b9a17fca0a9607081612b41fe8781028a491c9978e45124222ac6bc96931c92396472d8ef11c4d35e699794152ca635e2997c3af039e0f6c07e94e2915712b43c0964b1c8a39347208e1f1c9e320c708891708ce13cc455932e9b9b581c2ff8dcd292b1f1433d92dca5b7149cb0a4199ad5a00dc0cc96869b9b17fcb03840b028a491c6e681cf0392538c0ca917f819e18c274cd4951dd937362ff81452d56491ca0a96070812102c245850f08225aa4b29917f2492066401b8e990aae146ca0a838f0a1e1e04b588dcca2ff0f1cb594ef188ce240274cd6af2c0e15142cf8781081617fca0a850f071e5aa4b2981452d56491c204848b095a10440138031061e4b6c1bf837d030e096c8bf87b52d6224ac91a88df0dba1d9c32b8e991de145fe1e3917f2b315ac61e3917ead5f581c20585ff028a104420496b12d5e0de492456b3a2fe284ab58d6ab039e0724a718199019200dab57c3bd2c0e15142ff9653028a5aac208802700620c3c33292db0f8a1a0412b821eab335a74acc8ef50c0e3b92b54d6532d515ab61878311006d5aae046808b03995aa61e38b52ad4f199410f56078bfe5a54923873d2c0e5a7e2ff9666a4630e040479230ac0f4e5cb4f86052ca6581c2ff94150a365a041d796a72d52464c6bcc3571af15aa63c096931cb239248e48e26ad4f1e041c7835b1b9b0d546e6569f8bfe5a7cb335453a8a656aab52c3af07b15a8e27b91a29af335cc6b68d711af635e4b50c4f52c6d5a7e2959397091617fca0a84ad0ee256ac293851b2ca6581c3c0873d0a1e49240c3917f2d265a746e6892b06aa48d4b4f517f86ae0d6c9ef8d6b1ae635b46b88d7b09ee119c8bf569f9cb2392474cd1b325ca3a62b4ec7b70f6a3bd26e6cdbf1b6a366c6e68607239139163db87b51c89595627b963788ce328ab04d609098d581e2ff96950bfe581cb33488383d6220ab03d6072d020ebcb1b9654ac0f17fcb3387712b56581cb2ad6550e7a5112b40c5272d0159562ff96552d2b14a4b335231875e48c41648380acab491c2ff96672caa58dcb4083af138d5a063bc837f03d659de2758630ace3038431856378ef21dc41dd9636acab17fcb2a9667828a156ab2bc37d144a1deab2ac7712b56581c4e3564b871e59c2b03c3bb2c9d56ae1d787ceab4b1de43b883bb069956669f987811dfe3abc66184f5072a4a7aac8c40b2ab30fac2435549861e19943bd54958f023bec7528cbf1d0a119c1ca84f325264cba8bfc60722fd1cf62ff873c9947181cb00919a895b12b437b86f90dea328a73ec4f509e239f265bc4f52b5532d665a8ef30df232da65ac6f50dfa32d29f9d4950df21bd46624ffb9ff61bdc37c8ca49ff7330c37f8eae9b4b1b343d84d758df21bd46354cc1996a1bfc74d4caf8ee215143d84c878dea1be465e4b53a88a271e1ab835b1ae9256612688ad8d7a))) (q (ReplayFast.packedGroup 6 0x12b46918d871a25468629891cea013083c9004f2398fe18f277cc2d717ad3bde2989614928f0b5c1c889469d6f31fc3204eadac021732747c5310ef53a1e0e08322929722f44a5853e9b070b5c00b4cb78606485c9004ca1a38a5ac22e7d2350b9d327e0a6823b0649252e0938322837b0c544a581bd25b932161ff84f10b5a2a7e926954a837b31740de8a9f033a332a63fc8e912192a7e36786cd0f220ebc44195ab0c5a39620decc5d25ba2a7c2fa819d2ada31740cc93971b06327c3c086cd037a1ef41ca838f2b4e5a6c62d8c7b18fe321463c951b05f614743c7865707fe243a0dec199193e4e5c54f947d0bea12b40ce956d0f0206f45f087b517aa324440e951b1c16169c7144c9189ea13c470b41bd8332327c62e9397153e51f42fa850f0d7e12b40ce956d1b061e040de8ca10f6a23ac4828ef7196e3a1c40e85ad0b4239dc8d08c909d0f13d427883551b1132de25688eb120a32dc40e8e870e820b5c5bd4e879d72169c7364cb789ea13c47364ca199423a1c65b8f452b523ada743ce611d5a3a3c2d684f71e8906f60cc8c9f18ba4e5c54f947d0bea1f1433e86cd0d7e12b40ce956d1b061e042cf81bd0f6a207447589051dee13d42788d891d0e39dc73682fb25193bde77c8ef6837b143c2568781037a32843028c11180632dc791831b1d312a7e62e93971b06327c0cc8a9f25b93bce302859c953f1afc36786cd095a143c54f8395071e569cb4d8c7b18f2361c6404a9f895a1e0477987b511d6241454f95cb17b63be473e8738953f1e043da892b11be572c8048bd508ce2a7c5ef50098f6a24ac46f88eb120a3be423384f5153e468c5c14ef99d562de277bc3551b313bce1778ca10f6e563c7794ca18f02566c5f084ad11d624146508cb723462e12650cca12d463982774c3ff29dd3afe2338a9e9d570b5c39d4ea587fa53ba64fcc5d0f22327c1d795ab25ba13ac36786cd1cb31cbc6cac2c307ad327e62e92dd2c964e5c64f87810d7e1b3c6178c3119b21ed400b4d8387764fda481c8dd120533665c08ccf85ae2f7262ec199272e31742fa819d28fa12b44a59595199e34946998d4f18ae35546ab84f50f6a55b466593c51a060e4440e4ccf833231740ce939728fa252caca84ad0bea360cab684ab1996333c2d78e590c0a33643da8d952c6a13d440e863d2d32238c28e88bb0a7e3a7e09381c89cb306742fa85e70bd21de44ad89c69b0731740ce8ccb18ba06746c1894b98ba06744a58ccb875e48c24a5c78103324e5c62e947d033a17d44a58ffb2d26332cab684ab29fe3a7c7528e591c4e38fc3da84f50b422072752d39718ba06740cc947d12963fecb498ccb0bea1e04ab684ab29fe3a7caeb84f51d4a1ed440e85a12b7d207647588e3033a17d431e8605039623fc40e85e89d4b31740ce894b0956568a0dec1bd0bd13a7eaee8e5a9d3318f447188bb2011332e4a58c5d033a332a73dc4e3090d271e1c1837f058e3ba24a5cc5d033a17d40cc956d0956271cafe835b12960e54b26494b86ae4f7c3da81c918b6049c4a549c798ba06744e347df8f0e1f7c90e4dbf87fe48726d1c52f11593656aec8d009b0712acaed4ccb8956511265cc65f0d0d271e25589c699371c24b154c618e121a2a62ed39718ba24840cc9347173631846928d151a6635246aa851f1b05318662e93970332594c5cd934718c2326c66983592d4a33e264ec79b2b55326e4908c9b193a332c1ac96a519e1327628f83ff18ca127c23396a52b31326e66696a52c61318662e81992ca65a94afb4c5daca64e5c0cc8c61193632743df839518ba32e46618ca51932361e28f84671adf16b4632c3ff09e235ba62ec39518ca16bc1ca87bf2c3a0d5c28f8c5d18d2360e1ff84f108ce35be29e849d195322a445f4c9d8332318464d8781193a3fecb4e88eb122e238c4608ca91cfe36fc74f85ad07fe13c490e863d1db218143cd95ab2d1d32a67fd8781122e23540cc851f1952360c39e96812afa16b43cd91c90c0a56ac6b74d838a3e1e0424f83ff1b163a2c8e491b30c0a061ca298d6f86aa3862654c51f1ff61e0447588e31d5e398c6cd85ad05f6127c53183fd1d565a0c3cc8eb1231618f430295ab2c6532763c085af195235bc64e8e7b11c624741ab85af1b0613c4930863d1b7218143cc835b2b5635ca6b7cca92c92147c3db85af0f02127c48b835707fe23546c391b32392061c302945306b635aa654d66b2c921edc2d78781122e244c4758357093e23a43ee891d18be35f41fe92611b2a1e64b418d9909ee1b1c8d1863d1ade35b264dd2831d36327c64d8ea51d0a3be477b83ff0e363a6264dce9b193e32a2630c19918c2326a6b7c6052b55326e0cc961b193636a41aa96a51c65326e64d8ebf2c4e5a543c088eb123a245c47483571afe13c4930863d1b4618143cc95ab1add59261ab9637ac6e1bfc37b8c68ac6f365c37c8c5ea5070e54b328cbe995358dc3c0891711820d5c6c98d85250636da630c39518c232b264dcc9b0dfe1bdc6544c9b9d1e1be464d561bac923b22490d61b1242314ab58c51f0b9d04ce0b48132ab8f119cae354a58a3e46ca774d5b304ee3a8600f8035082539ee45d88eb0f6e1d943da8e7b0a793a6e3db87b51dd133063b094ee9977197ca524c9d99821bdc37c8c9c993f32ec37b86f9193d32ee75086ff1975) (q (ReplayFast.packedGroup 6 0xc8aa32d4650b665a02b49d693234358c48d0569d8706070c3e255958f025652a25c169206a512cb4dc2cb04a55a66273842aad2b15b49f55693860244e28a3cfa9228e10e48a6568f886e3eeab39d2e32ce63b0ab44c1970bcd5a066bf8d850b5e362a09dd1cf2c0204eab35c7a12ccb57dc3bd566386b62e42b26c8df0db9592e1f49600ac9348b40bd563585fa0202aecd5d917b139967328b94ac67047c3bd4d5599de09746aa413b82760c8ab18c7a3121558ae5b7835b16e9589e4e68684ac3b1a143bb86630cca0c9409d8036ac37324c2d78c8eac030c141838036abef0c2cafb44b780b212da65fcc99197e16b4656458383de060a2bcc5830af21deaafec16102f957ee297936aabef0c3401b55f589ba1442aeec2cd04a506fe0df8184aa43019ca9055d986b62e5aaebc4f10c8157261ad8b8cab8741e41928305006d3cbe7978b9a9dab14f4aa5851d1da9361e37b8d86ab7f065c0e455a78f4614cc186877a827b17fc8d58037027a155aad1d34706b6546aacdc1692c7e1654298842aab3305e40e3557d82d20d22ab4c143064d557e3c094069b535a046d4551ba92a386471985ad1ca15256a4a85b10b5e3842874c3c9079643a2a7fc3130ef51fde03487f6a65f1f349974117822e04643bd53e5823e0d4a3c9c6cd0f261af274cc77f1d314f1e30093c6924f249c5fa536b8bea1792997c1ef0691427e08e85989e5f4f945ee4e35840e210269dc4f12af932c6797947098cb038c050925e921b14dc2f348ff8df64b4a42dd249265d0eae13783ab033a17d447f87cd07010eae9cb83ab0cc21c1c13786f109ca1214ab483eb0d121a0c11b955f10b61b3c997485ba9fe1984383826f0de213949cb848507ee0fac341955f0d7e1a2411b8221005255a42cd83ab0122118484f951b01420be43b982a905a21f142ff932f1962530c2cf8d3b2b32566c39f8ca3120a243442d88cf11d24dac31e81c70c0a049cae18b97063a1efc1c78e1d1c5238d46328e0cab3713dcb5984f51afa0d547045599ab96469269dc7b705f22e6cae58d3b2b321cfc482885b119e4dac0e38127063a0e3c5ee55998f021bec2798e11071e005a658c6bf07ee166c61187af0b3e302c5cc95cb1762563c39f8905121a22ec474863d0c0a32c4ae181c7024e14fc1aa8e34ab1f13dc73e8e5eaafb0ffc2d69168a65f4cbc5d1556987561984383826f0de2139424283eb0d1208dc924955f84de1252a8dc37d2a1f1f243bd536b830e0ddc2e8860514bd4926924950ea13f1ca407183bf2a350eae3838ea907561c1c8e543ab84de198438386f109ca427c048848500520eac1c0819501c60b7c1ea43ab87564daaa8dc195070153fe3839334a13f028417282a8a13b14d42434d3d9a7a16ac6894eb3a3e64f8c23891f89ce3382c2d58e289ccf399c2d885a51ce1399e75985ab1ccd3dbe84f8f6f087e4272a70c19d0bd5536e99a8198a99f55a46aa54c38ee61ebaa3ec3e908591416282850d2985511628e8c16a8370d6462f4e358a3e147471a54058c3250d29fbc3af271d173e2e7892aa7bf0efc0ca837ea61317eca0d52e38a3e148475d528d877a58e2284c5090a02038a941c73724f949963cf877b249b19a4aaf5231917214fa915d691006d47260ce837ea38b34dc2d58d0c9e2f10142ad491b9e2e246a8d9cbd706b22eb28b3c60508c2173281ac7a324c93cfe38584c89e5b14c4334967a9d3f51146a74cf999f20d6cafa4cf9abf633e23f6c8870fd93a1e15892e29b630d5c6d84d53a80a12722dbc5b70f61352ea3d8cfb0c6134ee70f83551b2534be17d878f11ed34860c381c89a0305142e0855699ff5384b434cfb89d651ea65bc4e508c61232643d22b0db53176038930898a700d429c4c51877a0b24a014c4d88ce1272625d3a708613126164827692b70ffc8b49167092640d2441c35517b92076166895c837b1a0c02f823c833306640de8883033a20744ad8cb71a55256e40e8883037a066462885f5282a34c40ce8ccb2ada33d469393970f8a256c3028c490b4e341a624cd1709ea312c16b8d2f0df218f44e3c93b11cd207644185f5033a06f440e8c51138e55b4ae48d0c938f207444185f518a250540de8d4b190e1ed40ce8ccb2ada5a2469b93970a3a3474a7783ff1a1915ce3c78572903b4e5c0de881d18a2314c44185f5282a354c37e877f033a3484665956d09ea566469d87c50b42256c3028e9f1d3120769cb8c51110617d40ce81bd2ada533c2fa9415033a332cab687c512b6181462e881d1892315462684f50a3a18f447188bb0a7a0ffc623481d92421ed43bf85f5033a0e444e3881d11820724093948d1a7a13d468c4c5d99e6340467b84f50a3a18f447188bb0a7a0ffc6784c519106067465b495b8bea06744ad85e8938f1ed437c966291074e5c44189c715423172627c0df0a21271e441941503320c0c7438709138d220e0cc81bd095a494462e8d45189e34746958d4d0efe220c6288cfb128e13cc6864c4f989e220e9298882989f35142568c4f1a42314c6978d5319fe13d43bf8946989f12c46a284ad189e34a467a8c4b1a2e34c416b846709ea46cc79f8f2d29b6041407082f2a367345c27a8cf5128e312a627cd45095a1dfc8d98d1b189e351c67c84f5128d46ce6a284ad23662e4c3bf84f51b0e33c44a38c46a367) (ReplayFast.packedGroup 6 0x5dbe10d8274aedb07a41bc93b2aed7138c5085769842a1aa41295767843648a2979d2f305b112d63e284b526ee041428957658f121e1c6c057638196037c2895761823e05c2aacc4d92ab15d7e2fb85bf0ca55d7617f836eaeb707ac0d15759881200dababc34107a94bb67eb8fd125da3f52ba9c03500665d4abaac10107b95d4e18992baa5bf075496f8156aea3021c158828124fd421e1969086a2330cc488c574f80a208f43888682ae9b040c28b92f50a1e1364263574b8cbe1b343425749842a0b14128574789c20fc421857458602016c1915743a7de106cba0c00f002a463ab9fc70d054d5cf62f786190bcd5cee166825699e733cc6b6835b199933ce1ac835719e55ce62f8956cae031874b808650ae6f05a40c1463f8c0e18fa27dc4cd09f55cceb008037026e0c8ab8dc669084a1af2b67c3012d9e512aa0dd41b18f50fe63ba85e70bd60fe473d54df8ef21dcc2cb533f8ee60c82476c8ed0d350ec61d883d49d2b120c2f24e31973a300e1ab8bb491f323e436d4a4d80be0a2a524c6252bf5290e37d8c0284e309c4134819884ab499c12a4a39841a0942518c10300d607c474a4a1789a60f9420c49f382363c124f5c1db02b1272e0f1933e9363040c32395f48a9f153c52689a48a9f259452689eb29be272c4c8806f00da16a43c3835b06ae54e44f98e3106925c6c1a78a1707361de4518854f14921b1caf384f7123a248c43788cf0fba5cbc9a5818704b626c4b968a430e0e28e2b96c6f50e7128e637887cd08c2466cb968a38936329244d895638dfa1ce22a7d4df00da28dc035817b0a9e5052a9ccb6512d52a5e2f8956293d72a5c4f5835716ca27faa6fca4d00da01aca32c5c50305371e1ad89a493d727ac54b4a4d93124b74526897d13222da4038806f00da267c6e3896b082e42841989124949b25f45b2896523d2170496e89831312272c037806d069e1de4b8d8de31322181c5b486050032009c4c68977149a267ca3295af07fe24fc4c08aaf0e1e537aa32c07100da01ac7b7856d22bd446e2e091e8912f22ec44b4a4d81b60364a9c94650bca1e4c367847b0e5d28de036806b0305284e078807692031bec48049eb86b628da4e7c7730ee2067488d943493975ccc4e589cf0f2227ac3ce8a12939f1e4452649cbae66273c1ad83590f3a272a4e7c9cf06ae1e744f957358dda121a972c18d25c95cce3e483d8ae63544c0cc572f85fa0e241b7572d8be2179ab95c35714015ca638187c4a2330cbc88c52c981de07e49648076ae4f10e48b6540fa81e1792b92c5f10f895c8e0978542ae431e6c038806d2e3b14bcb8e571f8f4637eab8ec6250b395c6e037806d0eee1dbc1a757198f720bf43ec57178a3a53f6a7e87a8ae2b15b455e57138bea02c23c9c65f00e201bc3c956d58e2254cc344566189121c2cb3093e2ad970b2410d8aa8ad771ae4aee483f83ba20fa864c331219159be30296baa78f02b49e354e18bea5382680c5ff1a012be6b378af8ab3f1c4cacf543d8e1e50f282fc70520bd54062f796ca833717d40cd54818e225b52a3fc5f128fd16d62fb85b48a2b1e5c28a4a638f6a298a2e5c7b70b954da60339480a54f01949535209852e4da212fc25f24114666159919889870194a8044c189861f0c26047d7856a1fec42a87d6ae23112c0208076a7a720e43f38075000e090a55ecabd087e480c48c8013000a4f4ab87c08527d55c362838715090d5c2e0289254ae130b9416f80e2ade317bcb785707875e0f6c1728ccaae0b0b3ca3d5703846e0ab2b80d38f076e0ed426f80e32dff04141ee56fd80ba104a946c2c9251a0e0409081a4adf716fcab556f98f720e3447554178e3e505a47fc6c111fd5bde1ec96f5876e0ed40714d95876a3652b79c5bf0c995bc630c864eaddf07dc31f56edadda3bfc37d8eaeaddb1bd437b8eb0add70ab415582df04f95ba60458091098d5b9e04680910bd55a3e84c8fb12d1e3f22b72c16d0b325a642cb56e3abee58c2aedc5c502fd450e0b0834e81f703ec05950ef8cc6102434150e9a1d2450c1e890ee96a72d4caed56e18d161a143318412995f32bc0e356df8eee1dbc1a656dd8b7653cab6dc80d0fc55b6635b877a8a83147c2a05465803200a42094da9a8ca36a2b32c7a123565992b6bc5290a5a49b2b6ac66504621a12814c66520515b4e29883fa9d1f1e8c7474d419a56552c6a042e185560ab4170827c827708ec09d5663acc62f4ab68c23d2d9f083481a540784ba501aa53c301294d0a3e12e828ead9b0e1c6214e719ce216942d88e0cad971854a4356c9972216cc5cd56c180b608f2b5ec709266956ee20584c8a76b2e545c883ff17254a4e204852b0ab544263b1836ea20b083cb5e490b8f3e242a817c08d011e0e0a814c709276935be0a08060893b13c46b7849d0eca4a4a80fc6ff2b750a2e04896c0851307c41bf4285850a44ac817828922110a161428281051640a2142d01f050a44126d1d5f7227124363b88da28337066c48651398a5e44e2a28d45109195b1e12e836c989f032c62756c580be1a0a974c0dd25d106f63bb821103795b0e0f4926ca7db00c49f656c187d600dab5fc48b0cc60fac34453b5803e00d49da56bd81c209d2b5dc4d527594d2e1c4934aad730b1c13e4d559aaa315ab5bc3f709095ad603681ed023e57e40b856818ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x474ac21c169099e1334c20cfdd307f47ec7ef483b90764a1e0818184907720ec0c2519984824a1c03e483b9f9e05a40b0816500da0ca406084cb07965ddc7ee84d309ae3f7c7f2809101c60b3416482c31fa63f547eb8207233220ec0d68f051f9952a695d94a8b05301bc97b80751fa200e41068041006e4aec7ed52fb80d2133404480f7305210cc21d8fdb1fc64efc7eb9769306a227c411884d305613dc97d583d8cfe3f42c1ac1d502ee3f2ac14c0f700d2133404498351fae5da4c1492c13077075c0ec8fd930731f347f2583786823f4ac1ac4ed08c24efc26094c117cd60a695f8a17306a60a47f2583585a20f445e998338f9a0f52c18c7cd1fb160be044843d1fce10cc7ed93bf1fae5da47e780f7099e01a40ec889f305d5da615782b105663f54bb48fd2b05f3f3c31c81d908663f6c9df8fd701ee60b207cc2b3099e01a407c84eb09ca3f947ef80891f9e076431c889f305b208cc15c3d103f960a62b685611f96609e0bb8fe2b04b0a047ea57ff82e23f2a10bc01f006a086410b97ff042a0884067810302023f5c15282151faa0a047f18fe11f9e18ec01a84290b0a19445c057ffaffe10a406791e2937f47dc4df4a3189ae28c47f2582381e601da27fc0f90e6e13fac10c2c909ca1bb49ea8487091200d4c0fc5db2a2609dac0ec28105b52d765ae91e2aca359448f1581b89c65ec2c0cc1650699605e94e8fccaa2f021ca8b5815a7a620a496281f91f9606b4be4832d1fb2605404380851faa3f3408d94ccb02b227c8c787e1000e556abe4c247231a4a6c00197c8aab31294aac4a3189a6133c7ef8fe1012228c2c09c4a51fb53b1e7638c3e9fdf000c0068feeb02343247e548f583aa074c7e58fcd2aa227ca364c41b112623d4364580f85ba60361e88fce8d4b49c47ed46a18d4a1a82c05c71129e1602637f839120f9601e05081ceb00b0514a4252458aae4914a425803b0063ec421f9168b00710cc21c8fc29bf31ed46fc58018a4e5efa66ed7f907160e4466e50e1879a4382bffc57f0aee1dea2c2c5850b16499abfece33167e04bc68157fb8b221deab44c5f52d115fe61c78395071231b26fcc7b70f7237e2bfbc601097d5fd6a60906ca0e35fd483884971fc15fd624d84911fbd292e0798a4b09f55fce27496bb0d7200d421857f1899e18ec21d84feafdf008421557ed82d21712bf5c05d02a513ee24884faafd3067cabb558d87265632bf3c88f0986004c20c57e5870607a41be55f581fe12e4afa57e38242068abf0c393070e2c82b74c43f08663ed2523c44922e925fe523897f0e3626624bfd7e10d8a25faa57c35b12d140ee2338095207541560fb90c0951b149cb3d4a3b829e28ea523c97f2fc21b1c4d1494d929a26d251dc5ff2d55289e3dc87b5144d28ce045808d295d275e4eb85a50b5e2a324ebca770b5229f24e8c51d0b4a14fa4a1c08b011a071c4a1896313a2275a50cc70f2dd125364a68a47147628cc50c8ff984ba0244045808f011a02548128ff908ce06345135003a0064152b74c5fd08165ba29b6c08b011e4db2987c387261d50cea1990c0a093517c824564d8c0a433a643c4670dee321c2e6553b8bee5052422c28f04ba5934422519f8dea27e456050a790da467a822c6bf088a54ea4f3c9e72089416680290a703664162827c1b3200d3ffe7ff904eafc31afc96e89a8afbf034c0688023078956063b99580a707031c9c1502f861240ba494d2bf0835043e0ed810f0ada24a4448920302b1517e047808d28bd2236494888d08d15f7629785eca8571c3ca154d2f806a00cc18948fb8e1e1a0a36dc6f70f6a1e0429084671a5e23ec36d55338bfa102ca99943cafb71ed437b88eaaeb700cc29a93e92eb61792239c4730c2e1792becc03304de0c44994838309ca0684242559d8e221044ace410d84de0434bebc2ab2fab03f405857d38cca08c4a1e57d1873223aabe7d2f502f5244631c81d903f91fc63f889108933126401157cd89ca1792be5c18d19c52d16734812f16895f263f08074af8f029415657c581e65c42be1cb63025e3b22be0c50d0ca55efe9cd859caf7b0dec5229656af77028415657b989e651c2bdbc5ed27921672bdac57b23f55ece165895caf630fdc2ee848caf5f045c01b428f87160a3abd6c055016d5eae388823729f55ea63888684adc75b8c01b57a788f626babd2c79b0c5e1f3a144c1eb05115e8e29796b6af43116c44b954aab6f1b0cadb508583b6074c0ef9084af3b018cbce579f81e203d407c8f88af3b01940348f70af37076c0e98f66af3303cc07790e6af2f018c07882b101894bce97992f6ab7b14a418481a12b795e5629397938f4605a42cc521f8f0e181c90f57918bde17ec0d240fb8f860aa2026c04d01f55e3e02b946ea85f149ca17578d80ba1552919d2910a3a48ca4d6c52113595e2e383826f07020df43bb81211e0a1bc2bc4c74b27a95e1e387868aaf0b045408c85e6af0717fc2ad4ff7836a06bc7fb57818576091abbfc2cb04a15df639784eb0f9d5dee26d842ea15f5bd43e746e18f6a1b82806c77f11d53ff67fe81b3035e40327fecffd036a42ba827d04f1fb9411e8238fd2aef3040cbbbd1d320cf00848f150559fc641540d89066a0b741340d89060a09f418c0d8904ea08f411c0d8905aaeeb16c45c8577380a22062bb8c03f00ed) (q (ReplayFast.packedGroup 6 0x3f940f4856d1f9a021497f93eb1faa0accbc48fd6863308047e781d500d6091441c9203022205740ab83d10ada52b47eb8fe5011a04048fb41f98d4a3f840348fcf03aa133c07b88371fa60cbc1e5839b022222442b48807100621fc435882710760d740fc8fd50632085416283a3030e021406282b51fae4b54aee8aa90d1a1aa43768fe71fbe10f41f2841a874706ec40b886d28020e8a2b4cfcf03aa01a40ae81570ada002ca568fe5018a02340f582b51fae040499141119f9e03dc26781d51e023c0c901882910d205740ab929d03f20d742b6856f0ad204240098111295a06b41cb8fe51e0a06ec7ef881b10424bec47b87c11fce1a3c399843d0d9120de19782010576090441c92cb24064b0400581568d4b0cbc7e783cb03aa1a947e98201057620dc12046a58d4a040c1978fcf07960e6c110815507fa5944b6f985323823f5c1ea86890e221c0c5ba92273049614e1fe82210d0d5946b2883d5174d61461978fcaa3ab4acc7e85067a0ce4752c27d5711fa161363548fe6a6ab4d540ae584ba8f23f7ac24d3a70855611e1b481929ddf07840328335001a4b0496392cb00220922006c00b001a3bbac22c087040e2ae2c20cfcb0d1a157c1039841059e3f62c20c2af03c20cd4ab28248afff07540eb97f19f9624d61a08fd88407021c35c8fdd00d21aa47f380e5019e032c06680c704063d3408192c91fc23f3c7eb84cf0e6e0ac4140927d05b6215c45b98352fe23f8a101c2030d723f743548fe701ca00fc22280770fc21f8c49a882d1fae0a041134935820a3f8449a84cf226f1ae47ee49359f9e04147f080e5019600fc34680872ffe3f7489b855f126a0ae47ec86b10d6e607c7e5983d8ada60e2c0fc34102e258ce08e9632926b018c49a889f1f96074c0eb8fcd1fb20d04a4f57ff820a3f8401f86ad1fce115cc11868d0fc24a6ca5597718d723f4aa55c203056e090a91dc1051fc2133426784d11fbe3f747f283f10b1a229a8efc1011e9a3f3c0828fe101ca03348ef8fd324761614129523b81ca04047a68fcf23be3f4c06694ab1fba48ec12954ab9f9e04047a681d500c604147f080e5087e2af42b697711fca1f9441d9830a47700d4067842a8b0b133426784d11fbe3f747f285852e8d477e0ea82b7258946c62af856d2ffd192e0ec8fce8b1746c48ce8fdd0d1a1aa420f84451fcd11b62c68fe4867713448ef41fb86f226f403881f109ce52c407281fb1fae04047a6833b258a3f4a19dd74929ce1e8419d86b30ef507ee1bc89bd09ce07c4a5881fb1fbe47ec2f095ed0b1649b4377923a83f7607c1bc89bd09ce07c4a5880e5058e019404484cd0ffa228c0fd8fe30c9615ec7ed94c108520f8c236803529371b4c13e41fb81ca01942668089018a20a41bc808f0c7607ec0fe81ad078e5334a55949b003a00cc333966ab03f0194a3c9699293a3f7c0198fe3299a06b40fd57c9888e2f9a9a9c6ad263e10aa964c06b0202038a4f9c32906c60eec7ec83cb074518469ec89f2868b10fc2218fe10c8e3f8a104c3451fca18447e781d90ace15ac94d85dd0652018c07292c91fb20d047e9807d0fce1fac41488b704121cee44f800d048108260ec80e5019e032c0648f011e060acc9898fe10c7224bc0fe84f9079e1bec475892b120a082439d869504894b260ec88790bba0584194806301ca032c1e592c926663f5c0828fe10c724d4c0fe52c9810a02f40018fcd073e4b241b19757835a068a1a2cfe50c2215847f18fcf0bba018c072843f1fc204147eb83d1068a3f641ea8979266518467f285dd00c603943089757087e3f840828fcf2f923f5c0ec8fdf0112534c99982b3306e3f62308cfe511b218cc7e781d90c215f26bab8439087e11147ed8fe11fce12943a4850eaeaf05a42ee8fcf03b2039406780cb01921fdcbe48fe1020a4c4c7eb8fd307a25d5c70657c98c7239cab20c07302f617740b481051fc20394067933b26b23f741f29307087e4a6444a8fe70fd65dc4c1e533b820a3f847e780e5019e032c7ed94c12e22112c3f087eb110e22dc23584f90b8e18cc31c86311fc94cce0eb82b5113d4c6607292f730794a66222841b13fb4c6403e487b86823f64166833f068e17740b0816500da0ca404884e501c603947e789fd1faa0854376887b196e2aa4358964093fb0f2c0eb8087057203144fe887d035a4ccc1cf8fcd06c6068a43dc2cd042a1bb49ea8cb7303e2aa241dc08705724b022eec83b030a20ec7a680bb0186132c0b483290bba3f8426784cd1fba3f7c9ac97471fb61a3435c97111fa61f8494d82468bbb20ec7a680bb0186132c0b4816500da24e47ee984309ae134c7f28fdf0c8e21ec04886311fa61e742ee833f059a1dec0718a950dd21ac4285977c92730ca49ac977b08523f6c34687a1274e010419f92991fa520ee0bb883a90f70304061832930863f647e783cb074a21ec3f292cb12710d161a08fd3068a0cf40b4816500da05dc3e68fcf1e9a3f9499d84d709aa610299dcfe503b203bc26f931306525f24c22868d1fbe312c99d8fdca6270acc15b8fd726263f52c22c08903b203bc03394d30ff61f849428938a677137c16783290122038c0828fd705665f2434686951fce1d249ea872f1faa1b4c867933ab087135cc1c483b82d2610c7f0883b1fb20cf41a298451fba0b3c5185845a74e) (ReplayFast.packedGroup 6 0x4460088fe1099e05ac7e981d11f9e03dc088856d1fca07c40f58fd91f9a52b415d8335104104460088fe11f9e03dc26781f91fb207a47e6970f02d63f4c1598fd703f23f640088fe11f9e133c07b8abd1e9a05ac7e991e51fa20cc408841f980223f847e784cf01ee2af47a680cb03f100462b180111e9a032c93892b318c200447a680cb23c6008400e92b30ac6035c068942b2ec5158e7e7816b1fa615bc7eb82b301ea158a2b7c0df019603743a982f10a2e46dcbb1456382d63f4c4028fe5101615bc042800b1f9a079c0f48fcb1fb2158c19a86ae900b20140f78fca900b07ac7e681f11fb205ac7e9833525ce1abe40286ae9017135c4058fdc8d5f05ac7e980111e9a4adcc27456f80223d3495b8fd102d63f4c03381d1018a1fec90192850d5e15bc7e546af82d63f4c0f68fd9065a55c22b7c0111e9a4adc7e8816b1fa6019c0e88563295a07a441b8fd88ac705ac7e981d1270d00460b58fd30ade3f640f681e91f963f340089203269d00460088fe70ade3f640f88fe503d23f3c07786af1fba202c7e6808502d63f4c03381d10fce4bdc7e885630189202e26a880b1fbd158e0b58fd301ba0adc15985628d5f15bc7ec81e91f9a02147e780ef03e23f940f68fcb295a00447f3816b1fa6074406e84d70ada54fca90969524063f5c15b87e71faa4bdc05d8fd08adf00447f3816b1fa6074406f80cb057615bc7e581e703de3f347f28fcf010a03bc3578fd70ea60f2c4f5882303fa18cc28b49eb82d63f4c03381d129a6227c7ef84d71fba202e1f8955c8d5f3f3c07780111fce074406f80cb079a1abc0fe863314091abe2b78fcb1f9e03bc0f38fcd010a07bc7f2816b1fa60aec03381d1104620a444f93d309ae1a348e08fdc8adf05ac7e982bb03a23f3c07792c48ac73f547eb80bb852e3fa2008c01101de3f3a01cc74d0a2d0046008816b1fa6074401c8fdd0d2a1114ba182bb1fb215bc944807c807302ec7ef808902d63f4c4058fe50022074406f80d701a2158c7f189eb25de4bdc03a8fdb1fa200e4003935907d247743cf85770d1a1abc3bd918f15725ab415b8fd729923f524f5c08902d63f4c3f087e5100246fc7ec81ed03d23f2c9a78fcc8ac705ac7e9880b1fca116403e87e10fca20048df8fd903da07a47e58fcd0ac652b44f540bb87e205ac7e9880b0d7e037c06e947923f6481c34680bb1fb6010422880770fc24a6c4198fd50dda4844a6b852f033e489e10d827c817747eca3c83f101be032c2528c4f0a2651ac4f493e10cce42b2008c0df019602ec4058fe509ae13547ee8fdf07e2004422894791fb61294627970d0a25004605d880b1fca135c7ee801112331f8403e480b82d63f4c0e881ef03e23f2c9868fd880234a6c4058801018605ac7e992270d1a20cc12182471faa07fc00892cd1f960cd47ec81f11f9e3f9448c84d50abe60fa966c1d101be03740f381ef1f9a3f9426a8fdf07e21bb413e848d06c64dca913c801017605ac7e981d1244e3f648e08fe503de4c347e5522783da07a40f88fcf1f9652b47f2891909aa157cba38fdea3831354c254b5d88a211147ed8fdd0d724772435c0df0196145a364c0f51f9d15be0e881ed03d207c47e594ad2a7a3f921d2c0f125ed0e7e7ed91dd1fb90bce07883c9056a4bcc1cf827f05023f541b189c082d70bcc0b58f4d02ca0e920b5c16b05e63f3c077806303de3f940f38fcd03da3f640e880cb01ba01d43f087e90fca4b3442a856f04a25d240ff820d1faa3f44993883b04c63f5c268827f05e21d347f0456f82ca0bca0b5c2f301ba035c068803f00823f447ed820d04a609443d0833f02d652a2179c2f30196007c8f18fcf1f963d3407782f3041a08547e88fd5007e01d43f087e9100221542b78fd90d924c9c435456f83a207a42b794ad02b126fe01f8fd083f307e48ea491181be032caa991e2874b032c06e8b5c85e7037412986a92d763f747f380dd04a20ca40e881651f9624442b68fe503e207ac7ec8fcd1f9e4a74364880705e621fc7eb83d1056a0e92488c0dd04a205947e58fe70652094c34681d102ba202490188950fce24447a6844500f6002420e491181ba09447f380cb05e63f3c7eb83b107a24ef45e984371fb521ae7f38fd701be032c06e874b0d524dfc39794e726c1208604292a68e6719fc7ed46c99fb20cbc7a680ef03a21b247e8803f256a01d47e687e103d620047f2815d0abe15b4bf98fdc8d933d340778fd90e663f7422286c900fa3f943f081eb1002605a399c20d2d751b2607781d101960374222856d09ae1fdc55e82b505723f847eb8fd50e9a1a9614b82f08d2705540bd468fa6b23f6a2b7c2151faa08347e8802d004e15bc35c8203137e3f722b7c55f006a10b4c1e8fdc8ad308547ea820d1fa2157c01a802d004e15a48fb8fe50ada3f7435c842c8ad30ac47eb820323bd0f3e0f6817085e7040415f825323c601440298cb8840b00fc22b98230fd622dc3f0888b09ca13ac7ef8fe5260e285c2b386930d1e08144978fce840b033c01f845730461f9c41487e3105a0afc7808f030e621ccc7e780f3078e0f3c17991c304fe081411340f381e624421d1c06f067e1dec95d811f235614e218cc4e90e5d04467e780f700d60c6434686951fce4bec7ef83a302023f5c15983d12ae2044441c43a389ca024416791f701c6))) (q (ReplayFast.packedGroup 6 0x3f5c7ec92c91e9a094c34686a90d621ae41018fe71fba3f4493b83292cd60d0494c81231f96002495a8fcc870b00ac1578025017e00cc00e80312d5a0e14129860d8d625b621c2c0330056009400e96ad06c602fc15781090062047c29b81231f9612347e68fdf070a1a3435c8fdd06fe2234c1c438584b20eec5548384817f02e4157810900660074012802b0062000c7e982bb05660adc7ec8fd71faa22c47f0860f25923f3c7a6891106c65ab41bc8fcd017e09dca8c92ab1fa21f34397803f1fca1f2431c860d0a6e12347ef92f72db611a2306c68d018602e43bd86b50d423f747f3843f0fa229b47ef848f152902fe7e982bb1fb260e47e982b71faa1bb47ef86d305763f6448883791f9a0d8c0128fcf11623f8406180bf021200cc31c85c908d22054451888108de18341f2855f114e3f72488cfd305663f5c001802b055e183c9648f4d05763f640128fcf01c622c47f082b71faa030c05c8033006209f491486eb05ca0f1418696310f9a22843918fe5023e10b47e597151fb9183e7e984e51fbe13ac7f2802511623f8415b8fd505763f6406180bf055e0424018872704fa0d8c1bc8fcd0b9211a440a88810c1e18e47e748b18006137c98948a18f921bac3bd483789ca1ba4a6b482180ca019cc1b8fca900b0b0ca0b80e305ea1d0e27590ce82af3f3c0728fd700e6041c0ea8329059a000c1e892a510fe27cc3a1815724061f9c03e92f716ba3f447f386a929b91d0e0ea8109000a52b4bab92ea8e770ae47ea46af80ce03dc1969315259620ec2b7c1d71f9d158e9a18fe281770af405d407f89d2000c16192c9003601fa277c105000601ac9c1846b85864b3a1f9c83b1fa90cee41e929b112a1f8420d800900f509861e380f71f9e076494780f2848b000c34682451fa60afc27593a2848b07447a6868d099e03dc034800309d60b0c39787cd0da63f640fd931101c63f54046820710823f320fdc2bb00da07e67e581e1258907460018fcf27064bec7ef84e302d70b0c964411182221d2c7eb4111aed21cc47e798350d1a133c07b806902223f4495980cd02ee53741e88fcb1fa60b741988851109a4b2c39d4111aed20b443988fcf25f63f7c26780f700d201ac1108111017a3f5406684e30e861bb4bd887c704360ab413b411189c6024426780f700d2000c07191f705923f647ea83cd2ea102f6043828124f901e626184188023000c00883e907e202f47f3815d020601e4088817e82bb008403f8fd72ed23f3c07a83f11fbe02241f48fdb07e600cc0018fe1098241c4266815d1fc618ec22384f9149e22c445788a1113e4ccc23581d503a63f642e38fcb1f9a4d442c6817129465b0a0aec6a7293902f600883f107d23f6c05e8fe1098241c42248be6817b040c05e8fcb02231634bbb40bd80220fa400183f100f205540bf407989ce15ec32389b10c62476438585f3098d0046b4c97712d3200443538fe6802302f40088fe109ce3f3c001897f00f20abc15992c91fad01e6b4c868d09ce10a42af858d1f96075403c8fd901ee545cb878fd503f63f3205ecfcf09ce10a42c68fcb03aa157cb4c868d01860cc49aa4079866a5594bc040119f9e139c214858d1f9607542af96990d1a01ac00181032aba1f347f38fd912fe0cd4071815d0592201c7ea928504c1000e0e8816b1fa600447f080f700063f3c05e8fe503de07c40f58fcb1fb23f34a5682bb066a021495384ef00f102f60088fe11f9e18e426880f702d63f4c03381d1017a3f2c0f681e71fb23f3415d8085018a20a419d40bd80223f8426881f91e9a3f3c07b81111fba05ac7e980df048a07a47ec82bb066a02f4346842f28f2157c7ef8089255d09160b58fd303f23d342b182b31fae47947e882011f9a00447f08fcf0c7213440888fdd03a2037c198934f100e20249428881048a1a3421794790abe3f7c2e4860c8ac73f3404294ad00223f8426880f702d63f4c0e88331254d07e600180111fc204447ee80df0896115c7ed93791fcd000e0088fe1000613347ef84d11fca04447ee81f92f6a3f8a0fcc16b1fa600447f0800309a23f940f88fd903de3f2c19a8fcf03d652b407b863b00f30f2c96f400380223f8407b81f91f9e000c7a680791fb207b47e581f11fca18e40f494ad1f9a05ac7e98331269e4b7c40383d1250a3f5c8f28fd10402091203cc0111fc203dc0fc80031e9a01e47e7816b1fa6019c0e882bb018a20a405e8fcb03de3f9431c833b879607f205ec16b1fa600447f080f7057604447ee8eef0abe244203cc0111fc203dc0888fdd02d63f4c06f8089010a02f47ef8fcd07e2079c0f48fcb1fb23bbc2af8428800700447f080f702d63f4c03c80850006002c7e681e703d23f2c7ec957b277101e60088fe101ee07e40b58fd303a201e415d8fd903da07a47e58fcd00fa1f84400934e81ef03dc7e741f98d1a3f3c0888fdd00223f840b58fd301be10ac217947907d20fcc2af8fdf09820224a6081671f964da47ec81e903e23f342f68fe50b92397a088c16b1fa604447e581ed1fb20aec0088fe11f9e03dc0fc8f4d087e133c3e980111fc204447e58fcf01ee079c7e6808503a205ac7e9806703da3f6415d81ef1fca07e47a6843f06761cc434686951fce51ec36841f982223f2c0bb80111fc204447e58fcf03de3f9431c8fe30ca210ec2b081671ce5) (q (ReplayFast.packedGroup 6 0x38c7f084dd09b23f948978fde818700c406182490d92555c7eb42498186092408d8fcb06ca0b2c7ec832f03b90d96061860e866713743238630849300347ee811b1f96009401580310006132c26b84cf1fca3f84166931d04b2038c08181571e99030e0068fdd0062030c165824904a20ca4c2181dc84cf0ca495342498d1a00347ee811b1f960424012802b0062000c07280f70d92038c7f08fd709ba136496a8fe51fbe0ca489740c3818661320eec11b1f9602140ed815f821202fc95340c39fb200347ee811b1f9600940158003059a030c26584cf01c63f8408186928187046c00682cd111a1a347e581db010a3f7403280bf0212009401580030ff61ff444f80c510fe22543f09203031e272c7f284eb01c6030c21e841b07ca3f7c41f83a71faa0d8c37694c4801b003408d8fcb02b61ae4019842b001a0ca408d8fcb0062038412c815b86623f4a006c00d09ce3f9408d8fcb0996078c26d8fe101ee042405f84e11fbe0224953400d803a00347f0815b23ae3d320adc1dd1fae00cc214855f0856046c7e5810902b615ec7f281e302be480c364868d017e4f4cbb8415b83ba3f5c364803308561a3421480bf1fc6056c90187e727a63f4c3568fe708b201f20eec00d1fc20094015800300ef0414235400d806610ac3468429017e03dc0068fe50af63f8c0088f4d04ce056c22a8fd7100e480c0ee92850fce3f4c03b80070491099e0198429001a3f942bd8fe302b6480c22a87e704cd003607b803308561a3421485330abe046c7e580bf0212078c26892c7010a00347e68fd302421aea133c6c900f9077601882bf03b9056e08d8fcb0212157c0ad42639fde46320eec6b904a5063e08d9850823f203c9658207066a090208dc0bf021200cc08d811d023e3f34042818f03ba0b0c16782c9059a3f5c7ec8fd51fa61b241b480670666098c7ee88b11fca20dc7ef846909aa4a5a131c18f059a3f4c1678fd905923f549bd818f059a3f4c033811b1f9a0b3c7ec82c91faa0da410382c31fae1b240ee80e1010a02fc0848033106a4b2c954880d2582099c0c984d30da6098a199c18f059a3f4c1648fd5040e0b0c7eb86c9059e3f64070811b1f9a047c08e80bf0d1a1ad47ee83331026090a131c5c7091a3f7a0eec18f019a046c7e680250056077c0ee8fe523ee3f620c7c02b004a000c13180e301ca063c7ec873b1fa6019c08d8fcd010a047c08e80bf021200cc01887c90f9a1dec7f281df06ca3f7c26a94d30b9203143fd87fd109a204446d9285114611a430983630abe0dac13e8fd52a2e4c5434683290e5e0f1439883c7245e0b747eb436b8da6199c237842d07ca3f721b2c6e9149d098e131833789d23f72131c3371fc21cec7e9888d04c63f5410384cb00ce046c7e68085017e04247808f0309d613947f28fdf03be17241c283e5018a4b043fe918f10224afc45186970d3211a450b846f06ca0dac2b386d723850cde067818f1fb200ac412426382363f3413181df09d63f92131c4cb0e763f4c033811b1f9a021405f80c50ffa204445184cb021200c427484eb09ca3f747f28fdf0b9211a41f286a0831f1cec7e9806702363f34042811d017e0424018839b03ba22344298811031e132c27484eb09ca1ff47ee8fe51fbe228c2e4846907ca0da4440846e831f214c408888d02363f341cd873b1fa6047c08e8031031e1a3435a8fdd0666098c7ea433383ba02fc0848033040e0da4a8b88330326134c41a85c71fbe4aa424686d304cd098e3918814831f00ac012800301c6214c408888d02363f340ee839b0e763f4c08f811d021200cc018891114da063c7ef8a05102a47e47ea85c7308d063e0198a6d111a046c7e68085017e077439d8fd300ce047408f802b004a000c07189110ff6210c429887d10220e6c08480311e021bac40a8fd50f8e081c1b4818f107e098c3bd884103260e6419b83330caa1be42e546eb80ce1b4c3e3877b0dd627aa536c88d02363f3404280bf03ba1cec7e980670066047408f802b004a000c07189110ffa228c4298811073604240188fe514da3f7c2e4846906d23f5440a86eb0da61dec23783e51fba16442164a6d9f9a2814527c48d090e17cc2f34a0580ce1b4c37689eb9c6a3f52488c9111fca135c26a8fdd1fbe20de21688372ff524464588fdd099e3f8448884d31fbd24464f5850b0e2e39ea458c58d0859214e446811b1f9a077439d8fd300ce021408f811d017e00cc06289111fca214c26784cd1fba3f7c2c686b52e8d214e019811d023e046c7e681dd010a02fc39d8fd300ce2234062802b004a000c26589111fca214c41c839b00623f8498e8fcf1fae0f3416e873111623f742698fdf13d61a344198fd50dda20524f5c72f13631ba43e3877a9223135c7ee88b18d6a4e6a446c0250056000c07280f701c6137c7f048818da63f5440ac37f04f91cee0b0873a8d771acc35d877a8e7700c412846a188de0d8ca4d40c39fc2040c7a6844500f902fe0618723017e0abc307c03104a5080e350815e818702fc15781090062030c26f84e909d613947f08fdd1fca3f7c101825906520e143078fcb0ada272c350d205142d183e01880bf055e080c12c811b023e0d1c1a08fd92d961cea1c2c43f305e3d32101c72b018702fc06180b9055e00cc00e8025005600c400180e3070a09f47ea82b10572) (ReplayFast.packedGroup 6 0x3f3c7ef92fb1fba16041b58fe282d713940b5401182ee3f8c00883851fba3f841b4843b03a23f9432885611ce507461c28fe100223f747e792fb1fbe0e7c1b381d11fad0e7e7e7800303b2074c7f28fcd09c618442f08630870b1afc03d401182ee3f8c7e7801123f63f940ec836b2ef23f821b5cfdf09da0d9c7eb93bf1fb61304a6097c886cf0da4bb482d11f9e03dc276800d00060d9c7ee83d102ee00440fe8fe50ca2208c268836b23f605c47ef94d310420f5451e436b9f9e0f440fe882311b200449d78fe486cf0d9c21d982686d33f3c31d982680f307542b2807886cf3f3c1e882d107ba2f4a1a8c4cf08664c5a11fcfcf099e13942758fdf1fca4becc17863909fe3f9a07ccfdd01f23f4a05ec4e51fbe13ac7f2838507ca02240ff806901ee132c00680031e023c0c11f820d042a3f447ea82b10502192c05e87fb25823a1c39b8843257e528420c841b0db246c42b585670ada1a747e5836712690d0e0f181e52fe10cee274826700064e8a179c0031112099e1339584850748b47f24267a9ca3f4401f8fcf020a3f8403180e5019a5ffc03a87e504a6539c2c28fd51076477cbf841dd8d92213a0c7c3e909fe55747f341578886113c1cf4109a3ba3f6a05dc6610d1101ee03d8fd71fce1d2426f84ed0176031c06480cd02063f3c7a681091fa6055c0ee8fd5031e60ec19482b307a21b247808f0304ce3f6c020955b25d61f9c3f4886910aa0d7416c82dd072e1bf4292426785661b24194939d1fa2083c03183d1001a017c14580371fbe0fa40448fdd09a649fc3fd827f10fe27cc13a418f9fae3f3c7a68fd3031e3f2c159806307a21b240068003245a05c47f285bd10160764c0a868d0da1077603d8fd71fce02ec7e781031e9a137c3a481091fa6063c7e582b300c60f44364800d010e0774194922d1fca202c0ec975124f63f44020873283bb01ec7eb82b307a21b242768f011e064c5449b92cb10a20b6414382830a49063e198891482af4a1c05d41099fae3f3c1e880cd0d921aa4a6e872f1fa21b4c97b92ed0fc2467443c83292ffe055c17997f081773f5c3a484df000602ec7f1818f1356038c0478fd502123f4c354819393f21cba084cfe3031e1d2426f8193301a04220c9c833262a1a3419683310e5e3f647e589f92725042615986c90211063e36482af059e0b241668fd91faa3f4c19683c9262a0426965929b10a21f8416c82811fa24adc7a6807d089e110c7ed8fdd07d2557205dc74909be145c7eb86c90006191c7f28fcf101607640848fd300ce02ec346818f03260b3c1648fd91faa0cb41a8883a83271cbc4fc80e2831f01ac036815fb0223d32084c003059a1aa49d140bb87a21b24001806705666114c0a8fd51e9a023c164806b01c501ee7f3874909be0414084868d09de1aa43538f4d1fa63f742898517023601ec7f186471fca3f3c40580ef235a12d47ed407b8886057c7ed84a51fbe134c1f2841b0676225441987eb1faa01ec05d89be82bf01041f0800323b601ec7e587e100da222c03b80bf0835046e28985f90a2d04267f384df020a4f3c3a481090a26145c3829544821326ac9e7800313f201da061c1d929a502fe006802d003600bc048897f1fbe3f9c2698fdd0d4e28aa006c033001a3f740618fcd0242048c05f84cb09ae134c7f28fdf0bc226c424640bf831e3f9405f86c903ba0b0c7eb40bf82363f2c0c78fe5068602fc7ec818f307102fe08d8fcb04ce3f4c05f8109066a057c0c992a682bf057c04382c91fa9057e08d815f1f95099e166826686870784c184267831e3f940ee80c31f9a048c090811b1f9602fc08480311f9e0754306819304ce0962162c1d51f9d092633f8fe683bb0094015800301ca03dc07184dd1fc1063e0618fcd031e0924194803103ba3f4c165825902460484306424983ba3f4c0c782cb02363f2c0f1800d1fba15b40618fcd0246048405f81090062272c404889504924b1c0438089001e3f547ef842106f21a34a6282590dde0d0c3bd4249806209220c7c1dd1fa600c47ec818f058a1b247eb82bf049309243468252858b3f640068fdd0212046c7e5818f1396202444a880303ba3f4c0f1856d01863f340908065017e00c4963883b001e3f5421082c50d1a09643ce834c83bb07747eb811b1f96078c0068fdd0ada02fc08482c3111a223c0c9c0c31f9a00cc018808701123f540c98fde83bb046c7e581e3001a3f742b680bf02121b247e7888f0062021c0448fd51fbe077437695f083bb030c7e6800d1fba046c7e5810906c60de47ec833513964a2c55d419389ca1bb413e81a10919047e9f797410841030e08f80c31fa6046c7e581db017e00ac00182c3111a064c96492c51e99064e08d8fcb03b602140068fdd00ca02fc26584e509d6137c3fe8fdf1fca3f8444a83e50ada0e1420c411f82363f2c0618fd306623f5c08f80c31fa600347ee811b1f96064c7ec81dd14623d3448a8fce83bb3f5c0c98fd90d92046c7e581db010a00347ee80bf021260f49634193823e1b240618fd303ba00347ee811b1f96009401580030996133c0718fe102063d34a958fce823f1b240618fd302363f2c0ed800d1fba02fc084803301c20b3c1648fd91faa0cd41b4811f03ba064c26985c71fbe1ca42464365a60e3f7a124c00d1fba046c7e58109004a00ac00180e501ee)))) (q (q (ReplayFast.packedGroup 6 0x3f7c0058f4d260e22543f5843f01ee01f2013cfdd1fc2133c0058f4d087e03dc0798065000602444448fd3042e009c0fd82451fa907ee15e82f4804f03cc001809111123f4c7ee80f700ca002c7a682c301c6009c1308fd50dda09f41d781fb1fb10986267800b1e9a10fc07b8245856e1f4a11fc2bd0d49085e008874b1fcd03ce7ee80111fce05ac032801100163d341e38fcf00f63f8427582171fca03cc448421780163d3403d84e506ca3f82079c82901e50816008807a83ff10fcc11406580223f9c032816b8e9601fe16182f480cb00447f3874b00223f9c9bf801100ca3f4c16f807b1fc209fc7f3800b1e9a018c03f8fdd087e133c1228fe502d63f4414b8fd5010e0adc130416b840200fc9b7982282b720c43f4407f8d1a01e600184e900e2038c017842a80cb1a3400182bf27460354ac2806f100900460058f4d000625fc008868d00f23f4c03782f329ca3f4403f8fdd00ee019203fc2bf00160cec7a64079802225fc00186951fba0b0c62e40118022002c7a680711fba111452e801100e201bc03686bf2b02590c008807100de002c7a68fdd088a3f4c03689f71f9501a6933825280cb08147f04013888a1f4a008c97f00163d34001807705863f8407180f7099613a427284eb1fba3f7c7f293070112224c95f92850e561f4401f8fd129ca3f4c8df88331fb23f5439394c906f20dd4a8c400b800601ac0058fe712fe01e4346801100263f5c161807f0e3a038a009c0790d1a004c7ee800b1fce01a40328fe080d3004403c868d00263f740058fe712fe01ac00184cf087a1cdc0ad82cd01c6139411f8fdf11660f94494401180f200447e986b70d62002c7f381011fae040c7f0873700263f7421e84cf0d1a3f3c00180691f960da427f88b3116a4afc42a841f125a157c0acd81f1fb101a60088fd300163f9c0808fd702063f8439b80131fba10f426780e500f21a340348fcf00d600340ea815909fe22cc45a88af257e215420d8351083e24b400783e51fb63f6444f8fdf00a615a4145415980f2040c7f081011fae039434680131fba002c7f38fcf0c723f940ac82b5306105660ea843d099e01a40ac888b113e003c20d41598e6e4bf2008c0131fba002c7f381031fc210f426781011fae039403c868d1f9e0acc0b5801080f3004c7ee800b1fce3f3c03c8fd30d2a0564072810102063f5c7f080110566133c21e816b86d253acba1415980263f740058fe700f23f4c34a897f1f9e01ac001815902b63f5c03b82c302d63f840718fdf099e10f427583e51fca106c8f0892e82b73f4c009800b1fce25fc035800302b6038c26f80f91fc1056e0058fe700263f7434a8fcf05920b3c7ea8fd910664834496415980263f740058fe700f23f4c34a897f1f9e01ac001873100fe3f5c39b8fe109be038c1678fd9079a0f545ef407f80263f740058fe712fe3f3c035800300ee0b0c0b582f51fc2038c7ef83c701ee133c21e84eb07ca3f9420d81d90c72224441481fc80f33f3c166973b29ce5774a6e97ff1faa007c7e891e3010e004c7ee806900163f9c072810102063f5c7f082b10502133c941401380f205640098fd100fe3f4c10b95dc80ff002c7f3807f1fae01e40818fe10e6e004c7e88fcf02b622d442a892d1fb222cc9658159019a1b24274800305660804c0e82dd05b609047ea83c704fe0ca451283c5085e10ac1ba8ef6802705640058fe700fe3f5c03c81031fc21cdc06694dd1fa60acc0ad88b510aa004a0adc15900163f9c03f8fd700f2040c7f087370d9213a40ad842a82bb11b47e5415980163f9c03f8fd700f2040c7f087370d9225fc035800d0d1a1ae47e982b302b2214442b92cb116e090c0ff82011fa2014401b815b87d20fc47ed8fdf089213ea0acc07f1fae002c7f386b91fa60acc03c81031fc21cdc009407980fe3f5c274800b1fce25fc7e7806b0006038c15782cd05920b3c7e98fd51fb2081c03c868d04864b2c428932723a901e67e782cf1fb2075c1648fd5010e01fc7eb800b1fce0b347e98067055e1b2403c8fe10e6e24b4428884d2596227c98a84cd09a20cd47ef8fe51f960fc44584111a3c64c7cbf740798206419a032d2711fb610dc938810300164acc65c8bf080271b24c0740118566133c21e869509fe22cc95f92cb26b5002e1c28fe101ee3f3c0088fcb03aa01941b38fd72ed2002c7ee86a72aba51e40ae8fdf1fca534c31c982c80170e147f08fcf25f63f7c27280111f960034001800b0abe15b47f28013010a3f3478285e127b218c2009c3671fae5da40088fcb00ca3f3c0ea83851fc203dc26792c11006227c411800b0ada3f942af92fb1fbe1394001982b0c6618c42f087cd295a3c6c7ec400b9f9e00447e583851fc203dc1b38fd72ed2133c0ea84c300165f9caa192af0866004c1948fdb08424ef434680cd04ae056a005c3671fae5da40088fcb070a3f842678fcf03aa03dc26180791fc64bec7ef84e5010e002c0078fd502b2108416486ed10061a34397882702223f9431c982a80f3133c0ea843b0aca01e400797e680f310ec03c4367a7060e147f08fcf000601fc0b58fdd25f63f7a008c6bf002201ec7f041d18d9260aa008c0111f9e003400181d103b2075c0e98fe51fb23f342c6858f1fba4bec7ef84e311ea1784242926d06ee11920e8c00306ce3f5c9c1816b0022) (q (ReplayFast.packedGroup 6 0x285c20f8fdf0d1a1a547f397891faa0adc3fb81d905050056008888b000a003c0828fe10006157c066800b1e9a099c346895d0b123f7491d94b8802706142c08fdc80231f84002800f020a3f8400180e500163d349a18fe30b023f7421f807c801f000c0078fdd0b023f8c7eb80111fa60acc0058f4d000a039400a84551fc2004c0ab88290d1a4f4a00ac00b1e9a3f5c0ee88270027000c0078fdd0b1a3f942c08fe31fae3f3c0ec863703a1003e7eb80111fa60acc001855f00261f84445929b001e009c03c8243002a1072013c00b020e0012007c0130fc23f5c0088fd30566000c2af800b1e9a10fc2218fe11fc601e42be800f1fc9004e0058f4d000a039497b807500fa3f44020844500c900460018005019a05a40088fdd0b1216444ae4011800605a400280e5019a002c7a680110fc24bdc51c8fd08023222c00181691fae157c0058f4d00223f9426b80130562162c7ea4013800a0334007868d04ad003e26b888b000a03940058f4d00c61084007864b113d0046005800d2459000e00280e5019a0324063800b1e9a003400181710bba00447ee80271fae004c7e98341068e0cfc7ec82b5079260a43f087e910f2215416c807b1fa20834a548fdb235a1a34a6e407b84fe0f2415a8329000a03341408fd5042a09d41b183a08027009c0088fdd000a002c0098079020d004e0138fd70566002c7a680111fba003400181710bba0ca400280e5235a091c0098fdb25363f9c3f09318804f00447ee800d000605c400280e500163d340828fe1087e009c7ec807d0fc21f341044027800a3f3c0828fe100223f74006800302e2177419480e500163d3403181d7004e3f4c15d939d1fa201ec34686951fce1d2c33f8fdb26765c447ef87e527aa0fca03dc00501ca002c7a682bb1f9e075c0828fe1087e098a032c2491fb5009e002800b1e9a0034001817100c6099c346964110f63f7a008c00d000605c42ee8005019e002c7a693590022041c99d983e802300340018171000a039406780c900163d3408289391fae474cbbd9313056a19a43d081591fa500262d485af1c5100160048fdd09d200247ee80051fa601ec0088fcb03c23f64001807129623f5401387e125364e12008c01100123f7403880051fa6003400181710652009c3f0929b262a3f5404786de804f00440328fe100123f740058f4d2f8a1a3a008c0651fc200247ee807100163d3400880051fa61b2400180bf1fb252c47ea80270d1a20cc94d87e1018216042b140c1800a3f4c00180091fba01c405f8fd929623f54013807b1f96076c7e6808d3082038a013c0bf1fb201ec01380f71f95009e0328fe1004e00247ee80110d92002c7a685810b1a3f8c7f284550c6a51e40ee8fdf116613e40c794c0817f01ec0048fdd03c207940ae407b80f63f5404780091fba01c400186df00120cda03dc0651fc2009c0048fdd002200147e982b300163d343648063010e545c960868d0fca5f1499b8fda80cb009c0048fdd00e200440028fd30566002c7a686c900c6000c26d807b12fe038c1648fd5010e019496095170fca1a349ed810880cb00247ee807109b6000c03d897f01c60b3c2b78fd8804f01947f28011000a3f4c15986c900163d3401381f91fb200247ee8071017e47da032c011000a3f4c15986c900163d3401381f91fb200247ee80710006134426a8fe11fbe0b3c958402780123f74038800b1e9a00440028fd30d92003400185dd02e216042c68fe31fca134426a8fe11fbe01ec05f92b108b201f441282c90fc23f649c88fd480130034001802701820194004855f0bba05c2013c0051fa6009c7f0807900163d3400882b30d92004c03d400980ca01b407c84d309ae3f7c0048fe481f3009c7f08011000a3f4c15986c9023e01e634a807a8013009c7f084dd00163d3400192b1001210e41a298130a2100260138fe1002200147e9800b1e9a01ec16486951faa20cc41e929b112a1f8420e80091425019600880051fa6002c0af4027882a00440028fd30566002c7a686c9000603e421f84cf004e3f5404782c901c601b47e582c5127a0192013c0050022105407c80271fb20b3c03c80f71f964e4c0468fcd03be60e207bc1e3307102f62eb81a480f300147e98087099e002c7a6843f00220acc364806580c60192013c0051fa6081c0134065913e2462013c00b1e9a10fc00880051fa60acc3649199000a0cb47e94005859a00147f0806f00f6000c4bf92ce800b01bc00886c900163d340318003004e3f9c4bf873708ae038c265806509d23f7405e84eb09ca09647f28fdf06520d0c04480051f960d043eb8fd8800b15b41018a17000a22543f581fe80cb3f9c89b868d00163d3422b80110d9213947ef89fd260d009e35480271fba00440018253017a4e8a013c6ad00f100460058f4d1fae00447f3802700ca3f4c15f86ad067501967eb802700e2000c10b80651fbe02449be406581ee3f441028fd51fae019410b81fb1fc2009c03880111fce000c26686af1fb20b0407186a71331085e7eb84e9004d08160fd8fe11fae009c03880111fce002c7a68003262208fc33f84e10e623f6c7ef80410896292a07bc1fb1fc23f5c013807100ca000c07b87e1253652ac7ea84e9262103de0058f4d01ee4bda0fdc2051fad009e008807b004d03ce2528512804f3f740328fe1004e) (ReplayFast.packedGroup 6 0xe24573491183da0f64974490d921a071a487c1c7039e17d4b614121afc6048406b85f308ee5802486caa3035523fe3bd8323023252a2158c08705624b0247ac1050a2d13162fc85070eaa131407e84c52aaa12fa46dc5a3243a225c22d48d98f3a18643e748c388c23ab245bc26d0cde087a45ac6d12afd22ce37a80bb16d50bce3ee873e836f21c443a88bd103e23544c781b70c6e5ac203cc51f031a1ee403c94290c6e0bca458c51f29f9228e27a8740913f1bdc1d3415f8a4e057c2dc87f7101e0fa42aa4895a2121ea2449c5af131d22463d29346911f49c4ba6488d89ee5632444c3fd01752206272848490a7214c595487f873a215243ec6f50dee348a43dc6f5173d21e6019802102a5215eb4c94f290ab063428f8b592eb9214e0978df290a3486cbf5484f96720d6c582484d873a5d72422d00d11c61dfc1ff84f10b5a0e9c32081b520f9210e3bf878119e921060fb8986907f1dfc3c08b94907b2f541ad8b9290772e7c593812f1bdd20de29786252ada1e6c9e48596906b2a542f248338a86230c273483191860c722bec52f0c4a55b43cd87cf2c2a07a4bf1445f8afa4332039c3ff09e2117cadc807327ad15f62be93c9290d209629786252e721e6c3f093c90b3a4334391946a90471dcc3bc9226904304741e743a1874217aa090c121035120566d88b9e902736b41ab8d369023181c27881d0901f04e40a48036901b1bf475541b7872e06da34ed3890d39202e21e96e888ef11dcbad428f8df20a3a404c0872f2d1cce3ba87328073041401c48078e2648fa402c6452be9200e13f8cdc8fff17f478b44738bde11ca3fec0f12f311fee173973e8fef16e4bca47eb8f3e5c6a3f4c5f928151f862f894228fb71c0c9c041ab83ce06aa3ebc30123411f4e3c288fe877b0ef494647d180d65c2a24ec77f09391e563bf890e89af135cb4a42e18e1a0b8239dc6fd128d1cce29a890c8e3b17bcb2c46eb872e504236fc5f52b7d06461859690808706443ff80428dbb016c92a46d9853e0052079c4d901e502f60f58115038202f2221c7712af1076e0ed9803088610ec21a8fae83b7076c36c844f088e3ee236cd15f08aa3eaa0edc1db22c11b5e3b7877705b11b263dc930e8d77052c0af46b79982096235ac63d0b9a13b423097f68d5f17d4a3b46a58bea5cc2350c711275116de3ca85b68d3f1c349d4469da39a066234cc5f32ad9177e3bc87712b56177c909469784a6539433286848d2b0ebca0446938f9a0d2a347d4e706f9092637d82488ccf093410f464b8efe50a231dd76126be155a31ac5fb26ce0f62313c1450309186e48d87a88c27578c1bf46118f3a12ac18483bb2bc9183e0c685ce8c1b17ec32945e1824e34822eec65f2879172e2fd864c8b230e6437e89308b1f1b4447d458d8b7616522c5c5f72de516162fc963c8adf0294759456b8b564b4a0edc1db22e915a63668ee2836f04bc0db4567a99e58bc5cf4565a85a15946bd835b1b9d15961aa83571cb5158e2f9870f08ee101c26340e78106018c07394e88073137c01c4215842a5cca2b0c72701c514663139688852b0e6404a91b90529144608e831289ff1bfcbe844fba7da523a27cc65f2cf513be69793a689cf0bf41c4831c89c30674b4342cb869a0d3c165806889a31c2434244cfa9860c82261c04d02f512d6180969281771c0c05d420582d249cc10295f72da112a6297943688db5b3c9cc446b84ba5002234c51d0f0e53f2232c5a70c0e4a7a210c7b52a39107eacf8da280fb1984060870f0176417c1078057053601f220ed6f52f4a505a20dc6a92e75106620c8ae9070e2b9a20cc39107162c7a1f9c3990726320a1f2c399071a31da1f0c0712c950e9e3bf94668743068c0d481eb0bc90e7e7d784931f59011601d8045008e3e3a1c2d3a708510dae26485f3091a13021b4c4d70ada10821b3c7990f9d0d9695187ce86a31354a5b4347839601540e441cd80b6015c0e64345823257e21a1c6dd01360db219dc301294e48aa19bd3bb046e03e2179c38d28650b7608a81a485b7015405842d9a74e10b2166c23702bb1f0c0ae946906490b1629b8535239d0aeeb00877a856b2d4c74f42afab1e39f474e42838de20aac2728a28850338646c583551a29099e30d968884c700d4130c2c904e909662d792d284a31c1c13782aa849313d439c4247af221f12122c1650612573a121d6010649085e206954e842b5d149cc42098ec21d74a14420580b601440c04203860240d200bc77d002d07fe38982ac83f71bec77441f99d5a18f43b0851883cb07ac93641e1882e1a7a0eec781280d076ec01844b1f75074637b84671aa626b20c7c71f2f82038a002c06f0009057e2dc944082bb102420885532b8505661cc86ff28c5055e1cc86ff288d047e37a965482131b0c39c40f98e221a2207bc70704de1bc2060c47b271502fe11a8151064901f605780cd01fe488c13b407b81fe02ba03cc7b70efe3282032c7770ede0d2a013c6fd0cae211200ac0fd00ae02cc8e592c2802717243ed401183d2071a007c4a928de0084b12400b86f25334a4c926d0bea601a001c0031f96002c349400d819a0942002c20d2951000e0018169001e000c002800b1e9a00347e982670f3e0052006c0030016004c008888b000a003c7e781051fc2000c2af80e500163d34006843f099e))) (q (ReplayFast.packedGroup 6 0x1f241ea4d2180e201b4035952f1ede34848504e1f87ba01f26bdc67f03b5283e036806b02f5282e21c867f224128062dd8a3693e31814b908a010a3e1edc3918a0b29b21f3450795770dea35ec4f84895ae4228043cd807d1b8e1f3c64e8323073627c4093838d031a224c45c88c110da249444a4dfb8da21a0a6f8c5b91df9371e038806d2a4536c606d80290e0e1c4c2434d7b871a183a6a9c38d10a934fe21c90f894db01b40358a6c9a43112c7b84cdd8b8628da655c5bf146d32865b2807c9927525ca844c5d80fa035c01285ed26d656ac0d14b5d8be251725acc5c709092d5637a91c296a702b40ff4b4d8f6a5412426c387109929b60a1817a92ef053cb4097828bb726244e8898280fb176c5368977169a01f44d24b4d86b225aa536c79d1bf5176e4b289771b8e01f6037806d00fa483c3cb844323d2170c5a645d98662445203ed2dd0d9a4b7436791e90b7a4b7406c80db0e5e198438180c90f2247a406b80710052009400c85c10b8626445b48de30c0a0d945a98b5502a60c0c900877b0bb61f1433f8539015e176403e897d132a26244cf8981082e29b25aac1430a9d2d4e927854e966701c4037806d00d62ccc197832d1ed611148454b4d80e201b42a78ef31bc52d0e929854e967b3d9c21c9082966701bc036832f065a424258fd119212e0cb48454af196220d5c57d4ae995e20e5c62a4ae7831a599a55ec38b071a2bca405c80b1f8e5c9c8bc4ab98f0a1e245da49ab935616e4920814b24b20c9c1ec882114d60f72551c14b28ad29ae8f2817a94530b941ee481d8eee1dcc3bc881d0d7926ae0a59259064e490c4d58a29018e000495981809453052c19392410ef2156402f830714525d62523c6f105925dba163c2c71045202e861880b1f7d28ae0e784c3a93e130a514c305248127aea73958893cf1c3c20585fd2a69048e09181c892b70e5c55e49198bfe1572359c6fb14d51ac6332820d0d0908561e197a4836716ec32841118222279a0d7c1af036606c483241af800606bc80841b5831a557a088d059036a06bc7fa4013838e0664936400d80d6014410691e3001a031c06680cf29ba004c08886b3042a0fa4afb8a3d085108563d080c700d627ac18093a70429004e1068051001a478c06694dd0f421aa43588a2b12320c043bd8aa312ae569400948ff886e291a009c05123c601ac06383010f4227f451487cd0196496c3bd91af2356146c3d6871b0e4632dc47f806b00a2478c0638301147a496c08191e525ea130492c812702f2194430187c50de6004c11b895a955345bc8be84332309004e2608651044208dc0098df911e62aa43be839328522ae45f440138026425255cc3930efa23ac4828ab919563a447678df104ba055a55cc77d0d8e22344068ca6955310645548b4b16861df4a144aa995522d545a68d3b16c12aa65278ab922b1256e32884c115522ba45738b2d165e256c5984ae789822f4c5738c7b12b631f2574ce471c9e181c71e4ae78ca22b9c70f8e270d8e34fa573c09509e640f2554caa921a63744596818d1c1d2a8e028820d001a2a8c48cc05123c60334a6e86a9041a00347718918957b5c8c097883095772f4c5c8835b17ed2ae63638ae0923301ac028820d001a478c06380cd29ba1ac48f281030d5227ac55e87a115721a0411e92f515760c2449c89fd257628f49d08cb7123247ccaed4abd8812599255dc20d00a2478c06694dd0d524bd48f28051047a27ac34087232be20aa2554d17b230610f48c34a2b80a2478c08180cd29ba1ac4354820d001a1e84063806b0b3e2aa44f586811572166451585352cd643bc8f796f10e7928ae0358051041a00348f180c70b3e0334a6e87a10d62033c3548aa913d62ae42cc8681047a032c55d92bb14552aee2cf83092bee0c348f7817f21de523c632873c95730cfc0b489fd07452aa62cf87a10206031c0358301147a1dec8f791ab0e7a19443e68a29154705cc92c4a6da07245c424b915e94bb0d645b84013a29e45248ab915122a6431c24880128b331e8c2cc94f30ef228f2527c2d71589292e8d5855a947b3a3cb7144d7810a135a51ccbaf17b20d646104a318f4e43a2515c91902fd28a63d08a12944b203c2ac4a17834e0492509c301069928161e583d1212501e61c6807893fb1dec29ac5370a6a00da4fbc393071a2ef24f9cac915c20d6456649eb8cbe5d3a4e5c3f7294d26fe0aa81d5210a078c85c49b18b4a16bc60c48f3987e2e2416b8be491c3574407088f482330464a47489d8a9647d222ed48f2fd61a22085c7972b5a042cac38b388217042ca448b3c8217145459b9253166626645988b2d082e147419484f70d86236c1fe83ff165e042c47988e10f16181c59a807d0d36195c59d410b8f16147444e88c1119623a4a468575021611724ccc797201511763c592dd0d7e2cb427b84170c8211749708574930f16943e9495d897a4f9a4a3c4e501ed176e07b826f0e0e50e4bf287c50bb61e448d7877a84cb0e341c48b0a840f081c15b8264927b5e6c7ba81d51ec924e613792f0926f301404a8ade926b1394b9a4111a6a61ab401a8111019a094a372c08f0dc90dde0f483772fc524be336866f101d24b61d7837c823f57a49fc811e843b08743f0492986623dfa42bc85723e1246e2d885af1925003600691e2923301ac02797ae922b) (q (ReplayFast.packedGroup 6 0x141432849c78cda3bda4d9d31b17e526be18483bb2875252e28e85a51295269630c9436933f1864b9e909d0bd12656a3585ec93230e1c1c68b2c88bf1e6c22f8836931b00643ce87cf07864c224c4d3b30bd1260ebb190d4930300643cc872b215d25f618083848adf00640fa85070e16188c38b856f282d25c61cd972e92d70e2c1c48c4692cb0e24b0749498f120962406c713015a0aaa3dec38b2d8d1eeeaa592370b991e4e00c83d9076e5c241ee474f93664352380c03118a51a9639396b68adb07b41b2439f8b4a53f219ac26f2d0a03da0c4c4110312156a139d4372f4e1dd449a40c981921ed41cf856d04e60cd43c887011c2a39ac3dd874f28f6181430c86251d021a94ad48b470f262e7ca0195770bae544cbde47bb84e61ed43808e6b066a15b43a7947b0c32189474095a90e020cd43a78cfb0f76561c39747bb8f6a1c042b6833528f61864740860504e639ac1cf8e1501920b246288b9f0f262d1c0ce83808e030cd43c895ad0e2e0cd4139856d073e032438086050c32252438187cd1d525e2c4b2807d0f76385c4b58e6c8f7709cc1cf87bb0f7a20344b88e09165a3244705812f1d3125c63dd89710f265bbc72e8c8f11ce13d416b893a92e31eec5758b4105ae13d44e389ba901b0cd4139839f0eca38445c08e69168a14fc45f87dd2cd220324b2d66912c925ae7418793169125966788d0d15f6344c62396ef18fe20323c9c765025e1e4a4a4c3350f2215b406483030e9e47241bf837d2f165ef249ac5f308f60304bb685e88e030cd43a7947a8a9f17bc17943358f6a2fcc38b87230e0215b419a86250f9a1b442a7437b8da21f6a19ac9350cc215b406483350a5e55bcb0a947906f617b219ac70104e603243a7961f0f9e297c8ce95c12996527c19a49358e0209cc2b685c50f36189449a47018cc21c0c139856d0c3217bc38087230e9e1f3c3b894370bca251636890ac926b1d3c3e7492f803214d474a80368dd317bc30c87750dd21792380c5ef0e021f12373c9af1d521b9c4a24273803203242b68273248614a44978661121217c42ad841125265ab43bd879d28c217041cf885a925f09cc2b694610b820e7c06487b51c2a3a2c1ad924f173d09ce88d82728f8f00649964273829615b42f88529073e24d413985eb003215b4484839f029624d449780c90a5209cc3e3877b06f70dec99447c78ada09cc3e387e084e700642b6890902920324241880f2d5a09cc3a7837c926b1ed470a8b9f06b63a2a494c5b928c11d3e3da8bf3125203241dd874f0e2e24a406483bb0f9215b48f487ad0b3e1afc49a83550032032433089f917220c0c19082c50ef524d603e8d891afa1c0c75487c5162217bc6c284f5049207dc75b4929873e2f4a3c9c53f24965bba3a7cba906b22fda2b6c7b717d9153e06487032afe1f6c3e2972500be17d42f985d70baa1cf42e2978b0a1e412c20995771e823d14785887909263c4c6828e5d025e2d021cfd6a501910cd639e85c51e923ce47938f3d1e2a15b419a8d80833f56ac3b883af06ce297ca2981a1033e17bc2f2824716321c2cc1042f38c32193206dc5f52e5103263dc8bbe80fb17cc99540718c4a165a037c367073627d41b6406d8e1e47b2035c7b7238d00a6af386c7297e1aca012c39f1ead006600c8cdd0049006603e83dd12fa0094036806b06421dcc3d680c926fe00946f1860500fa0b4403682e70032446c012806b06421dcc3d686bf1bc618146e38327024e26440378a87154a29e427b8029291901be012806b06421dcc3d686bf1bc618146e384cf0b3e0c9c09389910c0e29cc549898f09ee00a617988be8033201c03583210ee61de40648029003231746d889350f8a5c4c155406d96860092035c02519ba494c2a7802519ba494c907874f13fe1e4c547806b25ba1b3c012406b94aa264406d80c900da2a4c28b84f70d8601ac1988d210cfe428a035c07100de01ac893912514163e7a44ac43922411e4e3c980248e9f009466e92dd0cfe2da4012920f12fa00946f18d210ada1d3c198896a8e9f00944c8807100de267c89245db8cae56da06cd4bf0f5101ce4949087211100964d280d90d7e01cc4c88025131216a43c387a9123a22ec03e8a0f024e176c0a5896481af17140c0407381b21afc4d28025141e049c51b859f195626242348982804b28046f8898312fa26444b889a501b21afc2d78a6d004a1ea448e88bb1246226c03680731c3e1d3c4c08a0f024e263c91f898c804b5c7c2d7877d0d7e035c01287890f0a25245039721112a06944f84971932226942d780d90d7e01b4035817b024e25c43b087a9123a22ec4ef497181b21afc4d285af0a7e230449287a90f1254e403e493f8eba1d94a7e48938a3a192a06cc9a501b228da1b7c2370e22589a06cc97d01b2049c50740d986de16e45b28ca114da260c4b5893f1666036419092011b8e25c4302838d10aa5c844c640d986de16e470f8b650b76260c4c8859f01b20324036823705e2536438489950d8a498448e89231176226c4498073131a48fc4c0436f8b3e2d94650807d14da391c5078cab07b2049c1cd96a5130626244b5893f12e2176c28e82ff071a1ee445c864b10da1bcc1b787c5031a17bc4c64e478b8a052c5074b6580fa25965b2896506ae25aa4efd72100fa2d94449972b13bd38d638791b49c53) (ReplayFast.packedGroup 6 0x1c5c3ce897f00be08f464794770d1e28dc1848823100a03ea349d08514e6425c99b871f042a25fc39080e30e2e1c2418a879d0d7e103c2038503154a1a3c3aa8a070d2e03f496486930cf24fb4599877b196e270cbf591af06b6213c5e946938e121e7479c86932b89425e8428a73212b1afc9ae90938cca42463bb944a802b25fc35f85030d1e1d5400a836a9faf10247eb508b881623ea844c7b51875421e31293caa10b1c6c833c35b1caa3f9a82ec315072a2ba282cc97f0d7e1a1c34587750cc619943e1880f0ab53eee2dc91351f761f0c87750399c4a1bfc644459987d216627e9c9f51fa53fbe7f786c716ee2fcc12e8bbe9fdf4ae45c34fe797a61b1c5f14115822a485a7f2c7112e053f7e7ef8be29fc7198c33281509fc3037406582f09fbf1b045ef4fdd973a0e245e542bf84a60afc1534fdba3522e1a539ca730f4a249a539c6c70d8a30da4d8c9b114e53f6623e8a0092b3197c3d0897f0d7e32e4208840912b23bba7ebc65f08223bba424c28f109222fa7e9c80f2df53a7635f90ef12fe1a0c3ba876f1d39213e362884f1ea73ffc222843d1ea63d8a75bcfd31d6d3f563be86c517062b6c8558c009fa71b142d58c1a99031b145ce4b3599020e6459a46b18e121ac4171416d82da0b2a7e8c66504a6019271bc97f0d7e3d340b08c5c8d631ac41a54e2b826a57f2004c0091c6e16947154fcf82c20d3c0068181822e06027e6c7a32dc93f2e0fb95d69f831c249ae93310d093efe2a2877a9f77149cb1f96992f253eb63b482a882af2ddc567815717cd3d363bb8f4c9eff15343e24f278eee3c9a7a4c97f0d7e3d227b2c97f0d7e3174647935c9eb7049c1d342e386960b8c12943538e121a0c3bb876f0cca57741a94f4d8ede3c6a7a4c03718ba101c9ae4f419402198c25a4f3992fe1afc345840714f13c9e0de86849e370d3c1a686b12d353c5e281947290af25fc35f90ef0816279c3418665101d142e33188568a07142c28180e29e2b1b146164de38f3a0f0c6f149198bee05142df89190ca6544c25b81ce9e2718ac3e74eb3872e04bc3254c6d86b634e2099c30902651a3e4bf86bf18d904ce347813298db1c3451b875488331064759838d073231b2782c01d0165138e54b84e30bd5146629785189e0705fc0c1804f23ad3bf677e839507122dca2f5c5290be207ce1d081150bd505be0b781f29e0357ec9e497dc9dfb2e341c58b6e9de714a43bd4eef93ea3192539cc090b523032295c1650691120674f8a7282a30544240440d8bfa10342ab8555080a203a206c5fd0a5627d4407840d0ab93b3e071979128313ade5f585a517d13ace1c984189d570074053890e8d731ae42ca4e9faf1a155a74ec6dd0ab521061c988408fc311843f046178dfe0a52240c13f006d11f6186914288e7185c2f2847321aa11f42409624954f0eec5534e9987360d0a74ac161006d20c628e812f106214fa748caa50ef508be1809259045e0c82747cbd306b22ea2745c3452cf53a1e2988c909d071c2c91f4e81815a18040e54e7d82964172590c96519be0e5c5904635aa0618d42e541ab8bf64f640e492f5035605f273dc3af0e2e56ac66e81eb2812332a739c2ff1c9f09747274c6f843609ea4b5cc6f12d6337a734c30903d60dfa72fd5e306a51a8e9d386a29cbb18c41b24c47acba311a72dc25d2b69393e2338521031a48e42e94e478c461932466c8cd0ba5387e3cd86250f9d3746302864c85e717dc1794ca18f3232843bd4db18296496222fc62508bd2646bf089911ba127c6327976306c90a064f88280832b06545b449bd8c5a038a24dc9bd1b6100960128fc10922126c7ad4db19b621f3a708c3b32fbe2d926f8d6c324da378e31187ce9b8f5b0cbd2926c9b631f84b614c6f87120e546374a938c42188c1da8a929b470c241dd93df2392352a152c2f5054936160a285ff0b7e073c32984b7123127c64f88d6b06ae33c26c0caa5069d35f605681ce9a430d9400887ce93070a9c15580fd05e912ee0f4898321aa12eca844d1196220c8a20ec71f08393376b3b95aa949703342894a45872e0e646234311948a069418896569417172c30686231415067e30c819e816b03f405a40198032292a372c0190dc9166600c859899570064b7b49fd803227f229ac0190a6928f600c8a3c944b0064512415f8032057a36ec0190db9203e00c880e8ac300642b042058032081231ac0190c690b3600c82cc8487006412142c580320b1219bc019066d0d1600c8344994300649264c91803249920aec01902b90aee00c82ba883f006420f433b80320cea0c7c019031d107600c841c991f0064a544a4d8032293203bc01900ed319600c966a98bb00649dd4c53803242ba628c0191a212da600c970896cb0064b7a4b4980325c025a2c0192e652d0e00c941696830064b0e428b80320a2a3ebc0190fad2cce00c8da28277006409d44b5803212d209ec01902792c4600c96008a1300642844aa5803257da549c01918c92a3e00c963a950f0064b564a79803250aa539c019264929b600c94b094ab0064a3a4a3780324aaa507c0192611282e00c931c940f0064917422f803208ba500c019239d27fe00c91d081c700640714037803200da4fac019235527c61ad928093bf006430e938f0b760efca0b850d0ca1141600c83030c3a4e3c2dd8721077e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x884119823b21122b7c5c38b4507ba0b8c168829518090eb635f871b062a1b1c63a85b1075931d637991a729f52d9656f8399170d0eb665c83fd24020c9c5758f5a83bb07741d681dd0e3600143d286c70ac92bae3dc87b51c0507763d3871b1bea0774574c00514630d5c5d4468f87fa32e20eec71b0d8e07743478c5507165a94676468f872a0e24b528c7483bb077438d8df483bb1a3c363871b0cbe001435f83571462372c3da81dc8d1f1b1c38d80050d7e1a3a41ad75308251dae9c7861d0fd22d92347c65f0efa1dac5cf8c550f6a1be451896a50d1e33b23b5c65f0ed60884a7d86f310691dae1ab8a310ed61ed46e54835997253ec1fe87c30e1e0d5c6e58b1b15d21ed474b883495d3372c58d8d991b8629163da8844915b22b474486f9192d22b637a86fd192907761ab8dcb18d61be424f8dbd0bea0e9c0938edf0392359c0c381dc8ed722b41ab876b1b9631ac58d86f91d6528c61fe83ff11f636641ab8d2292fb2914575839515f5256eaa58d4692b32ba482e8399161122b61ab895b163522165dc83571be91d963b2853c90970e641c98b74906b53bc1d3851d025e3342418c39710611d9e2f783a08e6f0e641ca8af68d1f0e2c12e94ef0ece0dc225ac38d07162b121d6c0050f4a0a02092c3ad151d00163ce84b5000a0494381871707a629ca27dc0dd2ce104f6204813c87a7197c4bf86bf21de1a0c456824d1fad0496002897f07a6049427d8301046608ec4fa8cbb14e513ee27d812587a600143ce86bf0e121c6c877812512fe3f640dec2332bb904964bf8005031e1afc38490ef0e421c6c1e9879d037a520411c869f13ea203c5528f650ef6058433c8fd1024a2d741e183bb034d063e39085f71bc616fc0c741bd8f3a00141e9870927da1afc0de868f0e3e1c6c25a873707360ecc1dd8cb70d2d201633c8fbe8e6f1e7478d87cf02ca18c2347c5f11de619e474e43d3800a12d435f90590822256453987091c6e13421d1c7750c3220d2026c04d039d0b8e20388fa802b0f0cc0c4005802a0014539428f81fa0b6a002c723002a25fc3478e551fce1afcbd580050e5a12d49cc93fd06021e7465d82c50e5625f41718495100a37e438787c30de637a4006823b0442146c1778de301c6496c92c80b7024e041c1d1839b0f9a19342cf864b051d0e8e3ce87cf0c8e28c2171c6bf0f3a1cac4be8de9060232ec4bf82c5047608cc396865f1bc61a0ca2183a30bf214241a687cd0c9d001600a800514e50afe994872709090abea7382be800b1c8c002428f8efa1f044258885055e0f445bd8bc3051e3042157c3d316f63be460940058d1e1afcbd58015000a12b44bf8e5505de0c0465d87a5096a26c43be85c51fce510c2879399058a1a0415782e307820eec9fe8fef100a44c4895913b1262112439b8e771296304a171c72d27fa12547f782e2800b1a3c18086bf0cbe12d44bf879d0f4a1c3c47d85c50d6253ec7e780049bb30e245de4cb78f4a1df41ad856716ea58d45de4c8196d20f6a43ec87d173d213e02b805b039d1f46a778e648d63197c6f483e911591a3e00a84fba0ce37d2171d12d21c244aa00ac01505c625fc38d879d0466577411d83011eca00cc7ec4353959a2ef40c68bda85c74e6400ac2e306a6017c33c87090e3e25fc38d84b50f3a1e9435f86970d620054a218ea1047a13ec3e783c326ae2d0c347850d0206519227dc79d06a60b8c02f871b0d2e1ac400a93a11d4208f438495dd265e1c5c184872110461c7c4bf8b430d1e28dc07f82a886a713ec3e6835289f70b8c4bf871b096a1ac434b87090d7e0d4c1e1935d0dae1c8438f8b430fa2263428687550d1e193c8f292d927da13ecbc8884e8fa30b8c4bf871b096a3adc3588697002a1c2435f944306a60f0c5a1871f26ba1b5c3d285c50fa24fb4347810319011f4625a897f0e361afc9ae86d70cc61e743e88c81ad1e37621a9c71b196d005625a897f0e361c84384879d0f4a1afc00a867900be51f42038aa50ef60d4c1e185030eaa47943e685850b8a3a6a1a9c7210e2e1e743e7981b06a614e401895dd27c90d4e4bf86bf0c56140c5a1875501fa54da00ac7210e2e1c2435f935d0cc60d4c1e1871f00290d4e39087170e361e743e7871f06a51ac639087170e361e7435f87430766433c3588fd11f82502493946b192fe1afc1a9805f080e2a9435843538e121afc9ae83530cc607bc00a42e38e360b8c34bcc8117210b8e25a82e312fe1c6c35f8c6128fa1c2426886652bba198c3bb87210e2e1a5c6f1871f01c614343aa80fd02025bc4b3091f32dfa486caf983bb0f9a5b0c4c6884f86b62f4c7a98acc8d2f12d435f8c6109a2198c38487a50b8a1a5cb7096fd00a6061234bc6bf09a2213c0b0871b0d2d3a6e1058dd986b62f4a171c6bf0e36134433287770f3a0ecc171480587220e1c5b946978eee1dd440246938f721ed46ec44b582d23a6c3498a730e121e7435f9095266e3c6c4bf8679096a569c3bc830b0d2e513274dc69314e61afc84984d0996f1c8438486bf1fa21a0a349c69312fe197c38d95a71bea3d049cc4b338eee0b2a2c6c1690b190abe28787b71d360abc7a249c38a663f32427c70f1e7120163ce82ca8d271a4c35f90851f751a4e8428a73212e4cdc38483150d7e1a4c75094432436513c34b909109a11a5e390871f042a) (q (ReplayFast.packedGroup 6 0x187c0d9489d87da2272653c03f2ab511de3da8b9e86eb17cc23b42e38cc60b8a163c375058d208619e88208c1f1ee430743718f6a0dc235bc5af0d6d11963db84648eaf018c93d42098eae0822005c1e9001531ceb41980a91f31bd447c43bd81ba0ef224ec3ff09391f5e3ba87d682131bd40844c51adae4912086c70702192d262dd8b489237246c65f42cda0860b3219bd043066d176e6bc8c50829b1e2c2ed413b82760532593cc631b6613cc8d1491bac36246c2d98ca695df2bbc1cc838b164d2bbe639838d15dd2a3632f8a8c9ab32c3c1cc8c5a87e70fcc59b4c7d9ab20e345874b319c9a38bca468e3a965f31f41cc8b3095db2bb4597839918f52bb61c8839315d937d62dd938f0c3a4a8c0f694de8bd70fec3b886bc89c717ac24380df290a138a442c779110a5cf26f8c72b1955152e3bd92bb0a965bf26e6d19725a5370e03792d29b5f145c26047ff9bf24b4a10bc14b2d025bea0a8c7790ffe0c140a88217162136b689f930b225135de1798df8896b12d4565839916e53596a718395071e2dd2091c7c30ef6045c0914d3783321b1a67ec7b5176d33b63dc87b51ac933463cc89fc998f052c4f44cbd8c3a194217bc29f05ed32e61ec8cb7aaea07b40c14c979df22dea64ac789175d2bde45e929082b30564571838b15ed0d9e1d78366988732546218da0992b16bc2d48d9c991b04bc4e84c598b5e169469b4a438dea290a62ad413271d2ce6af58397071e2ce2623c1850226060a622c1ed0f9d310e2d28dac988350949e14235846a051ca2c4c358e3e2c6a607d0471fee413c85441dd83ba2e92601c7b90f6a2f3258dc41d01962a3a28cc5190c4a0d92578c3bf2f492ba61ec871f14ab0edc54746c58f0a1b124d9c84b159a0e44562497d92fa0d5c67e497d9aee0d6c66b4959872e0e5456248df86ee07a4a4283229007200c1c583891881200e62c8395198d05361908327029a2c422cac1f103da16523f0c7e107220e1c62c47e19ab20e2c62d46c7aff2200cb668c4483bb0d645de415987320e34621415786ae2dba037c15700de29ca0abc1dd2d7a07740ab815900de1b1c0cc94150bea4d943be8be717e62fc45bb8bbf136609741c595d2852b0bfc72d41dd82b21f840ab86c7163600143be8acf17ce3a3c5bb870901921afcb138221052905660ab86c702b21f84a0a85ff0bf617d403781dd181d1b1e35f836e8d8b1e1c3c48dae82b30564362815700de00145da835913562f7a0acc7e112b21b14037877d181e2e0c56d8c010d8e30d446f83ff0f6a1bfc0ac849f29de1184612851d276e306a4acc7e10d8a01bc6078f1517062b6c6008c3511be1bfc52248df97060e6456d47e18e16055c4bf86bf2c4e08ec1198f4900662d12363c453089a1b1461a87b51fa90c463888310874717bc1d146979f5a0a9a188cb53055a029cb7041dd8d8a3c5461a8c011b0e30920abc06f0d2e01bc57480050d8a300a037c15700de1afcbd541578f4a00140ab86c70501055e363806f281a2ba46fa406f80de1b1c0ee406f82ae26ac03783111b0a055a037cc5506221b1c38d88ad01921df40cc896b00dd0c460ab89ab06211e9e30287e086231e9c0ab86c712fa315435f80050e36256432f88ad01921df4495886d0f321cac1888a5512fa0d5c6238af1173e337c685837385fe09740c683728f4f1b1c38d897d18aa22b4064877d00df24ac48b886d11be23a435f81570d8e001438d8959115a1e9c1ab8c472d4a2e7c6e68d131a0a337c03789ba98ab1b1c0028ba896c317aca304b1b9636323437b8c9496371be437f8e6095d71c4c9b84a558bee2d82442c61916351b1e363871b15d6055c442897f14a92d8630c899f1de62c6e1bb87ce86231e641d78ccb033e56ac0f5831092b3197c84548858e361b1c00286bf12b25eac442495992b21c6c3638aeb800a1faa4acd6a50e361b1c57586bf02ae197c845877d12b211342d584530b663b6c65e8ea3248e42ac5b0495982ae26ac38d86bf02ae197c84586c7000a130c4ac8dc306ae37324acc95915d612b43be88eb1256238c43688df16360d5c5cf8c551a4633b49a0806f84ba181403744c38bfe491c0a281cf0986072258dcdcb18d6336c58d8d991ace11ac9a08187031a181454b8dbc96cb41148598fab08923ee2200c0ff0ed10eb612e80952049055e38d81570d7e5eac6fa8ae9000a1b1c1ab8bb882af055c5f481570e361b1c6094157875a055c0eec0051d1d055e1d681dd0e3600140ab8b650bf60f641ee82c105e203f42004b6597522fcc5bb877d03322d945df41578e360eb445680c90efa325c1108b77159e055c71a8be7052b0a5416883dc82af0eb465b81dd192e2b3c3be80c916ee08ec11982210e36197c3d2897f0d7e2fbc2d78b4505c6055c5f380b70a1e3fbc04a84f50606493c81e8e8b0b89325e0028c9703b932de38d8bf5075b1c6c00286c7075a1faa63acdf1032e18641b247eba3222f8a1d6c3ad03ba16c4363871b2ad208cc5c38c75179e0e2c3f54c7598760c0c9cb9687180a061c0ce83ff2b8e30a23f5c71b000a1b1cab490890d7e0c5463a865f0efa25fc49888bd02760f641719279180a1fac6df8c1e96cb0bfc9688080875b1c6c3638b650759325e35f8cb912fe0c84193805d07c220721d6c6bf0e36077418a86c718ea197c3be897f075a) (ReplayFast.packedGroup 6 0x2dc40ee8bb501021c6c1e48ba908421faa15ac00f174d0a0605f9249042e227a0d5c1ab2da902fe00787a5017e36a42b280bf001e1ed4037877d0502327c48b92d311821d8415a8da11b261b8429e42b5801e02fc2b287b50502327c15a86e11755227e0078bac8dc3003c5d683ff17510a06037800f017e159414087b5046e380419383fd024e1b846d0889f1b251b8670083fd0f6a003c15a86f717550ad6007806f0d6e2eb2140c7b50f4a0ad467995470dee1adc1ff82808acb003c924830f861e1f84a138836861f3c6c18740bf801e01bc05f856502962a8c4bb9243193e25342cf946112fa2c5c6c98c671b6e358c233818d04ba1b824bec5b31d1d2536007806f017e15945518c9f02961ed496989290b7251242048411064625bc58849298f0e1e9451c45658f6a1e9415a8cf30dee2bb43be8931123e244c3ee87a5269225f438d82490ac902fe00787a51152051418780bf10b522a63f08aa315ea33241cb8b0e906f2c3463e47e195ca3562187c1990fc1085e50c814b02a101c6297879b00e1003e1ac800f17c106ae11c8018801f0d64007830f106e085c924851900de06ac71a8c890f6a1e243d289f317ba2f5c4258258835749240078837042e0c3c28c87b50f1201bc3d2941d13e62f745eb8b7510963902007c8372492085c0a19251115216ec9ec800f035522a641b830f24924d94644821724a214643da878900de3a8a41bc30f24920cde82182370486051c09b8337080e3b7a121c2370e260c9412187772d51090e11b9043064a090c3bb959e8c2b17cc41b45198bfa1aea1b9c79b0a310c3e1ac8615042e0c3c1b9924907e625342dd861d13fe059e3cd859702ce578c1b2830319fd185610b8ed7061d003e2dd93b70c2a003c32845058a0a034445445058f361874282836491531e6c38f871b271e16ec4ef92a31bea61242ca4373842e0c3c1b98543846e0c849008df486e722a41b987b50f1201bc3d2954719e60a042d885429153492411b88a90f4a27cc90089f691530c3c10b83f38b7617eca884373861e16d410b430f86b20c3c3d2951b166a31ec67c8217061e0fcc4548b3719061ed43d2877d0f820ad443b814b248624a41b948a998f6167c3da877d0b660d5c48988a919e2052c494944907fa31e459643f386b2106457c83f30b5e490c5974cf986b20c3c10b924729292cd61ac8b35061e1e94551951a966b0c3c3d282b515db16cc140430f86b2085c3da878900de33e463d8fad1d723444969878900de2bb420c8b2f0f52247445d88cf166a0c3c3848f5a966b1064181945f0476485c0c394a5166a06847dfca011f77317477b4d119d723eb467c82170b72052c35d85f12892253420484111a213eb667c8c7b042e1ed43c4806f0332491c7514eb999f231ec3c4806f1a6e37363da92d299f349245518cf90f1201bc3be87a91b9a247267ccf1b042e3ae43d286af056a33cc67c8d8705013d4e9b68a372f76038a75cd24729a1150e37b92d2842f0d6410b430fa8be51640938147026e150c62e92a0846b08dc821823528b204dc19b8407006e201c1874e6d860e05c40bf4cd18cbe334268cc40b046608ec00c4d099a1216c42d58d269a1334242d28d069a0b34642d58d0499eb3ae42d58e6c98b34bd49df82ac859b316469385a91a55085e3da878900de1e943be8cf5059a085c9248f5317c628e44f98bd70dea16943d492d3123a37344254f5b959a32243da8bd7109640327a9c5bf1cfa17dc0a580bf2ad64a4c2ae87790a5a102c4a68a0106493d262d5903a9c772864be9840c842f085c1668e710f1201bc3d287a9123a22ec7478a3917ae36fca0e8bd4842f085c9244c7998f2383c70484670941386e8778fd2842f085c166494da8be2532166ccf50f1201bc92482cd23261df43d4891d1c76373645d9043046e38049008321064e0ff41838305024e051c01b8543080e42dcbed8e1a859b492467a87b50f1201bc0a59243017e0b3420c8dcc936b102c5ae42cd817e1be463d89b502a102fe1669043046e02fca2d929308222c42187c30f04d63d061c197e505b933d667a85fb24923ce60a181cf0392527cbe74f1585c6280453c4eb58e1e53c4bc34cf78bf605142df8eb499eb1ed43c4806f0f4a3c540048bdd0f52247445d8cf719ea2f5c12c86f910b60c9c11b8b7499ef1e2478a87b50f4a33dc42d8f1b8286515a67bc7bf00de06647514cf5824e050c1ab8cf5291a33da78ac7a512ee216a77cc5ef2a2505460a883229dbf2c441904edba9e21a2a75bc23306413a8e5ee8bd716ea2ef451dc38b04b125de4bb8a3b081204ea74ec2ab2c060ab271dc7b50efa2b3471d8b749d3710245884e8ba4f25d24a0142e98e1a03341748e8990460a9a57ac393071e2bd2734c0951cd1322637c86f5191131ee37c86f718f539a627984a29c831be412c4e2589ee5cb26ebc6f71c490dce72083731bad396e2308a48937b18bc4de4b41a0861c4434287771681393637b8d98993f1be437b8c5e9683327c5a04b0d87260e1c5864ae587260e445724e3b8df25f4271bd43d14323f8ca9940bfa0f20cdc07c8777017d38be27494ba9a6f34dc57c450b8cbe142a1dcc3b91cd138463c097188c4f16fc3134e03875e38422b7c6190add32fe2d4921e94f30b8c53c48858ee6221239bc38b0e6d215e38788568c3f))) (q (ReplayFast.packedGroup 6 0x940278957004900ee193814706420c149009399165900960128327028e48049cc803b01da0f7471a8af51972167c093806f096a0b1c5dc8209175903b69cc87a501d900960128237021f395465b8c9f07a9009611d8233046e0f741ec82c119060bc418f8137018e033c62e80251caa49dc15b872e804b08ec01d87a50b8a0f646418137046e0f7416082f1018e3174500810501ca033c0658175063e049c90a92c30c66167c119806f078e0c5433f867d0da247b472a86ab0f8a17bc38e979127c60fec28d82c7021e00946c68c5f1ab636641c58208858f1e24256806f0f6a12d4969410f821e35fcbb294fc821f0d7443487e7021e3dbcbe28b2e821f21a43f38867104e2194400950b253a541cbe290b4807724f419383210eee00ec59b814706de1a1cb13870f2096043c190877324021de463783dd06420c149cc92d5058d24f6110803b166e0dbc49e83dd05a25a9461f8b891872009c5e8493d80760dbc1ee83d905820bc40638957190604dc11d8c5d063e08cc72a9277056f1e6415b86bc86c3136c47a42c7878e0c541b088690fce219c413832124024e64076863307b2237c410893d18b64dd401f8ff5202e40649828fec81db171465c403b807603b4027c327009e043ebaa91e281db255c01dc03b273232e41e3803b064e051c59b86d113ee0c8418282f90ef248049cc868d062a17140ba83dd07b238d496a82c111be0b1cbea8af505e2008c0678b45110a12241ef8c7907c21f3407683691cf22d2c64c8de51cc639fc1cc8e4e81db043c0768ae117762e246038b0d012a3fc263cc6d10cbe1a9c1fd49f7a73227dc65c4b2d9d6a0cdc2038023168927de2e2864707ba192471a810518fa524a01dc03b07b91aae35582b7a74e47fc1c2403b966e2c5c961823b0cfa08cc11b867f0da21a341e3831518f25a9472a87990f8a532401183d905820edc46f8c83193e0bc49af831f0b8a033c0728cd1070a38d432193e3007639e45a58c991bca362c7318e7f07ca39ca01dc2b713ee2cb421f8b0d007640da4fbc02513ee32946f58d9b04ba322264fc183122255d263cce5524ed2c5e11b8fe9162e038471a88f4966f20bc96e497d84662932417c6cd12f908a658b83dc808b31e43f78045166e0804114882f06c12cde7c88f9508663e3a445cb2d007600fc59b47ef93ee3e7a076c0ed1ef23e647aa87ef1f01043e7b48f771f223e4c0878f9686d3327c1b08b2d10ca00ec4458fed203a0da48104cc78efe01e264fc03f18b532261988f6c93ef3e6c2198f9c856f26e44fb8895056e0d8443493d293ef3e7c7b98f7d1f7227dc7e24c83864620840bd4c7d81aa37c241bc83724ae32da41bc233047608dc16082f1018e2d1401980cb1fd24b0c267867d0ce619fc41b4a41a586133c11d867d046608dc339867f07b20b041788fe9018e032c0678b4518fa00cc41bc7ab106e05c43e2817b063e29043bd860307ee130244ac895089610fc88f4895912a449201ec03d0076000a63ccf571eba10cc7ac40ed9eaa3e7c0768c7898fb29fc21781da98f73e942198fa698f33dac7bc8f9d09ae3e825b2c0ef03f9202e5b2880a98b70d84432886925361f9caad807526ea02e48028feb2b06401a59ac44b165f10e48504b2d86c221a43f3955b26ea2cba49ec93d06c221944008b2d166a03a40fe405d80ba017c1934b378082406a59acf4f1eaa4d3c7a84b2fa02210fc8074b2d9ece3e049a78f74964f4264a8a4b17820a4ec2587c77707f52c36603846718550dc612e837091bb237445c499f8bde267a57ad7d51c021c4411b8ea124023a72576c25d1959133e1ee85150b86133c8f28cb895cb13c47584a7f91ea0f72520c7ab046619cc4fe49f7856e135a4efcf230e8125f61ec83b525ba1cbc0678a412d4a3804a3b8711046e0cdc750895d2dd52536161872e91b3147446c4929824e26ac76888d92d4a381246cc7b9071a192a454d3f3066e5bb244fc8bb0c0e50c241bd39924b20c04119817507b25a6c1a747e189e61b861ff88da8adf105c46d450785ae2de2104c7b50dea0822057c0af2a65126e283856f0c9d1236296849a815f286420585fd0e1e4a4cb04805700325f4c05780cf01fe123491245439bc617bc2a1861913121394243899f0acb00cc0d14543877623622a0cde30e5a1424b7843f386120dd455243738f0a1e1c71c420984124b4a0b3c7870b524b4a058cdd9171d003e00780b1176d02fe53f837281630fcc92480b1017e059c92480bf0a8602c20b3c5bb271e18742a7816713fe517cbef43f3817e0fcc058c00f01621b8444f87e1125201bc3d28a391d1e16ac6e640b1a49224a444f8565017e1ed4007806f0efa08dc19b8e01064e0c8490083fd1d42486c09381470ef220dc145876701620c3c48b92d31182399c2a08d9d0b5635fa058c2e901620b8244fd249017e17ec79c4565817e1ed4007806f0f4a1df42df85f7056a22a49248217154639f4663814b193e4a4c2ae848b209615944758905113e4b4c51c85ab1d1d227e3c386c52eca363c38d8b268acb35c46b68b0f18b635ac7a48d72861f1bd472642b5a48e33da140ca192a6650f409c814918b902fe05f800f0f4a492410b8da9050202fc9248337001e0c3c03782b50dc215945d946e18df22dc22b2c3370f6a1df496987610ec61e143258127249e) (q (ReplayFast.packedGroup 6 0xc8c190805b07ae04fc10984570d79012622b881c80770094014803b00920c8c090c05b046604fa024c029009200ec012830706060c7c19b823b140204841ee83750eee207433f96d308f237e435f82f925860f641cd8151115a2fdc25a8ba917de25245f44151900221245628acb13ca2b7209fc31f068a04dc648405da8be017401140498052012435581510052012435585fd26c61b4409f8f14809300940248e3680bb1c4c455404991b25152014ce55004a494c1ee8653004a00a40248327249e0c8c4cd94c90eee0c1c02e9479046e4ca41b7c45312990176a6482371402114c02e897d2652253202ec4530da21f6cb69868309121f0c22f404987ba00a432989ab004a017418f805b026e08dc0248fbe80bb1b44287802524020c844cd87790ee61ddc1b786870fa601741f0820b02ea11541ec402993560f7432984db064600a440e8185064e00942c08a6a80530c9c19192c304420b4433f82370d4e4dfc06593c1030a167c346880110922b245688adf0f1200a226dc3dd0ca6009432f84db00b60c7c1198237009220da26dc025064248044d5814709b61094b7e8b111c02008a26dc02506421de426d83d891b30c7c54647d381922fa45fb8bef0b5e1f4a26dc79f0f9a136c0ba8592914f109440e46539caa194a44ac32706460c1c500488b85d61072433c05d07c1194e1ee82eb004a0b9c3b3841c89bb1be496944598ca61934082937709ba144a229c0e1019e0bc2227c0fd12b911365868c3c856f082c9a2844f056e116422684531f5d2196b4790992a3e2c9a3e9cbf717e22f9c5fa84b50fa5215626f8c5490932fdc57088019ffe3d7c21c8ffd000620040d8904c906f242c7438036905f112c21f9144904f41c4bfa906a9003418421c906289b71e7c22ac7cd0b39113e15b8455089e111c7e344559f6a11548b644bb8da21a120c5c18b09e213dc602418b986213cc5ff4025804a27540c54025828600920f8c1f10975028e05185168893136c53f42b7856e2004224844b1f9120067e1845123091fd67468e6309ea3a120c5c0250286062a163d16f2d1e0b1c7e44025935600923f7cd9505e11f9e198871d9ede2cd438e4767a8be008a3a8d2c307b91d1e2aa87c30d111c76a968f708e331a043e246aba8be266a26bc6d106dd133e2fe84c6844702ec1459328824b0acc26b402581da0094267957f0446133c0c58137004a0f741ec8719024a4ca44be87da824b023c09294c8899f088c22bc74b07b9088e22b80252afe00942348457064e051c1908305060e1de49009399004a133c1ec88df0446266c38180bb006e1f1414584070c061f342f642238e4600920adc15b04451a360648acf17d22ddc5f384c58efe185a22bd6a508ad12f67d9954d1f79115e1ee84c5188e115c01294c913f219843818f150979131622b92dd004a1714a0f83dd2992198438184bda15a4ca222bc3dd004a115c234c7230da1115e1ec86cd106d0ade8b7916908ae3ec2114d2d52efe0f6a087c8a729960fa4b41402581da08a4012810f06421ddc268410f821e062e64183d8821f0094a06810f004a0f74a06831f026e049c110817508d2133c3a3818b242e12f401284cf05a2503415b44bd804a0f741ec940d08d204dc3a3831f0d1a532c11484bd00b6202c4be84c50f924e82346c71b004912f63a8954488d308a41b4d2dd0b8908a611483dc86bb1dec33186dc856f2fcc5bb8beb17d22efc5fb884913a1091e5308a51143a26dc4a78ff914b1062e1ec818303161712114c74b0049062e0f4824681d303a43fa404f809e0cc4196909a809f423c88e4025804a013c4ab802480db22543f740458d8a4b4a012c025021e08dc11440258b3e0094036939906420c9c9008127008a0ff415b8aef06ba062c0648e6b115a0e9a1aec7730f5a30f46088bb7183a01bc3c49716831701b41908305064e051c9009399056e008c5a283df008a0f840128aef060e0a2c0ba87790b3e0f1c18a86bf105e1714368803b07ba0f643b3868d13ee1f3405b84ad25aa37e45db83b72d5e3bfc5b58e051d5e3bd41b4818a856f01b4114c321060a1ddc3b99201056d01160368327024e48042cf802508d20d740228b471cea39ac45688d91bc101160369201004a11a457793990b3e1afc02285c529e200ec1ec82290de61f0c1cd864f176e5bc43028df92d5e2dac7688e0510aa3bd2022c46900da0c843b9877927320f1c18a87a507b20f7416097b305e2041407e86cd2996222c022446980da0c843bb80f880db01b411b823308d2167c01284bd0b8a0f741ec82c119060bc418f8137018e041478a84ad2d4a5bc46478aef1bf21e0c6e18c3c831713cc0c544bda5ba11a633f806d8b3e009403684bd00de0f741ec82c11906049c18f823705e2033c08286ab1cea11a473546ab901610bc3cc8384897b167c0128237097a2dac7728ed127e614741ec8929190512f696e806d8b3e009435f84bd0f4a1714700867d07ba0f649618b1705820bc490a8c8300da032c18f8137095a39543e2871d0bde2bbc6fc96af176d12f60128bf3004a08dc25e8eff16d63b442e28cc307ba4b0c58b806d1d5e13cc1ff8095206512f633e952914820f721ebd27724f20f5a1aec9cd0d0d0b1e22591d323090ade07c87110f8a5bac02c84bd12ba5f549d080cd1d1103b64ab804e804b) (ReplayFast.packedGroup 6 0x49041cf8323024e051c09b85910ea2003c45480788ea31c3c4fc81210f8e280499f4591a4820e7c19181270b2223fc03cca8d00f116461918137028e4904007866113f21c0c3e3933f128a26da1cfc0251c6a0c8c1cf84c50bde50543a844c5801e00e21cfc323073e1c5c3a8439f8e2e0c8c535822102960e7c1738c15180e23cc5c484c515c10e7e1918a6b0466198438189b7026e29343ed86bf13f2051c0a587c70f06049c2c88b7b16fe2df428f839e8b231df44f98a390fd61e7c2c8894b236529ae38b88b4807300e45354aed8fd62af637e86fb28352aa638b800f12ae30f45f28c3918422eec5c48bd1182a195c3c582ff2a4a1dfcb3a933c94d729ac5c44a8d8efe3052013c027187d297652e8b7494ff003c6018c3d17ca2e2437c891090ff30ac6198c210c0e21fa535cc2b187a2b846108bbb17a239cc603487f985630545708bbb10fe2f42488cc3d182a2eec5e8825d0efe2442013cc3d18722e245e888f3004d28463818661136e1b443ed90ef1422441415f4a618e7a3a9475a4a598d7e1f6c0374a5181ba037c39748ff91fe329437d8cc494831bf437d8b7885930b24a634a1d877e5fa2502d38f2a0207a495141f1a71e07c499a454190e615043918542925324a459f838d1bb927fe41783d10e2927de63a81c893e31bf436c482fa28e20bc63d49e589ee18f463f873e927b14bcb0a40a98c02084c05481ce802b1e7400a407980f224a449e8ddc80f30b9c49887c100f2245a49ec93d167d275e2d683a6937b16ec4e6492f95362a1409f889291ab22ac3444079917a235443b89bd13e2275c03c892f13c927c65ab8b5b291a2d8a03cc9d713ca01e40c6884d1b89279676c948d1dd9275e75d8ec325ca3b224decdf31bee52346ff416f81c626f41e1816e93ab0b44b1149cd8bf254424e4d7050e5d269659f8e271ca238cc4228e188ea318642f787510bce1dc44d249b78de21ca4a6349a58bde18644f849959582258451789c914e23fe4556497d857e0fac99449119252429c49547d38f36189429787d306ca1f3c2ce81e90891000e7fe905b00050fe62fa89cf033a0e0c1fc826b13f9066e30c819b0ef21dcc48849578f721ed4702494f819a25361e2977c929331549c780df254524f67248e33125f01e4728492987260e1c595491198ea5cf2486c021003e1ca43938275090a1bc2485c1a703d207ac3e748ff8dfe1bf4758401180225e92315c62b2d11237e086805504a1236635592da91574aecaa048958ef21dcc52383eb110a1214bb580df06c9222e30e85bb2b351f9e3be891725a6207c46087610f0a1f9a1fdc53507f5219e67a85a50b6239da3e3c7c710921dec01a91f490931f1c01b84630de21fd639482748fcf14fc5a88ebd1c5a37b482a8ec48fa718943cd8071188a0d923cfc7b70f7235841ac8dd48ecf17c422f4751a90a5d8cb78443b8c321ba44d289352c9d0f9630c85ef07ca24ba1b5c36b0876322a16ed6870e160b7221dc36b08751c56a989507089634fa385c0dd04ee5f9236cc3911b050a4604a8290813b027407146bd84ce038a323c0ab00c1111eaa28647094e1792131c44704c5160e2c195748d57104474d468dac22131a336c17102f519a69d391ff1895194e0e480b38166073a2ecca0507a217622f5d07f066243622c0cf8321ca10e48714531967a420226dc5fb2e5102ce05980cb24d9111e1c583911bb91106298965a84c731dc1c38c8a845b3b445768df2844b1de45874007844a001c11641218cda098c090443d8cd217aa21dc39315e510d621e8441086a45b421d9164887b2aa447f9169087a458221ac447086a45e222bc7e700d90fee24183fa88ab5f5c153426184c24e2a224c57b1329109e8c587f487e302ec381828b148d0f962f7962886d70e641c88b3e84270c0c588826304250d8601985f109060e82173c7b70f7237f2109c77702422c420a8d5e3030504fe4eb8a85156e168454d412188f24e2a076c4f528e100a623883fa804b03b472a80251e36009492883dd0ece009409d8021006600a478a81432ad205ec17b890c8053009401483270cfa05ec36c890c8053050c012c121005200942dd9736824300a4090802520862d22090c76700522d24012405d84ba2caa014c02524a600a2024c479265100ee0458091018e03546d740299caa00a41ee4039957a0f94595402980ba00ec01482e70ece00e4a3c8049064e0c8c961886702421302024c03900ba0b9c014803b2d1a0124090c75305c64e7a024d479266e130201cc05d05ce1d9c01d8025084e281c488803914d60c9a01cc05d05ce1d9c01d80250f3e00a4b468049004a109421382e70ece1c2c19088670e2a00e41b5405d807600a409f805d024211240a883230eee219c2c7415182a2016ca3c805d04260fa41198b4484271d4426041518da20174190877710ce23ea090c029027e017401d8025084a048444a405d811e022ca2f802301f6017209fc03b00520d84824813f064e0c8c961830710ce13041f88a00827f00a401d836120920484a3c813f258613041f4842b046e114a09fc6d1027d048601d8029004a048419088671d6900ee1ee90490076222c0124049863e27fc09b835c8077412401d86d100520544024832282a3412401d86d1005204dc78a413f864201261838f14807700943cf803b0092)))) (q (q (ReplayFast.packedGroup 6 0x66c06d800f015200e400485f5282a090c13d826105de30f439e8b8917a223cc43f4261815217140cdc009028600e40cd96f127b25e3c19040db8012036c01c42558e521582121c3051d6d07c6393879283db24141244039804a00e20aed20b02860c9c18383dd07b2243c094c05705ed048e3868f5281db195c1cf4039807200240a1870901da516c11b83050e2e57c45a0874b054d03b601c800926ca1c5c38d800f282a17fc7fd8294815325dc0044039815200240a180ed048600e44bb8e350c025aac13182e7187e30546198c2b171223cc5fb877f0dfa13dc23294711472482c09d86bf114d03b60048f1b0152002401c87990cbe048c4bb82e70286098c9059569060e08ec07686bf12fe20741f086830f86194a076cc3f11fe301c60a8c3311e61dfc0764123828617ec99a89f7060e048a01cc009025202a43e381430c025aacab480390442009a094c009028604a490580a912ee1ddc3b9877911fe0a543818945148d04a6388945b046e1ddc25d40a98012050c00781290646050c30096ab1afa02a2094c00f0e4604a4007800902ba09843f5879f14e609540f681f084ab1df41ac87510db22dc20f8cbdf17ba2f5c5de8b750f0a28ea0f6cabd207105769fd8aa3142104a60078009028617ec99a941f025207243838a2a82534e3c0f892a280730984090813a801300243cd803902ba04a431287170f9e0d940f481ec82bb1c7c24c8b1a825300e438d861f001204a428c833714fd04a601c80090a0a187c09486032a2629fa094c61f001e00243cd8527029609540ae80d101a600045178a1512c20f14094415d801216e40a594490d76057433c88d883db07b4a6a87d28c3f1c5c01c421b843657c201cc02500710e7e23384f511f10d0e56c838d17910a564ab8c3917762f4461e8c15185611345c4878d0cae1dfc28f829480ff1e6c29786250f9e0b3c39784e909ca5eda01cc03900fe30fa01cc07f0686255c01c865f125230f437a861f17ee19741cf8c33046e03e412185dd07fa049c4eb8c148cbb26f4004461f868601fc61e86f515c226a44ab80390cbe24a40048c070c3e0e7c619823701f22fdc46c88451829187e01c80090b6a22c442643438e4600e203fc0390e46003a01cc61f187e00e43e3861f17ca187c494803918722eec5e88c07073a0bfc37d8711046e197461e86570686096c15582a701fa01fa32ec2610071187e01c8261001d07761c38393159500e601c800f187e002401c8949001e0e7a01cc1dd187e077401c839f85de2e246198bbb17a22b844798be50dfa0e740fb8f1d0d9107760ee87ea86f7118499441dd883200e452e86fd03ba1ee43be8931123e0dec1cf8a730f120d64a4a92d2873f2ed46d495e886f7002433089f911b20dea01cc039001228149c792a303da1e6c485973b05de2eec5e88ae111e630ac0c6907b066242ea01cc7eb00120e7c01c87b90efa187420c861f0bf229cc32e864e8c3f00249c792a301961c9c289861e873f26f455e40398fd6281401c839f0f6e2f1a1cfc77d17962dcc5de86c10db100e637e86fb137a31c2004c0090e360e7c454802512220e7c44a803900121c8c61f873d12ae171411b8c3d0dea25744a589f292bb38cc4d28e3f0a3a29824a5cc33066e143c2138f432b19244644a8009007246dc39188b1af561c4411b947718e63a84af882ab08aa027c4ae48a9804a24a244acaa30073009401c44c58f0e325201cc039098a29fa43fc25d2255213600793f312ae2e244888be4807300243cc80390edb052c5ae89090cbe1aac779421785de4fcc4ab8b89187e30cc61e8bd115c22f944798bf709ee0974794958c807313141cf8217007116461778b89187a2f4457088f3185609740c690be873f0e7c262c72300130094004410f8a3e5112004c009021e13142c8876d001e24a461e8c3917762f446108c1517ca0bfc28e877f10fe201c53186f7180d1db677c800f015e59cc60a877f001e255c61e8c3917762f445708be51856195c17f818d0eda21dc4264591821e131400789290b211f1e82182430f0704dc3688f148b2302bc4ab8c3d18722eec5e88c21182a30fc32b82ff0a3a1dfc5aa44c59546002225ac86d10990e7e012800e84c308dc45a410f801208dc53540af815e36d43c58dc8815f1e343c78ee080130094004810f04c2088418f823b073e003c0578027282a17cc55440af936a02ba1cfc9f9042509863878307060a1ddc3b987790d0a1a24207840705162c448ff86d1011a03440fa93e91cb9043e0048773060e09841cf8221096a003c2629415021e180c2c88171079e3c4a2c8c31f2bb5043e38483072e4a26542588a010d56043c11244c5801e009a25ac0090e2e1ddc381839f060e0c144db8a4d1bf50e7e0048a6b14fe1de426285f12dce1aac0a58b5c84c3002444284c504c200243bb87170e0626dca45894484c300241308885098909863bb8703112a02ea004c025001101e6037873d00f232d4458901280f301bc25a8c0325a500269208079073e0c8c2c8800914fe1c3c33082608013049c00488ff083228e439e8bd10f063052004c00f0cc21c0c004826188f6030413086d12bdd0026362841915da1f1c0048fdf25a61ee449f8dd28f8f28e48cb835923662e943c1c7b911251d465208b870dfe301203cd24100f2164638b8a7e80f3) (q (ReplayFast.packedGroup 6 0xb768e285b31de10b6e70183d4858f06f4924428384de0a0a152c62301c50a563f8937484fb39c41ad8d0884f709b49948725090909d6299827484a3043402c825084eb1e6c84f961484c72e4c37f8b6e849f1c0ca45424b8eca23aa111c70301761984750921b0e52243413a8222848f539c1258982846b115416d80cd04f908be72f837e842f1a1c34487090da1080e6ba8c690dfa372a0dec7a50011068635f957f00dd009e38788d48013002492d8026807307240e780570165009e004879d004e517c1dd84ab2402493c30884952b1206841068147037a539a013c0270e360024236803883b72dd437c8be08073009c38d80090602520c0048e550832009c390879d06021c2411a823b29ba08cc23e8f650072076c1498a690f8a264c4d48963131617cc36a816683b700e40048301004e08d4119823b0f3a1c84a6e847d1eca098c334834f1caa080c6d8827b0646049c0b9873d042e21943a481da842f37e420c8bf716ee2fcc37c87e6840700243ce8301069e05d492c4039804e1c2411a803928420024180879d04761c84a6e847d0466098c8da97ad029609ec1a7817302ea3d943348015042e080c3398c5d164e091a10bc0270e1208d401c91b52f5a0024180879d02961c84a6e847d284209ec1a7817302ea08cc11d8f6504c60054101867318ba198c163824684071dec9ae8207017d04fe1ff923280f31e1c30d402780120c0401380791e5a04fc821822e827f0024180802700f2080c3918e55083205a40968db119764e6428d852f001a1f5c6fc83e72e6e05ec2cf81270c962a144a88a35150229f4529877d111904b630e85bb0d7101e611a8237046a04fc0068009004e09343ce80790eda395420c8541060232ec11d8cd10e46146c4bf83e7144e04b42e28184827f00241808027027e01e43998cba827f1afc004879d004e08d403c876d1caa10642a08301197608ec28d82c50e46171406383e7144e478c0c2812d824e04fa03cc235046e00241808015034e08d40138e550f3a01e44e0824f001a0b7401c8127029604dc10b8723052a09ec28d91f5040e1c3c9d397ad0e56038c15282ef020e13b409680050b210b7603c86a9004d0a962e2873d1bf21064256850f0c96076c5f44079804e00243ce83010072052c10b91f5113a272c9d380790879085e1808cba80f31afc013800906021e741a5803902961c8c11a81270782531c72a84190cfa1f34152873d042e01e43c38c09183e082460e42a5801239541808015034e08d43ce834b0782531c01c814b004e590c0ba8723236a1944276812d895a37e420c812d0b221df42928866852b197c13d8682825b12b46fc84190b221df409641bd8a6a0cea09fc13f125e192c969878714ed04b609692d2804f00242368026825b14940964027804e06f411a4219843231740698252804f00243ce8301069e00e40ba814702960d2c1e0847d1caa0ca418a84d705de0a542a78235044208cca6386d10e7a098c013806f1b5a45641e8910084c71c0c13142958012395426b879d06020d3c01c817302ea051c0a5801508fa068c1a583c1046a08cca63827b0cd21b443ed88650b22300c5e98927115a2ddc5fa877d0db10a4e62e89fc8523250c4b9427b8cf222aa131c9f9109109867108e2d1c26390c6c38e4a817f1d2c05f41cd839a1dea121c08f0116031c06982a4846b4e64004421f814a2d0a103c02b005e14e20e6c21f13e9066e4fc8254822b02a431880d5168502a6065917e809f4af41034039a4b20026004830324160024a1380390f360024181945f022a0e0c027852f034202a41ae9200809f00241818115009d04ee2dc9448822b00e43cd80090606517c900924f00b6083c1a2877b06ba198408a40dba35e578c2cb404f9e82493a01cc02500120c0ca2f8039009e0c840ce85f5139e0e0c90c81cd13fa14d4a0294e10dde1a741fc84e0817f1d240838b42809f0024181945f0072036c162823b046e013c90b81a118ba1dec9ff813a809f00e403e87170012036c11d82330072517c1f2870306060b14330877b2e4a04ec7458a1d017e1cf4927935f114217140278bba817f036c11b8009047608cc01c945f07ca1c0c18186612e4a02dc6688e8b143a02a49af82ef0a1e1cf42e28a730da242b48c280bf2252410485291810fd61fcc249850682771f241be40398072050c05440bf8b8a1b448ac40398072002411a8009060602a47a080bf0e2e02a4004830304861e640cd813a848700e400480a928be1e0a0aed2b7086900e6004830300721e640ae80a903371c4411b865f1546045c46a415d807204ee004920100121e64181865f04661dec39196870e1646ba01cc009284e02a400483031e8200e405fd00905b900e638b8009060602a47a0814b04b600e405f40dba402002205fc36b11fe2e2460a8ae11856301c479877f0f6e0a4201cc3031e82052c09386c504b600e49008221017e247453987a91d1e16c48d940bf8ea2211c45d80bf072223f449b8292817f2df44e88b7a8153493c0044039959a2f6c5ec8bd517be2f5c5f1884b0f6e261a004c025001200e405f80db001200e40a18a330dbe04ec3cc80a90bea38d468c865f058a1714736877a8277002401c8143146602a40ae82e30275057600480a926ca1b4206dd569001102a6004803902ba02fc004815d1e36) (ReplayFast.packedGroup 6 0x395a2c6c6fb0dea388a125c77d049624743d4875d1981160e814944a849722ec12544ab8f721ed46f7422f8f3a0c241dd84ab2c3e544c2eb822e89771c4412c84ba8a335734ad0435da5a61ea43da891d173e22ec1ad8b3b25ae2cc219dc50701da06f457c80b503421e9428c84ad0676142c163807f0b8a0dcc96987a90f6a3c9448e8b9f063622ec1ad8b30858f1df42a9891711824b4c3c2826106b60d745828d0f111a0b1a130c2611ca501fe312961f00fd0cee57c85430aba154c1b9827d0675158631291028abb315430e84e90b19146628380ed037a2be40d087a50aba158439e83730a324b4c3da85668ac302d43ce80ed037a06843d281690a323cbc73285670a0a1ed410b83fd0d6d157628380b501da06f40d085430e3e222c28c827d06e6154c57c92d286e71e1c3c28c6d06e5154e6a2835b1c89146607681bd03b724841ad81da8a171e94ad142198ede1ddc1a5850502c20862283c7a514d514163ba8b3289c7195c1b843eb96c25184a3f83eb09c513fe293942f0fee05a4b4c850b08121d1a270c3e71fad135e782925e898717ec85e44a1822e1172249c65f0fee149c2dc84250e8e1044632448d830a5fb40bd446d9d42104c1f694a32be110f61358eee82b3056439b839712290f9e1858666873f20dc01b8779084a16721ccc6d11db60164b70430f9e9a1a1215ac625219d09660b485bb0a15088e18491388413505436840ed9caa02d605a82230d4206f4924839901da06f405a8223056a0964104830f03421df45d9837f176e2eac3da84f52d4a0f745d282d1071251c2076c1bd0f4a02d41118399056a0964104871103421f142fa96a5073e03b21ccc22313f207c2104c2230e2202d49d4825906ae06f43d29347037a09641ab8209016a088c00782b50f1206843d489230fba0dfc1f38b9a856b5a2ca0487fb20520ebcb5c420984461c4405a93a9037a096438b80bb07fa02d411183570f12068421e87a90d5e082212cc2230e224cd405a4223816a130c15a83990f4a36a43be82b5016a088c0cc81bd0732200c676963704b2244c3ee81a1001e4b4c3b183d9073611b41bf8249175511b66e08c670102358a12cc1a1037a0ad411180b503320e644018ced2c6e326c55c8bb304b22eb21ccc0b504460ad40de81a106ae0e64236819906ae33ac49087890efa1ea448e8efd11d50e6611181bd056a02d40cc835719d624843c481a117362e5477e8258844702d41cc81bd249202d43818ea92d4a088a236d24705b90e6638193a8856b02d415a848d034206f405a846d001e124c31a859f07ba0b4425684d710060bdc2708cfd0bf61df4475893128e24b4c4958905117a13b43c3923509425bc46d58d8f07323672270c8030c6a167c1ec839b0bf6369c66d8d9918d6359c17e825d06da362474b887107fe2bdc6d944d7ad4a003a249c2b506ae2e7c3c4800f0c6a167c1ee82d1095a17ec1bf87a9123a248c45d88cf0fba1d0427696f10925123626d80b487f31dc4246439f8e221e64a7d8c731d425d4cb7580a708250c3e18783f91b950df65e28bc917822efc8c48bca8413247445d8d4106fa08241cf413dab3a04f2250c61d0e9d124e5c98b9507322e62236d6bd01690e7e4ad8d30873352942f0898e858f34ac68e8d0d07fe3502104c9230fba092205ac0b507322eb405a8399058e06f40d087a5073e0f941bf8ac9176e2e2c4b78397025e08242d28da916922eba1cfc399058e06f40d08c9b0e2e2b245db8bab17162ed455c8397025e1ed437b865704b2098c34896a5175e2e9428e89d11c2222e21ccc0b5058e06f40d0878906ae25a45ca839907ca0dfc1cf85af08d90e7e23b8a43158e4b4c1c6839e88db098c2d28b49172d0e6605a81bd06ae2e545638b93058e1c5c236838d07322e3434a8b6e88db0d5c0de8b9f0dee1ed43c481a104b2098cbba81bd19362e745cf86570f6a1e2434896a5172e2e3428e82ff0f2a0ffc5c8443d837a224220cc62519390fe637a86fb1b2d0f9e1248b9287cb55fc1f0c7a508d10df668b954b1a3505ce4b28cde81db335466d8ccd19ae2e7c0768cd2816b0b1c05a940d02e602d40de838304c60df43d287111db6143c5dc8b8b175613d43e2854d0aa6444c18d907486fb1e943888edb07fa06f40d0878906ae1ea45c88b931742062c48e89230df622943ee84a313aa1d0205ac173016a0f82131d607173502d616880b506fa326c0de82c703420e0c05a877d15721ea448e826306ae2ecc5d58ac916e22ea4278809509fe3c243a98f0c84c7098c56396f9073f5a945c6437d837a143c0d0877d0ea20dfc1be835712b22ecc5d58ac916e213d404a8f0928e10df65c9837d073e432a1f0c173037a0f841c1d6c906ae0e0a1f0c173058e06843be83e106ae25645d98bab15922dc45d484f10dfe3b2c5d287b902ce42ac9698baf07fa2ae429385b90cbe1d1a1f0c1bd16de0b1c0de81a104c62b1c5c583990f124b4c3dc8ecb17190e7e27996b31a190e0e5d985b317510df6452837d111211dc5b78ac709fe2e4a0b9c5f707065d7c2df8f0324e205cc2ae43838b1616fc2da858286ff2ee41ab8ba086fb2e4c5b78b911cd22b1a1b5d3f700462d221aecb9f1a622c246918d4d148a344a1a2cca9094104260848d0b1d7e343a084c5ab09e6042469c433b895a4b4a17bd60b173d))) (q (ReplayFast.packedGroup 6 0x183e3c5831689ff0f44aea4475964613fa132c26519de0e5c595438b88ea315c1c58cee88eb0e541c48c76829b053471240a3a0be11d40519222862f147418b88928b5f38cc76485af1cdd178628e878b0f2916be4468b56829b240c0a645a59a9e4f14699459d95f2368c36345618f3a15821afc83910d20d7a213c4271df62b947464599849a40d22cbc35b17425a8c5b7404d8bee051402686268b231e84552834b069a093474a44c9a5ea4acc08184c88b1b2f7c1ad8b9c802b00dc4fa80148b0711f401b4015861a058409c8015142d15ae93a834e8acb0234047808b2a120aaa263c5ff028a601a202c5fd0092101423c829b098d14ae1e1852a8ac30eecac4455d88f200da2a9c7271955152609a96c288eb1c1423a84df2fed150e8fe86dd0626118a03cc0791271065e300847b032e17a2188c54305be0c422a1d5030b960f6c2a78ecb1525135e3dc838911d5130e26184d724d914ee393876a84e711ec13983348a3300cc0d2405580aa3a72285c1672bb1141e2dd8cbc89ff2bfc1c68ce289c32e4c1ab8baa89470d5c621449b86ae465224ac1030a25124e17e883086c314a41b044858bf2126a239c03313850f9e33583e688db446c00444558a46002221ec6fb14050ee60468ece873317c44124373818e32021aec65f1e990c661c6860e8623540c50542738f9a09ca170c83d180d06de09781b684971594b1242178e5e5df427284eb0ee24daa0edcc2d186e092460041bd95fa5be467041a184de5e2c52f4195872e0e24565413385f60bf45d2410d8cae148464340f990de4d2a076d5030bf611cc35e40b584de043412888df003a00845ae80b50eee5864a1c40b581ee251c242407984de0cd41c084e50329010e6978462805f1e940d081bd016a03b4017865f19361e8403f80f92f52090c1fe9663107a076c29d959d081204cc10b8fd7154a31942b3858d049a092c00a854b0a3615242a296432bb231440aa87870b5601e43d48605123a1934452850f1e5e13c4408860b09464344021907483b706f4076802f00fe1c44b31865f01f20ff4bd480b50342399413095d902d2076c138c3092b4a32ea130c5b10fbd076e39181da84971fdc3569034842f197c07c84092b3a10f427041338cbe5674204813304f63f5a0edcea11d3a01642368455054e02840b5407f816a00bc64d80ed037a06843d2807f2cc61d4425d87230ace1ed4b2986c7092657643c3856a82df2424294947f03223f5a099c9090a52319203fc02f193603b405a81bd03421d44732883d00fe594c3639663013b16c41ff824a80ff1c8c017c07f005e1a8404e802f00fe491c07681bd03421e94368957f0ace1ed46c28d3702dd0276017968b00fd00be04e802f01da02d40de87a504fa142c12c8216813b00bc05d807f016a1e9404e871101f21dd43bb86650cc63b6cb5e94150bea04ca04ec02f017601fc07680b5037a06840ed809d1a6e066416392d30ec21e141b9824f04c20d6c6878d1f1dd234b2127c5f50ac1027604e81bd01da00bc05d80b503420d7418c409d805e02ec03f80ed016a06f40d0870929b640a4344879d0e4212ec1298777206a11f400a839918ba08d4936871f028202740e3402f9d4201fc01780b50f4a141c188824f04e20b82188c07f292200be0de80ed0a0e076c1fe807f016a06840178d370332142c16392d30f0a092caf08d2c805f0c44017827c8633157418c4311aca61b1c16381db062200be75085bb02d25cdc0bf80532dfa00bc2cc43998a160c6636382c703b60c461b992d285c31c4436883990622580c15542718f3a0eec24a82712ef904ce9b6813305c2029c0e181c5264200da127c69f205251dc357813305c24bd4127413386120eec24a961f27be04cc05486e4855f029c6b7424f838a1232123d3cd21a908d64398619141d042612382ae80ff01fc07680b5037a068418c8109049e16341748373046a310416382dd25a50b1e675835b0d2508d63ce8309077640bc1a682350c25093e3d283191169042618c807f01da02d40de81a1023e16fc12783b907d635dc620858d06e61df4163891311e21f7427f835b173e34f40848d0489ff13fc2d58e171c2a38247098ebf1c1d13fe71e8e1d0d663832163cd77058d0ee6127831906ba02d2127c24f00fd0c6603f80ed016a06f40d082e907720c6462087172cfa154c0b7c7a50ace5764797816f02cd0c6603f80b505d20ee418c42dda3260d6c16e44bba95e25ea1dcd53b00fd08d6184823486bb1e7418483bb2c725df219dc86314dd0c663ce8309205e587c1dc84eb0c6208d629495bd1de65524149866308220c6202ac055046908763b3862504390c664078b5c85d316e427f422f8a4e16e4512411f8bee44d203fc0ed016a06f40d0850700fe08bc13e858d06e6047c62092d306ba150c2a9411f8b1a0dcc24a861104b6150c1ae8b071672047c28c42c798824b4a134c79d077627ac24a422f837a03b403f83730a0e0cec05a81a10f4a40a42b3827d0f6a1c84129822f18824b4c0b7c6f7107901fe03f81bd016a03b419d850702de12ec285407f837a03b428380b5067605bc2c68269188206842ae807f058d05be13490290e42085438f82e10b065f8c04582e902dd09a618484950c22160c13486250a5e0c64a2744bb867602d43d284ba8b1b21f41ad858d1bae) (q (ReplayFast.packedGroup 6 0x58b43ce8de30e361c8438f818f0862038c28696f10a725dcc8fe823d00be2aec05f880a809b08d472a962b05aa1bf4aec8787000a1e940518abb0b56579c48e892311761f741a2883d00fe13cc6df91a31cca01342df8d652c5a2b3404a8f0b25a50d6e5ed835b17310b9e2fb85bf1fa627d42048554846b028c72a82e70bf6378c28a8e971b0a308460a834505c2108450782350e2e2aec3028c2b0ace36fc91b89ac88433954051851517120d1417086ff05ce361460a85fb1d2e30844798c3f08425bc42768abb1b7e24ec45f44219caa028c28a8c2b0f6e0b9c6c28c15068a0b845c486ff0bf63a5c61096a105c214742108aba868b38d405142e781460b9c2dd81691e06141a173c0a31bc6395417394890e421c7c5c48ae11842038c0c7850d182a5bc471a82e10e2e0eec55d86ff1b7e0ffc1a243bb961a159a173c0a31caa2be4177851517122b844798c3f08d215041388e3505c22aec173846484e30c241dd861304e111a672a80a30a2a38d45708b8905c2025461f88f318420bbc55d86d109e611a4ab9977b2056105c61c4469a05a455482597ad2c5a354482c86c30cba41a2232c0950dfa197c27984652ae63c1c30b97b92156088435f868e88cb40b4169904b2c5a5582210c3ff0b4653ba1cac4f311b50c5e3dc86de850f23142ba412b8f6e181c21e4115987e1bf45c440a38146045472a8aba822b028c14381150256028c72a82d50e3616342d980050f0a58ac38b85671a6e1ed426e42d597c60d6c5d040198bfe0062146c2d50cca422a08ac1150519057e2f8815e85d3340c2d386070a4215c446388c9119e2394b3f96ef0c7a4d042308b0b09da349418b9225182904560518ba3022a04ac0518781187e2e241ca871b18720ba431287172c3e30f42108bd085d3045405182e9182a16b40958c3f0e3630e438f8b891842171421784170a3a3cf472a8be508ca2a9c23444658b5a2b8475986f909c50ba609580a32cfa30fa08ac0a3174604ac0518c3f0e3604542cf85ad0b4e30541748c20822b028c0958c3f171230ac38d8e5517ca1edc1ca878108ca305428f8115135e11a65e8846909c71c5c2b3446985fa0e543c086f90c960c6c335411598721c84615879d1842171435b8607082e14ac08a871f085e45ea232cc391712119461085b905d3081417444658f6e181c2908571118e232446788eb11ca59fc37f863d08c2301c276922488431be427143178c0e147c3c58571082e231c4649233119e23941fe86b485ab0b8c40789e685030a0401742d39e6232c20afc15f226904ae095828d81460a1e72a8f2e82635a945e4412b9caa359409581312bb258ac4d782870f7257245de42878dfa00143be8a0c826316cc00284f70e621e1c3d489230fba165cab18b74825739546b2873105de028c27b8ba317122f9447987810dfa04ac4d78bd10f721cea095cba30f022f9427b87311842169c2328c2b02620b842878f3122a622342e28ae10a5204ac1fe969e82632e8c3c08c210b4e2f9409886bf0d86215c61c8c150b8a197c28e8f331d4a23ea098c7310262108479a84690acd00660a289f5252600642ab8aa510090536361814c84471edc3dc84771a9233bc3308222848b13dc17381311c7e1194724413189ee13fca38412ba53e1e9c48040a39caa446c051948917ea4b7406486c70d7e2ddc4f88bd281471b2436a86c9014652245d040a39caa1b2436c911b107e494c2ce92dd0f2e522436682ef1826307ca658c37082e0c5c05187510d2a04ac1dd824500fa352a095d4890d2a1d4492991e925ba1b34a658c1f186e105c18b8b871342267488d8c130b3e1e5c5e78121025604c4303807d185104c620b878b0b3e376c919844b07fa3e9c05d800d0d7504ae17e878b0a3a0a3416982d507920a1c1b6887110ba232447b84e72672196432d812b0262182c30487d4862f1ee47958bcf07920eec79b40a3983e1e2c28e91e90b3e3acc48b831729de3ba456f88cb0cae0ff460293391876181c0518c288db352245f146c99caa494c96e911b0db21b34a6586c88dbf1dfc4f846c9981a1dfc96e86cd0e620bbc5c08bdd185a306466784171e561b2236cc83f25ba1b34a65873105de167435f91e90b3e1b6436f8b6f172e2e7437e82d7082e3cac50646dfa99613dc39892dd0d7e47a42cf86df0dfa1d4434a8b7d16f62e0cad784171bb62b1446d860707fa028c5bf46df907e13dc50687b90dbe0b5c4ef8f2b0c0a587c5e5841717891b7e3dc87b716fa2dfc5bd8b732b5e2a9c56246d989ee2f5c5ba8bdf17b21bf46ed8a0d0c0a1ee4b0f8bbc8dab522461846c9a5ba1afc4f846c78efe1e0468346c18dae51f43414361857e47f43fa420d841a57720c4c5290be21c0c3308ef306c2062455246bd8d061a1402f8a3c8d7701440bb8d8086835a6c1a0801f00623d8235bc6b704a51ae62818f3e8d6f1c0403446ad8efe1e046938b9f1a5634c4696814d1a0d1a567ed86fd0dea2e12349c407081e2a92346c4110a8a1024748468799260f72335c25d0f7246ec1e480808cd31c6c134466796d604bc768465d9d9a04bc5b34653830e25c231ac12f182915ae656812f15e506463d78175060215ac50940b181620e1c1c78b8c82bf149c0c8815e8c4f1a34287461f870e0e24681461b831a5cba245c463091518463a18631219d) (ReplayFast.packedGroup 6 0x3cbc55d80e102da159c62084f70f6a1bd4650851b013a1f4409f409d988205b455d8f2f04625f4c01781ae807b028c2e24029802a0134a4086d10f2e1ebc0268015290208d401480a31d4100a6026801529021b443cb82350616199401887112fa648fc4554015807a197c3d08e55009a00a40b4809d1b4a3cbc085850f0312057c3fb959d24ba109400a418985c22aec134811190a205fa085c169081a05fc43c8464813b0134014803d0cbe39542de85b91e5e2aec07084f702160b8428786fb135e569c6208111013a3054570820510890276002809d1cc9042e72a80290b7a3cbc0708abb09ee16e42cf8169007a197c3d0804d2b3e569c1cf8837006e18142bd86250d260894171818108c21afc0fc8ead0a3e3052014c03d0cbe1e8472a804d005206246d28f2f157605b408582e10a1e10c411182699a7609167328c14844721e43d08da5067d06061ad8c2a82171e846d2865f0e22567c0b08edb0f42060423e8561006e054c1ba810b091906063d0800d0302054c2464161880e00dc0b0811702fd06060b08180831300a401e85690b8900a601e865f0f4239540268711044656744cc8f2f1576038427b802902de38ec170850f0df605b47a28f4307a63bbca518c410a1609120b6cabb1e5e0b742d38c208053395402682231332038455d8f2f007a197cace87a10e22167c0b686830d7e3bbc65d94a3188200a417086fb0d5214acbf181af0efa5764095816706b6062416341af984206bc3028607152e30aa0d7c0e1035e1ee45e840299caa0134111803d0cbe56744cc8abb1dde528c620871102da1a0c35f8edb1e5e038427b954f080a00a41ba81750ace37e437a86a90a560d241e080e3014a133c23085250eb223e20d7c4f7253e1df43c08ba282db197c0aec4091ddd03e638886830cc6108a032c58d187100f672a804d0e2211a401e87a302d2512c2828779061a0c2422e8c4100ca3cbc55d86d12b2a0384187868302fe13dc11c84bd0b3e05b4170850f07d21beca278605253e1d747a38f1124d61b0c32e8d5080cb05a42de817e807b013472a84690e2200f47978abb0da21cf42e286c100ca094c07084f70ac214ac3ce847d03460574ab380f925ea49c4bf5915321fa01841e88acc82bb082c43284bd0a1d03e60ae8eda81c30b5461f4065819a038428b8435277a082a01ec04d1caa11a43cb80f904d247a4aee852b08fa068c01e92f502f20192001c0031ffe10cc0304065a5ba1afc620850f068201840c58bef17ce13d45fa4061835e0fdc85a403d809a395423480f9007a1e5caee847d04d214ac0d192dd0d7e47a42cf8c4129961e941948061291e0884287834100ca2efc5f58be909262e42032c80103160a6c14f83a713fe0d7a030c04d1caa11a407c803d0f2e577423e826923d21c4434480bb0a0a317403295f102ea01841e0809f05ea1a5a01ed5dd25ba1c4433f8c59007910f627b8dda87ef06bca7b9052807b21443cb847d04d214ac0d18c4104fe0fdc01e817a8807238c472837d90de22641b6837c807b21441fe92dd0d7e47a42cf850f0f2e0ca401e80592faa4e8419e883f28f618142018bef01922f9c21e8bf48807062c03a840307a20f2c8a04403a1ce0f24876407597be2f5c2b78bd8807b3d7c01e807487ef4b7435f8c41068320fc5658acf15a22b7c56c87b904831bec50642278e2202ec74e41118e221174a47866100a902e65f389ff17a901d67af8c0f02220804113882b105a4a6c3f18241017201d207cc797009a39542348711097a495c77186bf09ba09a4acf8689069a21e41ba80f902f6042e97a92b323ca132495b84c101f611e4af640f984d21e5c1ba890b10f2310438886892996167c13f816502ee352c1e0834126ae0fdca3b80f90d5a57c46fc872f019e132c17a80fb0972139c085840317de27fc5ee44038f9a100a085c10b13fe2b3a273cbe313fe2fd2201c4e7080627fc27fcbeb0c0e2fb2201c403105e1c5403682b312f225d40ec92ac89cf09f420181f7108243fc39a90ea880738547058e131c1a33c437a86570c1d03e61ba8d4b07360f7c247827f0e4e01249048a6d0c62096c14d80e5020e100c276810b15b2139c31e84e311c62ca407c8b0889cf2b543038ad689c718f447387dd0e7e0f447c580972029100e7af88010806000a13ec27d22d50d36552834c89bb12f433185050ce605840bb81750c8e00da25ec4070d26103c1a644698e222664368834521de00dc407816106ba05fc7bf868281571c443308c5d0ce602ac74e44658cbe567c5528836887f3a8411a433f8f420fa40bf84270cfe37a419f92ba884f143c2134431809a1c44250850f009a10c411c8427805e109c83a911306362e8a218c03702c205fa211c7110d061a2c3b782390b051086a408037047229e21d3c9b9262a01b21a6c03702c211f4b4d834c82db1e8c552816d006d0d16388823908223b6a13ec4bd087e112c8b14029884600a211ac7110cca08c434442238eea56744fa42058f72088c4298f10827f5654a38813f29660f44bfe413f874e16bc76940bf8c3e57fc67740a38f3a19c4346407f8c0e376a026c0a3046a01342dd8205139a00ba026ce55046a1e9405195d90f0e01341a2883d00fe246438d898d1cca09f455d858d0c0a105c09f407f9caa08d41a2807f27da49cc051804d0f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fa002c00b0a2a39540328abb009a1c4404e84170f16005412285a30a3a006401486bf000a00c45708ba307fa04bcb9188b9118a15d40aa830f044220cc3348bd08053006472a800b0a2a00541228065013a1e2c55d8417009a1c5c2b38657090a0b8434d88dd1b7d006672a800b0a2a005412280651576027420b804d01c21b44361803129020ff43ce84bd072a0b8200ac00b0a2a01340c787110da20d14a408e1a801700f4005804d00521c440b4835d2f5208e43419481002a491c00c87a31caa3cbc1228abb2b4e1af41cf86930c0a18941708c85030100f602680290e22002c0b4835d2f5208e43419481002a00643d1944b097a0d343bc83e9289e181472a8abb05c2491c1228f2f190a093c0c04029801605a400a924700321e8c02687110052197c365803d046a53c411c8e551e5e091455d80e10b5a13dcad3839f006e1814312842503025b4c28f88c2807b00a4365800b002a491c00c804d07fa19fc72a8f2f048a2aec07085ad007a00bc17086fb135e02fc24f849d1cb6060201ec65f015a1804203840f101a072c0e78591083e0de42a440298d7e002c0b48015248e00643d1804d0da214149b28e55042a1c7c12787212b4e3cbc1228abb05c2048c0c094dd0b5a13c41ff8231047219fc28f954b2f42110c01b88b9082a513c91a91672da50066929800b8016197c0268711007a1a0ca7d82392902395401487a1002a2aec358800d009e006409e82b70e36143a00cd4fb0f4200642e2404f851a17140b0403d9caa00a4797800b002a01343658abb007a013c170850f00d209142e28d3a80d308d42ff81450355013e026800b00521c44365803d29e208e411a8e551e5e2aec07084f702da027400a80ad0c02132455793c70c4e11842638ca30b8a38ac0c08563006d00f672a80291e5e002c55d86cb01c213dc0b6804d0e2200540d6827f07fa19fc62c803d05c2143c37d804f1e86109c7a28fc3028a5bf404b83ed294602c483e404f8d42171201ec7110cfe316432f80ad0c021774203840f16a620342e28c6503960af471585390bc64be4a9b40298ad2002e72a804d002a002c01883fd005247347978065013a1e2c38886c1157605b420b803d282a1a7c2fa82450302181c919403d9e5e2aec17084f101c2143c36191788063520438880f90d161a0cb4d8239043100a6771800b8d7e3954026801500163cbc04e806515761b4420b936505c21a7c27886e10489002e3cb87af29121e5c01486bf1caa0134388801504fe1abc01e82352d3611f4034800b0582559c14b829f05ea574493180cf085e02a42cf9489035a0ca439786d300622fbc27f8be717a62fd427a84e2806301b40c583a7009e26e2005c04d002a1e5c01e8029046a5a6c23e80690e2200c497a817925660aa400581c680631e5c0268235002a5a6c23e806904720d343578711272e028c14d80312d3a013411a969b0f2e5224287801508fa01a411c8e550b82167c05586c717de581416c84e701722fac0958bec80630cf40189476815752242878797069a5a6c19482d908c620bc4ff806d26525e7c0c58bbd17c2097c4dc40a3a912143c3cb82352d3611f438881070552028c48796b902ea532c22182cb044a11fc1e18a6c81470c241bc94f9069d01a638886890a0a31740bb82ae807b013400a86af0b82167ca44879700520e6c35f8e550e220ff4338867f0212316423e803d05a20b0417a80a1239a0aac455825b05f20c240348bef2c0a13fc5f38bf5080626ea034c0b1031601a40ed873f183e15bc6094069920a0df4483403d8f2e2d4c15682a71d42029c1a683ed2cf25ae49fa9357006307140bd40299caa005402680291e5e02740328abb02da1b4420b936505c21a7c2788749299617148ba4029809a005401486af00620d240b28d4a806308d4aee40299caa013400a867f29121c44084834902ca1abc6a54027846a089a00ac0150e36005401381690f4614140268711042a1c844d7871f282a569c0d18a3701c600a422e8031046a1a24a25823902fe1de401e86030c4a1c5c224944e807b1c8410f83f30a061c5c07d95ed098100c63889337006208c4be38ea080631e8ca2584bd0ef2180c312944e80531e8c293942f00d21f34abe4027802a1c6c00a8029009a1e7401e80310cca08c418582351d423a0c013403d802a3954a44809d157605b401480650e421e743c58417048a1714797804d04a600f407c86bf01460b8427886e081471c8412980f90a561e7423e86690a0602acacf8717069a087caf886b9098203ec2388a36807b14741fe84bd2522044445c8155050d00a600a804d0052326cb41865f046208e40ae40299caa0054a44816d15760274797804d0e22019420b879d005200d4332823129020c2c11a97d3085a00bc01e854b1de641bc888818106360ba2014ce55002a01343348c410e421e74a44806502da2aec04e8f2f04a611f429581a300520b8427880a301f21afc38b85670f6a1bdc0b3810b152e18149a0929f11ca1d6cb4b410b83020eec65140a3881210441a64029881600a204ed5d9184100a62fe821f0d71005600a830b009a520472a8029013a1664368409d8f460c2ca4082310cca1c443668109069e15e48f44029809a005411a83fd29021afc18582310062007c72a871100521e8412683e72e9622dc1a5826b299a) (q (ReplayFast.packedGroup 6 0x1cc431990d50132030cb3787fd031201048ae9145223e43c404482b303b2039c93e903104fe58b2020c7fd2cde01040558151229a45c487c82b3011207643ab4151af8a112c9c640aba24602ac89240c38e96016204cd16322e602ac8bb4067a83a1c5c2584047a83a1c5c25880590e9604340b682911f6e0164a0e802f0cfe3eac7de8f870e6218cc7d380f5008e3ee4248818909fa3e7445780670566030a023d41d005e05b47db8f8701ea011c3849544808f05b47c3810d1f7a016433f8fab283a1944326850d0bf61da47ac8047013205447bd418f821a162a02cc18f0b7e507438480590ede1a1434182cd08260b7416a4059a83a1c240c785bf00b21a1434182cd08260b6416ec025281a49ca16cc18f05ab170c08542cf8f9e20843bd4059831e16fca0e870900b25b8433282cf031e50743bb85bf00b24e8432f85bb0dae1c5c332866301f2063c2e182d5062a04b216ac18f0b860b6453282d485b3063c0b687092a8a202a16acb451a290b3e012940d04790166167801d00b21c24345805b07b2063c2dd816d02f600141e742cf831e170c02c87090d1608ec09640598e124cd40c785c30cbe507402f802f00b2198c2df96fd0b761b5c0b6817b2bc60abc570418f831e0434010864d0bee05b4a0e82cf18c25bf40c242cf831e05b402d8184859b5b14342418f8f661c24a0e810d0c9a17dc0b685fb031e1a0c00488510309063e086864d0bf650742fb87092dc205b43b786630cca197c33c87b1273621946238185006e523c0c78a6482db0434a0e870902da0b343428c610eee1dbc029858b27410b36384816d00a247943aa850d23c50b2e5b58b5b16162d7c5a786db163905b6367816d23ca0024165416d8e921b3c086865102f20c9c0b693bf05970f74096416d821a19440bc8327283a5d7c86a86cf005e1c5c38496bf25ea05b4574812c857b14345a1410d9542042c08682bd3065043630e80d11542002401680c70036181408687cd047a502409642c7a3ca35ea15ec6210c46281a0fac1f524e64e7a084c005021107d69cf91dd07ea1a22086cc9b0e2e2d0c0fa802f18722b045388aad021a2a6a15dc6630d110abe1438ffe82df05bc5fb429f82ea27fc38e829b800a1fca148cfbd09aa3eda143cc391842105c5fb42838f5a04b213dc6610ef21dcc18383f084e7088441840ed8ee203b2138c62528f503de33080f7046208e4bec8483006d086638791cd266a0862135c00506fd03863c3840b14b232fc07084ed08c248920d8d27103610896bd1822484d3056c653425f973a2f7c1aa8bb484b3572c5d04109a3d20422129c5872ec109462fc802e849f186416787ce849b5a9409642458fde0f72113cd570712381a0d8d47323ca1342055d7c5260202aa0a9ca0102a502660d88098844b166c2c94223859a169210fc57f0aee1a8a10cd389033108561aa8b94841b16c45f542058b464ce20fcd5971aad07465438822839711740bd41af866a5e2c58c41ab84b60dec2e941a98f02135a0c8c6f50df639820c7c02502dd0626354820c82df0014747416d803600ac4b08a7113de2a140a9812f104d05a66108357172d02661f1849706a21fb404c40b3816606a20b3c56b18ad0596427823c82bf3f841ed40c9819205540af8025172103260af8025172203249298bea8193561c5fa815f25ba47a406485c317dd03260b08bf10b3e157c0b296a50a3a2efc1c480c90dfa1bec5bb8be7100e47341ec8bed09fe2b3c1cd8d5281930bec3c086bf01923acc4758a63159e07b45f9938917cd05962e08be882c300145d4415f82be2e445e9800506aa2ea20afc0051d1e2fdc0af852317dd057e0028e8f17a62fdc5fa80c908da4b745f486bf0efe057c4f88b7682bf2fa43bf80c9066e08dc5f392012ad21bec27a89910a4903063888661075609bc05d8283018209420aed77d075606820aacbf7000a28c209fc239046200da09ec005249104b6002885a82570b1415d41238422144208fcb9706aa2eba088d6252ab2562a085c0050213002442d410780be016474e40f9800a003a027c04f086e11447c340e18b52584a03cc3af00f2068206ad4390eee03da069d1fb2ef651f425f404984e61984137959f0092176c54394392fca46bca8740b987221bf48dd89f104422712058c0cd01960f12056c6a7299502ae26684911265028e92394ed27cd027638091fc80cb03740324069a96a0b04032c0cb05e9013e87884451f090136324880a806321ac19983648053293c56f400580520014a2f830101aa034c06880c700121e748f492dd20861b349d1834f02ea0a42014ce55000a00a4a448030807b1e04b1a40299caa00140189587005100c625d89a8805300144fc80d501a61cba00cd19f1585005600280d501a627e4a44872e8017218c19d86f7157d001600580052b0e0022005c00500120014005879703224e62005d259000b002c02694910016001400a85bb02d2187409694df20690056002871b0016145472a809d000a2aec026871101c2005412285a30a3a378c39685410e5609c40c080e318821edc00c81fb05c100662fc8509014a193c8f991ed0c0a11841fe87ba802b002c28a8e550cbe01342fb85bf02de567471d818105ce0b8401a823504f613cc1fe85671ba20742002c04d00161c4400285bb02d2096408f847308ba) (ReplayFast.packedGroup 6 0x3014090812718620514609826b187e494c60f948d117e4b7444d86bf17ea0ffc8c486cd186d06260498ba103122f3c17e86010242049c0c78c31028a304c1358c3f04124cac1ec925318760e6c60f948d1172473443687bd170d06260c7869c829f053c61f4121829e30fc88d8093024206220a7c09304d5052e04982091741048660980931742063c6188bf524a6307c0908be3029e2b7c097948d117e226c96e81970d7e30141ff91890295065e0498ba115be304c0978c1f031e30c4a4696a5179e22e491a81bf18522fd44038b8703c2065c61d41e1831e30c40498ba1025e523445c886d117e23bc12e934b000a4b74ac38bb90d7e30dc3c7832d03c106fe0c78c3125ca5a945e74197983e304c0c78c3101262e8456f812f291a22e4462851d17ea16b43918c370ae21814303866128f624d4614414f82422f8c72a9253183e304c0c78bf525ba06fc35f8c0503160ffc46d84170297561c61b412181262e841e3820881272fd40c78c31032e30fc0908bcf2486304c2d6924f026e051c0939201060600945f1809315be07dc4d18c5d049a08cc2208c1f291a22ec3c888e313fa092a090c18f1862024c56f8bf5004a2f8c0028bb913460d8c1ce82ff0426049c0a381370296304c3bf824d049e301419b8121029e2e1a127c5ad1f960ffc9ee4121866e0482126c1531dbd084e3dc8197187e063c618802517c6024c56f81f707262fd419383230ee6402c609877f0b5a09340028bb905fe00945f1839d062a268c8d2823b170e084c0a7c0811875024e0cb8c3f0126053c19187791a01024e5fa818f186200945f180051772304c3bf85ad241649440a19569060e2f3c3dc8387073a4e5c602818b0a1e0ffc12683d1046e2f3c3dc8be3170e0bbcc0491410126243a126cbf5031e3014618901f046e2e1a0dfc6010392554497a81bf2f9e16f4a4f424b8c7e30a20cbc197004a2f8a0c7c18f000a115412c4247800a205210bc005232d03064fc80c083a30024126408f811e0742104c0052b95078e50c828c815f1b1405741df84d6355a0ecc1ef04a5072e1e585d881d3020c07441bd806a0fea0d9c6fb1145067e0658372832f00148c8418f8a4600940c4c26b187d05ce002964682df0104064416d82aa2a84064415582de00940aa8b9082c30584064835715422fda0a8c6570bc101268e6804882330014131410d8e0a488407f905e81f300145d98883173503de3cd980101eb34bc4e340c181ee0302079c6fd05a503b6171842080c70c4c0a586ab0ab10166031800900b204b2031d5872de2137c30c80ed01ba018cbb1872f032e0542031c5ef00c65bc2076d6f110e60af4b7885ef1d2e03b426f861901ea03e43b8879d0bca5cf4a4f817b256e040c24a80f3094e1a2207cc8732de217bc74b80ed09be016430c87cf049e038c0818005078a58a433640f5ade2137c3b786e901f103b607a80ed08761ba4442810d0ee214a42a58455023202ea086c5ef01ea1864a0740f5ade2153c30c85ef01ea161428080f90ee2111a07cc24f0e5d03d607685ef0c325e14b7880f509be03e44cf40f5ade2153c30c85ef0ee21e442f2800901ea589207cc6190f9e093c0f483b90e5d03d62df887881db153cb7886190bde03b43b885e5088e1f1437196f10bde18643b885e509b2099c43987c9141e292c10b40ed8c321f3c02c80ed03d20674002836481db5bc426f824f0c321f3c02c80ed048e1b9c07a8005016103d62f786190bd2093cb7884df01da091c23d949281db186438b8585133d016607696f101f2067c30c85ef01ea032c3f4810d0e4601644cf410dade203d401286190fd20e8c07685ef033e032c4c481030a1a033408688850a9e03e4867872f08be1b8c2df83d50f921dec29b9761039503d608680f901ea0b6a0a8c61908761614397410d81da5bc407c861910e61d3408280771302294421d851281db5bc430c810d07b61f3c161810501d90436b7880f901ea5bfc70140f989be5bc207ac5ef28ed03be87d90f508723e32073c0d10c221262061d43d005d02ae17985cb0c1a188ca37925e80cf0ebc0cc845907b5018e3a287c480b3092c9d940418e12508402040478a52510a020c71700ce03e400280410e2e00945cf960b00cd0106031805900ce1b2c02080051571010602c86cf001202ac033877d031e1afc086941d0e2e1ea448e80c30f7e0104b7c839701ce003c023874b1d95011e3df88bb114a11d40b981bd19ce0ffc02340e7ac3e433c62040c380b21afc03386cf00121ed4a0e92d30dee0014270404180b21b2c0558adb015600145678041082e1c5c033800f015650341b58ad48157016436586cf0bf6082204cc0051625019e02c86cf00121b2c020812d0d220a1a031c059021a167c3a48650808f1bdc626954b09da167c3284041808201640868749036602b2020c059021a507438b8041099612243a493ad2cde13348bb404180b21b3c020941d0e2e11340b680590e96019ca0e871709621d2402086cb0d9e0434398863322963edc87b917322e2011c0a8806322ba448c33f82b3221a269c01f875680c7018ca73913310120ac441487e516ca0e941e6910d24ea456a033c0671f0e03d47d3404180b21d24020406781e203bc87240478e1207640ef81e32162420c99a95e28083019c023806300b25074017867f021a))) (q (ReplayFast.packedGroup 6 0x52409c831300c613e44cd408ba3ca16e4000813b0cf24b6c091817c80f716e4575871100f60b9414780a3027501ee57593d1011616e43cd80050a4e1a5c153809f23fa018c0b1813902f9018e2dc8527006e018c7dd40738bb614641c04035806a1c1c337826d00e501d6048855c80e72204378406997ca2b840fb8c3280cf21ec0ef40658c4a3c04b8e40538b465882028c4f702d900fe24383a0801b0014018800d0b3e17dc723863b1e065d7a01dc19100822fd2018c03b041a00ec3d280310012349a01dc5ab02de0032018c357000a3672014c7a504460014251400d801a001401885a9005100c6002800d102616cc5f5402989362e6a006c9b11356085a003c3110bee019c055400188aa00248f4800102f20c9c00491e9004a1e440008179000e493c96e85bd2566014433f80c7019a032c067836500a618c2003c209001a50fa000c00500124b743c8803f000e00040a39648800f0c1c09b817b064a07649a64001807e13ac00491e90b7a1e44ac394cb007e009412580310002084c0b680d1000e38040149201064e02ec0ba824f10d6253c8f34029804a3804177803b03c248b422b4007801247a40128001006203440b69587007e092c96e86bf0b7a1e44805821307fa19fc900800709da21ac47091e700ea05c4032400780124b7433f92010cf60ff48f48025000200c4068816d0b7a1e44ac394cb007e092c12c86bf2016084c18a800700d20cdc01484f7181a2f745c08317179100a64d980750052445c7d480f304d2441a034d20107fa03440c5807503ba01a43a882d3005333640fb802880d348047f2832727ce05d4032c0b10395001e900831505de0194034827f066e51dc21f824302e218c40398327049a5f542ea8e9d0b8e001c1ef908d0da620ac58f84d3110e11ba01dc50f10d6479c07f803b0c62158c500403f849600fc05c807a81df2f8456e81f7185d02e6004920128be0c0c09b814723d216f496e80ad0062000412c80250f22402c10995870cfe08dc33e8c5d04660a4c1778f4104b6167c0b681e109da01fc6068c2317ba33645c0877f0f6e02e203fc0ef01e207dc5eb8bd900fe2f6a078cad515a601fc56b407b80121e4480591e90b3e16f412c80010062009412592dd015a00fc0ba8147026e084ca3d836510d607a407883210ce601ea078c127004a1de4182816d01a2115c1fe828b0bda03c427b810d03ee2b545698ad7113e5232086cbd906a6599c5ed40f1981a2f2476a8ad918462f7445c818d096903460c78bb280f7002410980250f220d9406f80d1007e04dc0a392dd0062402c1909587046e19f40a989c908c626da01fc00928f600943c8924f0ada05ea018c00923d216f43c8925b2416050c0e38252800300fc004803124160c143bb91e924b6071c0a195690b7a4b74ac3867f0476532c000403f84260322018c213019200248f4802525ba16f43c88213000a092c01f80f100f648041938147026e04ac05684eb0e2a145c28788e1141200c406680ff021a07fc1ba8279006e2c44b53407b81e200fc00491e9000a092c2de92dd04261e44ac394cb00f600248f485bd2b0e532c96e8673047608cc078803f000a0006004924f23d200942de82130f2205ec38a812b245a0004018830713f901ee0128e0105de19cc11d800502ea04dc18f824f0a6216043bd886b141201ec54882c5066606944df815b1eea3e1c7c081251f15056e86490db0872432486e412b801247a401285bd25ba084c3c88365015a21ac38a40f1807e00248f48025000a16f40bc924f064e4acc02880c7019a032c067823d00a700248f485bd25ba009405682130f22561c339812b037a253201fc005001247a401292dd0f22084c01f92f502f24efc9de8053249e033406595870cfe3f944a68325060a09ea01fc00923d20094109803f05de09fc47082d104b24b7435f859f01e213dc3208f8911ce1f743a081b30de60a543e2844f202103c600491e9004a084c177827f11c209642de859f0f22402c6068bdd18322b640ad851d07262ffc0c58f2103f500fe1fe800923d20094002824b04b216f42cf879120164b741098315007e03c427b8c0d17fe08049008bc9068630640ad87b90a3a1bf4a774201801219fc96e415b866e2e02078c009042647a496e8259000a092c2cf80f10a1e12cc9d240f1804a3c8478f8f8921ce437c078827f199e1bf44d995d481e30c54078867f21ad03c60ad83a4807f0ff435f848f09e6143c33f8f8921ce437cac390d701e24bdc03a8201007e1f8c16b882d04550966109812084a705ec12987790eee0b3a129c32302f60c1c91641c7a4160c1c0a19251004a4bd40e3424b84960022127c2ef105e1c7422b806d02960a6c16b8b708497106c96e41c780121e440e341e596f20b5c5ea41c7839e071c69085f503c908f63c88e5c84272a840044209860205dc1a741e1853e01b20dfc5eb0792439a0cbcbad17662ebc6ed8bb4805b1f0cb36401b805a006c11e418f974e07dc56440ef97be07dc56d404f809e03ba090c18f1862024c09081270312052c0a780051772494c60f878f03c2304c43c81bf291a168428e88b9118a561c61b8bf5085a081420b86390aea0cc40cb973b0a1e44920f0d11b029d06fe609814b24a606240908093031e2fd40cb818b180a143c42883ff21e50626049818f0312) (q (ReplayFast.packedGroup 6 0x1dd4bb94079954200d40854047a77e1a2a01ac7092e4a1c2401a80470ede1a143ce8041275202cc2058717297a00043b993ff125a1e6c3c88411016e01f403780a0808f00d4059840b0e124ea420887170082011c03c871f003e16dcac887f9073202dc07940798e125c9400183af0e1202cc20880350e2e011c020840b00f21c6c00183b3076e2d0c04793a912164cdc05b800101e21344017865520160abc165408f85d61d5408183b30aa232da03cc08d1212332c073404788161c243ba8527008e22742a281b1030900d6059840b08221c249d4871700821b2c36786710cfe030c01a87710ef2149c29480790e421fe44ca81cd04ae18443a583b0806b02cc33886cb0d9e19fc061840b0e124ea438b8001011e1e6c002871f2d4a08742dc8995006a2a3a047c6cf016619c433f80c308161c249d48411016e102438b967d0e4252f407a877b011e01f41d785da81eb03d405987090e2e1e74084810d19961f14a4f854d02f9043638b8709275259f4059840b297a1b3c20880b70ce219fc06187f900f904269df8e2881eb02cc384939481671c24b92870927521c5c02080010e4256cc38f80f501ee514408680050a4e008c20e80cb0212043c059868b23fa5b02059d7ad0a4e000438b871f28a21b3c059805b80b603c2087c13b021b010439087170e3e1c24ad980f501ce295400141098a06489207bc7c9000503d600f892d0ee639ea079c0b301e3000440c40b3805e01f2050c119011205b405980a11731038e93993ed0a71038638795ba803f327466583af083206641de862f034a597c00f40db8832185206bcbf5115a005a06ad21b1d420c4a062d7eb01ad014e02980c481a3010436840b9843e10a205ac86d246a06340d59400810b000c1db8a29010902ce0028cbf01c213c427040ad800a561c6dc91e90b3e36f492985c10b8636ac6cf80c9004a36dc0a6841719a613dc6dd86e111b61c0c33096a51b220ff46b093970d120bf41398b14806b1c7c00097a515e200d42ca40ab8df20dc2031c3af00c606ba054c0010301028e00280a186ae2ec204fc273017502461db82e50335021e31497cc80ff18d45d1403fa4e64fb401f403180de00c4969407b800a38c2001c001000601ea03ecae11712301c2268c3d075a2f42001caa107b2000496e91e90b3e51ec302911b0b7a148c07c80c902961afc27b863d11ce1f7439c86fd0d66238c45d8005083601f467d863103de02b40438b1f13ca07ac054816b09f6145c3c886cd0006057403f91cd17f6105c0ed407f89ee01fc0df810c8007052c2de859f192e043c29e853f07fa049c0f297cf00064e5c562408982d20222045c1691b6902260028bae810b1cb439580e280fb000404283d9025a09c4a3d8605154204242cf8001025a4b7402c80f9000a032403e8087829613dc366819680fb000409692dd0d7e04242cf805901f2052c27b863d11ce1f7412487390dea021c1aa8bd500fa2f82043c001172601f45cf40858002446c03d408395922b841ab8ac680f70f640964079ab560a2466e401f834e069400e8072800f17ec3b887791b2a122c003801f068e09dc49683f8800f14b42fd80070a8e4f640e480b3292e3b2a031c3af00f209bc52f80a1070207ac12a4053800a25b4029835912f20014012805312da0d5c4b3405380a625e4002896d06aa022a029c0530a46269a029c05300f6024404f8089010a014c03d80911556020c54193f111ae21dc46980628107014c03d8091155602140448083135627b414e93a912be0e5c04381b9119a205c290923510da2a642e888d30f361814ad58a2c810f01ec0298091155626ac14e93a9010a022404380a30ba6466c2e8851b1532181431b85b90f36008464e87cf12165d9c86240a380a601ec04889ab13da235c43b88d3013f5a945164091804a47a4042808324a6170404889e11512295c53d96a51446234c4388875117a207c6df86eb14ce4e5c4a94091a3d21704929809f24a647a42e0809111ae21dc46996a50145027e04888d1119227744e9809f13b1028e04888d11192287c5108a1b013f181c10289968123021404493f1233629d203dc053156a2a749298a8b0a42021404480250ba62e6c46b887711a604c2031c02513d9014e0428083000201ec02989ed012228b44698875103e018c4af86eb053a5c94541409180020ebc2ef8419153202444af819d29c250d431583810dca1bb4b83409193da0214041829d2e4a2a0c09796170dd5014e029808b8002259a029c06312821e4404280832d4a402c04588d3143e04bc375923d00a5022e042808310ea207c375898480a7494cb528a1b143e014c510407b800202140418ab51736018c4aa829d2e4a3034929812f0dd62a2c52d881b117a014a031c001053a3aa201ac4ef08550086031870713f65c9401a89f90aa60b9403d809f004101ee002806300f60244383972513f6022c15f4091800203d2045c3d900c61c1c4fc89fb2e4a00d403d8005006e1c8c00085270f9a228408e80f680f7018c4fd92470b721e6c2938063016a47f403d85f12e721204843407b80c61e6c39381a1077e1f3406d822501a9018e93486a100c601ec08540218b72149c0108e9f045e1f0cac9407b993a0ebc317862d1af22da4765406382161e6c00080050a4e086c38887c500f60aac07d91fd0116) (ReplayFast.packedGroup 6 0x36a45db851f16d22d34395807a801f1b440764007800a00040038e350706000400396a51c6a003c037939702b2002c6fc87a50efa04640aa804f147e053c38d8ab925a61be417b400f800a5a9438b83e50e462ae44fc800f001603dc009809d000e14ec330939700021c3c250820f0e461c5c53989b712161b4c3d283c7023209ac3688155070623ec27b9527094a12bc89e903f00c203aa009c6610e461c5c00387a50025003e00387170e4619843d2800f00271b44845400f8cc203dc005805f0cc2001c387800f0e4626dc38b87a50a6629342c7400f8cc203dc000877b27da0c4a003c0f70016000401796a5000a001c3818661136e1a940218360800f5a940028023001e00bc07b800b002617dc00b9335109e001c8fe8044802f003c00985b5001a0104256800b2d4a37e403780050002056403492d28027003c020800b2d4a001400980cf01be130c26f8507002d004eb528005001e010401780f7001600040098c55013a005c2fd8164802700d40098507001d004eb52800500260edc011803980ee0f7201ac65f2d4a001401780f70016017a00bc4ad00020564034803e8027003c02096a5000a00bc07b800b271e396432f805e801f003c00580170c065054005800f2d4a00bc164800124e60afc6fc806f02b212b4002877d0002004a00bc00b2d4a00bc164800124e60afc6fc806f001e05643be8035095a0014009c11909c209ac47581ec801f0014005802f2d4a0b240009273057e4fb400d80f7002e1dd43398c5d00b6003c02b890f02be004a00bc00b2d4a00bc164800124e60afc6fc93ed003603dc01c93a900be0f641eb83dd186a0ed41db82d10252114c17881052592243cb60805b04225bf4a218065017215e400b880308ae25aa00bc4ad00de000400b826a80cb0b4403781830b120b1c032405f80024fb402f406592d6035a01cc00b2d4a00bc00093ed01ee1f0c01c884f02ca051404e8dc70d0d017e04e80e329fd011600093a90bfe27d434086770ab6045ca7f403f80de00343ff40318e561cb41d783671af2067c152402987ba00465b482e50c46314a005c03f00b21e9400585c5056a106470f83b7005200442f9939708be197c2be4011802200ba014c79b14920ce403297e31c5e24f2008c79b0002010c2728487152a1c8c49e939b02465c72005c00100160ad420c80710c4a3c04008802f152a048c49e4011a72e036a005c07d0022017c75496a5001a1afc01f80010106002ca06871b000a056436280450f52247445d80290f4a02240188b9f0df22dba018cc8d02e500a6b068b9f0df22b8a005c001007e1afc006808300b21e9436880050062201c0148079071a002c26292d28017201c005808480630004006803101071ee43da84ab107624fa03ec71707c2004203cc001179201e46718ce519be01f4670407986ae01e40028d5e80f31e1c3d4891d124a22ec4748c8d1bbe379c6ae964d268100a635f802900f22bec57f8b0100fb0ffc1304079800a5832014cafd06ae0262008c059007e0004014801100de1c5c3918a728023017c01f801100f21984abf96a5136e11ecabf8661215a26da03cc0112afe017c01f88072902030403c829707b6198416689f90a6a1f6c45080050002035203cc0112afe017c3308807059a3aa401f80030122020a008c0792902201c017807d0472001402f8ea9007e000c0418011196d020e154840127a20adc0b6407dad4a57c203cc05f00f20ebc3e28ccb0bae297caf78c4880f3017c754803f000200147a5800f006300c43d2806706ae080a02fc70300de0034387802f0cfa00147a587110de6017a018c00102b200c4034c77d00021d7c3c38789048e357c0558c6280bf003400096a51dfa13146e1403f8be2242429487a500020a0402f96a500d219fc5ae813903e600fc1db83b3300a2a5c3e58542807f19fc5ae85f128ee00d429480590002021c1ea88f52d1a03843688723007d01a602c85f128ee00d40f1850f0502017c294807907d601a45ae817903e651ac40580c880f31f6c034c5f10e320a0202fc5291d521a04b4f40478cc61984a408711027e00dc083868a803f50340854011a3ca011a007c001003e003c3cd8282801f007c000800f0b3e5434096400f8e2e001400f800f00220ff438d80790002017c3c8828280bf30e46108bbb182a30f45d182fb0f6a054200fc16d25ba1c6c384801f0d820044047800500f21c5c02080010b8a082c25b805f1d524e5c750921b189e004cb6081412dc1017e2e2820b096e4f3c0008ecb0e421fe401185c50e7a013c14293ed24e6017c04184131e2e523c2e2873d2006079c062404f96e2055c5c4401f802200043848f270e36001403c871700821e6c00f92bb0ff2008c20e80cd01960bac99b87551e2e044407f93a124365bf403280b300be00bc96e807c8023023c38d80050e2e1c2402080010d161a0c00d93ed24e61dd43b78c5d0e3e016c02b80a1002202dc0b6842b009e01a400f81a310024b74000808280d3003c3d68068816f037406597a5272605ea008c0a10e121a2c000801b0d064fb462e80570eea1dbc02d871700820044059cea90025028638d80010e121a2c939842d011e01e4020816d06d22192029c82900a5023e38480a10d061dbc04740a1a4e251cc38496450e3e04041768e030005023e000868b0d06)))) (q (q (ReplayFast.packedGroup 6 0x38d4023408b8ca61f3a023c01f029e019402380f080c3007c09040478216011c27a80f5015606a448294f507b900a6071802901cd011e00f80010116013c030810b0e2201ec01794912916011c07b872b0cbe036c2508065005e119ca48802501560d8c04a818d20a2000c0f480d8812b524404340618116000403d805f005e013c05582fd00ca0184001825d073646f404d87bc811701ec00f8001011601840968723008d022e03d8001015600144fc805f025a01945a48095011503f6014852481f74ca402740f5803e019437d814e81db00ac8f540e1800a5d4a05ec02b01aa12fa05bc2ab095e1bc202ec31d05f60172057c46b009d025601785210712009426d8087031a025405a8817037502ae0e8806680df0384b3340558a3e0162023c0c30da203b471a87112922009401780f7008e01543e795ab076e036407a84e526062d6202ac6230c420f745b482df0325011e388948b01ee51dc00094811c6a524425088790eee1984023861d0c86191405e842d0156484c33c8054808f1c44a488001291603dc25086610caa00bc3db805f2b2a520471a8025219e1f3cad5899b00de0ed402a80b7008e1cbc110811309d20c74b6e8859014602bc3ec40f5a0e641dc2e4905681e3000402f403b8076224a020c0f70bf2193c3f487cf0a02380a012c0f100820094291807f80fe021a020c12700824f642fd80f281e303c42c540f387ba1f1407e82a3048903c63118127000a27a42fb85bf0c7605fa076c0290241035e01580d501ad03ae06480b9000d039e22d816c81cb10e40b640e3882e05b2070c5a702d9037e2d6816c81bb171c29c40db8b8e122206cc5c7034d001e2f3800681af17a400340d588f6001a068c537000d03262978006802b15a400a403f807e0322024c9f90091033e9298b7c819b494c604401f9542074400f40ab886a05b200fcaa1003d01be17e82fb00dd007e00f87170002017c02787810e36030c32b8001007e019c0558060817f3a643e740b98c4a001a01fc0bf281a02e2009c013007d032e00997c28117004c045407f802601fa064c013044d031e0098166818b004c0fc40c3802630e2060c013022900660098018817f004c05f40b980260e2a05bc01304c902ce009822c815b004c45940a98026467a051c01325c502860098960813f004c559409d80262ada04cc013150902460098ee6811f004c76e408980263a4a043c01315c102160098b628107004c5b6407d80262bca03dc013186501e60098cac80ef004c662407380263bea038c0131c0d01be0098d6880db004c51740698026373a033c01317a101960098c0680c7004c659406180262e2202fc013174501760098bba80b7004c5ad40598026305202bc01316ad014e0098ed2809f004c61e404d8e1e101c15d400f93f2003a022c4a9000d010e1ff816c807f059c1168d55025e0174333403b8b4605b201accc70d32001a018c4f102d900be02c8006805717cc00340179d52001e0158031006a00bc003816d002e302c0c492532b0e305c61284170d861b8201ac0070cea005a018c031005e05b427884f31dd500c62918006805f005c9cb8bfc80572a8400340298d8605b2003cc2b000e02a2011c4f302d9005e014802306aa005c5ed4029800a2ec200bc005002e001c615402380022e6200bc52302da47a42cf80012236494c61180171606278c6948d351542351c27b95871a86105c0a6843d0d861f8446d8b9f0c0a346c1fe87030cc21c9ca6587912d4a1a242508c531216017c0528ffe802f005c5508c28802f494c60b9587184a4b7435f816d184613dc3988017082e053446d83fd25ba1afc00b91e90b3e02b417d8ad7013e309a00bd11b1542005c7604021865e15ca00bc02100022e5400b816d00464b7435f8c0d000220fc5ca8ad307124e5c1208bf880475a945e14021ad4a1ee45e1401782c2494c96e86bf2d4a30341cb878109ee28fc12091e90b3e30245e18b7b17f2201c5738c0a8027001c000813c802304bc918400d8e62181c21e80c880171edc2e7400780421c8c010800728ee003432f872b04a208e4118940d0052002c41b80c70236141a005c0210cbe1e64014877b000e51dc0068251002e1cb494a80131c6a1cac00584890bee08e40028023046208a4a4880010e2218cc1e38385005e081c00883db01f61a5cb5a87cd08020394bce871d04fa01b4417871503aa59bc159805303f900a60039477001a094400b80210e561e64002823100020c4c0158028805f00ec5909765007d008e00088348043005c0039477001a17dc71a940d0e22002c3d280d100060ecc010802310aa141a011c007001a1e94068800b281a51dc71a94910bee094411c801700060edc1d98711004208c4b5c801300461b04064804d1971008e000867910a2486c20980d51dee19b2010d44300021f6c4be80d51141005e0039477001a094411c9491281a002c1d78d7900c600c41ed8a5105ca08fc0394013a5ea479407d400d80060f74003940d012201bc168800500020464135801315620084270800d098a03640d9401380020014003940d04d6002cb52800307ba02446fc806f076e1e940098b9f00ce25a44488b99172a2e2c5c68b690a3e1e2417f92d3169a1cac7ee4013800e5034000826b00060f740488005076e5a9400587a506ae028c0b9813312de) (q (ReplayFast.packedGroup 6 0x494c60c851d0a7e22e4436934b04b62c940028bb32eba061c3c78e110caa0bf4418822100361e44ac380bb26521c0ca658c2d28da12840718ffe8037001c2918c2f000e00842918005004a5a945e482fd0f72303496e86bf0f022ecc9298c190a3a0064ac38c2c80331e3432b80e311d9005e00f9397004e143c003801d07ba4e5c094802723ca007c00292530242004c0118caf000e47a43d592530002008409a81750032006c93986dd0cfa037400b4019800a49dc0d6827f05420a5c3e281c10032025c80090231fe64c1481340278a46001a00ec007005a007c9cb80352922143c1ee82e50aca0f6416081ad004a00841e39253003a029c07981c3038a05ec9c9802709d204840098033005e0c6c025906520a63d8c0e992ea805f3e54072910e804f486c20983ef07da4d5c1e7401d800e00b49cb803507ba000401091e9003a5a940178299004e104cb7087ab01c1009e0138034805f4eac01a402d800e0f7401a82e507b247a40bc92f523c600bc0e78eab06f200b201ac3d907ba0b0400f926f003e0f641ee8035006e4e5c0028021003a104cb52800700021e44ba94037800e02ecac383dd003e0dba00ec007003a0f64929814102f6243c1d483ce806b0b0478c4033a0da0c6c885402fa5ea5662012c0070002148c5cd802f172600c40198021172a00945cb91e90b3e2a84ac3812100522e72019c02f000200849da402fa72e00440308007004a148cb528001173600bc076803300a200d45828c1b19d206340374035800e00948f4852300022e6c076859f001a2e5a019c007005e0094000802115fe349c5508e351a6247ac5cd802b00a201bcb5297ca805f00bc0108001172900be00096a502b200cc0178b6e8067001c29180011736007c0288120805f1dfc00392dd0d7e5a9400f800102421bf429287b917190096929800680474b740034021a236001a00ccfa31f3e3dcc9828f7c802701440118bfe8023561c003400f90d619b2005c0071542143a004d1e9000f001c5588046800f03c40558007001200cc08580250195002602380330f02003c1c487b9125621b408580110016026c8db80a30082181403583190006118403e839b0011002e3c0800f071200cc3dc8917103e24ac4369235000e042c1e38c0d013e021428f90c1036a063430d800b0ba6075c15c89db09aa03a2008c3890f02003c3dc80f7008e24ac4368007005e00ac0458c0d0076023a003c0330f02003c1c487b90f8221841b183150216011c00380110e26004c00c862f0c5a2da402e8221055a0a9c05286e4802700cc3c0800f000e1814023801101da028c18c8086802303dc0238781001e0e243dc8917118224ac43680110056022c00980a1008e0bf43c0808100120354027401380660c5403c80c7291a018a008c0070c0a042c3dc87810066003c1c4892b10da48d402a85cd0632118403e92d100130bf43c0934b0102096c07d400781ee011c3dc87810066003c1c48009125621b417e87cf07365cbc0088007031a01f4040804f0e46030c02880fc800f1ee43c08033001e0e24495886d2e5e061c9a5863306c60c5401580d7000e013c00980b30a3600f448d864a80231f3c1cd972f008e03b40c680868013007c004809303a200fa004c10b2d4a00cc0418071012a01cc0238053021600240ef801101da06340db92d12e5d0046038800903be0bf401980c501ee020c04a8073008e014c0078077006a013c12e8011291a0244010818d036e11aa010c02b017203ac06480bf0f9e0ddc32a9614802300d40278053008e025403880330106002407b807703be0bf445c886d118a00443de802b0736022c00287cf01223b1c03486050a3a008201ac04700a6025403880330106002407b80c50e1e01dc0ef86610e461284061803511720044022802b01223b1c069807a806b002401980c5010601c404a8073008e014c007948d0122331c0224033a72e011a008c86d0a3e063405a80ae801f007c0a780650c66004439e86f301521bd4027806d009200d4330959f0e6200cc01b8723001d00ce008859f0dea013c330827500661c8c9cd400f8066003a024c01100ca1bec06f8088802303d4379801100561f12008c6f5009e01b4024806701521bd4027806d009a017c032801110e2015c0c681b700b1015e45e885d01521bd4027806d009a017c8e687bf00ae0264aa5401181521bd4027806d009a017c8e6801100ae028430d40118dea013c330806d2b3e1bcc0548065006a02b403a847900fe0234651804d00be473428f8ead0c0a016c05a801080b7016c29980f70e46058cbdf40ad8de602a437a804f00da013402f82fd0cc21efc378825b06da02861cd8002813b03dc3e7408d80fe1bcc05486f5009e01b4026805f239a019433087bf08c21bc412d808d10ea217ca00818d0b92015c54f809987fa02b4110805c811b1bcc37a804f0cc21184378825b00fe02a4036804d00be0194474863d0b925004438885d0e6202a437a804f00da013402f91cd0f7e01741108723116901fe028806480bb001403f805c80f71714071906e80534a4444b802880cb019471a807a80cb1bec032406d8e620302026c2370cc2567c0268ede806b198411a823104da02da00cc09b008e007c04680a10032027404c806d025e00d204dc9bd008d022e05c808b01d5011605c8044812b) (ReplayFast.packedGroup 5 0xcc5c983551755005e00b8034806f00dc00c4025800a00945b7835516e100de000802e8027004c2878018805f04840288040803b007401b402d805e00b41c98ac6805f0e3c1cb802e802b005412f4043802a03ba020c01501f100fe00a80b0807b00541b240078b86001a01dc5bd000d00e63d58006806f00545ec4035802a2f5a019c01517a900be00a8acc805b00545c74029802a2f82012c01516e900862e080068033007c0908007000200949298019003b001408f4019800e561c003802500024b7488d925323d2167c01686bf000a532c41f801700322ed45c580e3005200341c78f3b07fa010c00e8bab00422eda00cc0070002009488d80170a3a20fc002973b23d2494ca6592dd0b3e00b435f8355173a038c014800d1e7644941fe804306562e4c00c8021173d00b600a80070a4603e2012c007002a000400485c300c203e4003801525ba1afc00485bd0022532c2e08bd717b2147400088430b3e00145ef8b8f174e038c014800d05f63cec1fe804300322f545f080218e1e02f200dc01500022f5c00bc005042a2eb200ac061000e0094017839700364b7435f96a52b0e01440198035002a266c01b801700421bec0164021800e00848f4859f17862f2c5e0925301da00345e2403787b20edc01c4035800e00cc00d8051004a00bc1cb92dd0d7e5a9401b8017006a00b200bc007005e0084b528791002e009400087b517862f3409787030cc212847884037800e00cc00d80512b0e0094017839725ba1afc01096a50a461e4400f80170002143c38781f5006e00b43db87b517862f2c5e6812f0cc201142508bc501c63c3a01bc0332d4a00d637e8b728067001c00d8051004a00bc1cb92dd0d7e1ee401686fd006600d40678006806b001c01992dd0d7e006c012802f072e01443dc802d2b0e5a9400a899b07b20e6c1db83dd16d200d43938a42806b001c017801b00420094076818d0c3606dc0664033800e4b7435f801b004a00bc1cb80510f7200b437e86fb0dea561cb5291e90b3e2b9c0198b83002a03b44cd81f11d4d00ce003801b005e014496e86bf004a0e5c3dc802d0dfa1bd437982fd0066001c01291e90b3e00845bd8b85106200a433095de8067001c8f4859f003600bc0288ae725ba1afc01283970f7200b437d803301da00845fc4033800e009417e805123d2167c418800d0052088407683fd0176290a017c00700364b7435f80212d4a005c01291e90b3e0184028819515a62b2c3dc9253005a2b54ac386fb0dfa2b6c5688ac5001a03b2016c0250f02149200ec6f50a49006e003802500060e6c29180212d4a2f24606801715b204bc8f4859f0002))) (q (ReplayFast.packedGroup 3 0x2e001800902ee004400580030012167c00080210076001c0ba8041003a005c017801502420064006800f01a2047407b934d0045002e001800900161984abf8175007200ecb198003245a0f3c04e400b8016000c00480210076001ca4f800102421bd45218c2f182230740148b9f1d020144ad78adc8017000401286fd0241000e00980270002002c00f802f003221ac07b8003043200f401f91e68017000402080330062002c00c40138012008400f8121004e004c387801b0012167c0008041005e00ec00c801d01ee008c00886bf002a0034015888f02f6049c250948d0cc222fc45d87dd11c65cb402186408067) (q (ReplayFast.packedGroup 1 0xc003802100160004276886b0a1e5d840b8811d0ef61984090883f272e006c01687390a4a24143da8477117630bc60e95b115b900360048007006d) (ReplayFast.packedGroup 0 0xa007c004803b001a002401180390d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40166 : (runProg 6 (evenMask 217) (s40166,get4 s40166 0) p40166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [30, 34] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h80 h84 h94 h100 h114 h119 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z6927,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1730,(R (R Z5143 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u126 Z2394 126),Z5578,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z194,Z3613,(R Z7194 u80 80),Z194⟩,⟨Z1077,Z4580,Z1077,Z1077⟩,⟨Z1911,Z5239,Z1911,Z1911⟩,⟨(R u114 Z2605 114),(R Z5689 u100 100),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z366 71),Z3823,(R Z7484 u80 80),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z4943,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2058,Z5349,Z2058,Z2058⟩,⟨(R u126 Z2800 126),Z6029,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4146 u20 20) u84 84),Z7838,(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5066 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2224,(R Z5445 u100 100),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6780 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3458,Z6956,(R u65 Z23 65)⟩,⟨Z864,Z4387,Z864,Z864⟩,⟨Z1791,(R (R Z5163 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u127 Z2435 127),Z5603,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z287,Z3663,Z7273,Z287⟩,⟨Z1115,Z4636,Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z5264,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u119 Z2640 119),Z5734,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,Z7607,(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4967 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z5369,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z6331 u80 80),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z644,(R (R Z4179 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1575 u63 63),(R (R Z5085 u20 20) u84 84),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2243,Z5466,Z2243,Z2243⟩,⟨(R u121 Z3059 121),Z6815,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,Z7032,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4452,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1826,Z5193,Z1826,Z1826⟩,⟨(R (R Z2480 u46 46) u64 64),Z5625,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3713,Z7337,(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z4716,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1972,Z5307,Z1972,Z1972⟩,⟨Z2671,Z5765,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4051 u20 20) u84 84),Z7700,(R u76 Z477 76)⟩,⟨Z1384,(R Z4991 u100 100),Z1384,Z1384⟩,⟨(R Z2161 u46 46),Z5390,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2904 u64 64),Z6659,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z685,Z4239,Z685,Z685⟩,⟨(R u127 Z1597 127),(R (R Z5104 u20 20) u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u76 Z2284 76),Z5490,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6869,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3570,(R Z7074 u80 80),Z87⟩,⟨Z1041,(R Z4500 u100 100),Z1041,Z1041⟩,⟨Z1871,Z5212,Z1871,Z1871⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z5659 u100 100),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3758,(R Z7430 u80 80),(R u71 Z332 71)⟩,⟨Z1212,(R (R Z4919 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u71 Z2016 71),Z5329,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2744,Z5809,Z2744,Z2744⟩⟩,⟨⟨(R u76 Z522 76),Z4116,Z7799,(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5039,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2194,Z5423,Z2194,Z2194⟩,⟨(R u57 Z2940 57),(R Z6733 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4283,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5123 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,(R Z5528 u100 100),Z2336,Z2336⟩,⟨Z3351,Z6896,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3430,(R Z6934 u80 80),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4352,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1746 114),(R (R Z5148 u20 20) u84 84),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2406,(R Z5587 u100 100),Z2406,Z2406⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3633,Z7206,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z4591,Z1082,Z1082⟩,⟨Z1921,Z5244,Z1921,Z1921⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5702 u100 100),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z387,Z3829,Z7518,Z387⟩,⟨(R u121 Z1274 121),Z4949,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R Z5354 u100 100),Z2071,Z2071⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6083,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z602,(R (R Z4154 u20 20) u84 84),Z602,Z602⟩,⟨(R u62 Z1507 62),(R (R Z5071 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2230,(R Z5451 u100 100),Z2230,Z2230⟩,⟨(R u57 Z3022 57),(R Z6788 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,Z6978,(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u50 50),Z4410,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1813 u100 100),(R (R Z5169 u20 20) u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2441 127),Z5608,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z291,Z3675,(R Z7294 u80 80),Z291⟩,⟨(R Z1126 u94 94),Z4640,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1954,Z5273,Z1954,Z1954⟩,⟨(R u119 Z2646 119),Z5744,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z447,Z3868,Z7628,Z447⟩,⟨Z1341,Z4976,Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5374,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6449,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z650,(R (R Z4184 u20 20) u84 84),Z650,Z650⟩,⟨Z1580,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1580,Z1580⟩,⟨Z2248,Z5471,Z2248,Z2248⟩,⟨(R Z3092 u64 64),Z6834,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7056,(R u1 Z44 1)⟩,⟨Z943,Z4458,Z943,Z943⟩,⟨Z1830,Z5197,Z1830,Z1830⟩,⟨Z2491,Z5630,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z319 71),Z3719,Z7364,(R u71 Z319 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z4906 u20 20) u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1976,Z5314,Z1976,Z1976⟩,⟨(R (R Z2689 u20 20) u50 50),Z5772,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u76 Z481 76),Z4062,Z7708,(R u76 Z481 76)⟩,⟨(R Z1388 u92 92),(R Z4999 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2167,Z5395,Z2167,Z2167⟩,⟨(R u119 Z2910 119),Z6691,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4248,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u28 Z1611 28),(R (R Z5108 u20 20) u84 84),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2310,Z5501,Z2310,Z2310⟩,⟨(R u127 (R u119 Z3255 119) 127),Z6879,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3585,Z7123,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z4539,Z1051,Z1051⟩,⟨Z1885,Z5218,Z1885,Z1885⟩,⟨(R u121 Z2547 121),(R Z5665 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3762,(R Z7440 u80 80),(R u7 Z336 7)⟩,⟨Z1224,Z4924,Z1224,Z1224⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5335,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2757 119),Z5819,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4128 u20 20) u84 84),Z7808,(R u76 Z529 76)⟩,⟨Z1461,Z5051,Z1461,Z1461⟩,⟨Z2204,Z5429,Z2204,Z2204⟩,⟨(R u57 Z2946 57),Z6750,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4304,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),Z5539,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R Z6941 u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4360,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1758 114),(R (R Z5153 u20 20) u84 84),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2426 u63 63),(R Z5591 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3647,Z7225,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1100,Z4607,Z1100,Z1100⟩,⟨Z1925,(R Z5249 u100 100),Z1925,Z1925⟩,⟨Z2617,Z5714,Z2617,Z2617⟩⟩,⟨⟨(R u1 Z401 1),Z3837,Z7548,(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z4954 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u100 100),(R Z5359 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6151,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z621,(R (R Z4162 u20 20) u84 84),Z621,Z621⟩,⟨(R u62 Z1515 62),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2235,Z5456,Z2235,Z2235⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6799,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7009,(R u65 Z31 65)⟩,⟨(R u114 Z897 114),(R Z4422 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1817,(R (R Z5175 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2449,Z5614,Z2449,Z2449⟩⟩,⟨⟨Z295,Z3690,(R Z7300 u80 80),Z295⟩,⟨(R u7 Z1132 7),Z4664,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z5282,Z1959,Z1959⟩,⟨(R u119 Z2652 119),Z5750,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z460,Z3876,Z7663,Z460⟩,⟨(R u28 Z1349 28),Z4981,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2123 121),Z5379,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6515,Z2878,Z2878⟩⟩,⟨⟨Z654,Z4202,Z654,Z654⟩,⟨Z1585,(R (R Z5094 u20 20) u84 84),Z1585,Z1585⟩,⟨Z2256,Z5477,Z2256,Z2256⟩,⟨(R (R Z3121 u92 92) u122 122),Z6859,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7062,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z4472 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z5201,Z1834,Z1834⟩,⟨(R (R Z2505 u80 80) u128 128),Z5636,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z3737,Z7388,(R u71 Z324 71)⟩,⟨Z1182,(R (R Z4910 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5318,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5784,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z486,Z4084,Z7719,Z486⟩,⟨(R Z1392 u92 92),Z5016,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2177,Z5410,Z2177,Z2177⟩,⟨Z2920,Z6715,Z2920,Z2920⟩⟩,⟨⟨Z705,Z4264,Z705,Z705⟩,⟨(R u28 Z1623 28),(R (R Z5113 u20 20) u84 84),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2319 u46 46),(R Z5509 u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,Z7158,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,Z4548,Z1064,Z1064⟩,⟨Z1898,Z5224,Z1898,Z1898⟩,⟨(R u114 Z2589 114),(R Z5672 u100 100),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z340 7),Z3789,(R Z7461 u80 80),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),Z4934,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2041,(R Z5340 u100 100),Z2041,Z2041⟩,⟨(R Z2770 u125 125),Z5830,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z545,(R (R Z4134 u20 20) u84 84),Z7818,Z545⟩,⟨Z1471,(R (R Z5058 u20 20) u84 84),Z1471,Z1471⟩,⟨Z2210,Z5434,Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z6757,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4314,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),Z5548,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z6947,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4372,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R (R Z5158 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u127 Z2430 127),(R Z5596 u100 100),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z269,Z3654,Z7259,Z269⟩,⟨Z1106,Z4615,Z1106,Z1106⟩,⟨Z1934,(R Z5256 u100 100),Z1934,Z1934⟩,⟨Z2633,Z5723,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z422 65),Z3854,Z7598,(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),Z4962,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2082 u100 100),Z5364,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u119 Z2854 119),Z6247,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z631,(R (R Z4172 u20 20) u84 84),Z631,Z631⟩,⟨(R u62 Z1520 62),(R (R Z5080 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2239,Z5461,Z2239,Z2239⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6806,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z7017,Z35⟩,⟨(R u114 Z909 114),Z4438,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1822,(R (R Z5185 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2463,Z5620,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z305 7),Z3707,(R Z7304 u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z4698,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1965,Z5290,Z1965,Z1965⟩,⟨(R u119 Z2658 119),Z5758,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u76 Z470 76),Z3881,Z7674,(R u76 Z470 76)⟩,⟨Z1367,Z4986,Z1367,Z1367⟩,⟨Z2131,Z5385,Z2131,Z2131⟩,⟨(R (R Z2899 u55 55) u64 64),Z6587,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4211,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1591,(R (R Z5099 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u76 Z2272 76),Z5483,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6864,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R Z7068 u80 80),(R u65 Z68 65)⟩,⟨Z969,(R Z4484 u100 100),Z969,Z969⟩,⟨Z1838,Z5208,Z1838,Z1838⟩,⟨(R u57 Z2521 57),Z5648,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3750,(R Z7414 u80 80),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R (R Z4914 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),Z5323,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2738,Z5794,Z2738,Z2738⟩⟩,⟨⟨(R Z515 u12 12),Z4106,Z7728,(R Z515 u12 12)⟩,⟨(R u28 Z1401 28),Z5026,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2186 u122 122),Z5418,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2935 57),Z6724,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5118 u20 20) u84 84),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2326,Z5517,Z2326,Z2326⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3606,(R Z7173 u80 80),(R Z164 u20 20)⟩,⟨Z1073,Z4558,Z1073,Z1073⟩,⟨Z1903,(R Z5235 u100 100),Z1903,Z1903⟩,⟨(R u114 Z2596 114),(R Z5678 u100 100),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z344 7),Z3803,(R Z7469 u80 80),(R u7 Z344 7)⟩,⟨Z1235,Z4939,Z1235,Z1235⟩,⟨Z2052,Z5344,Z2052,Z2052⟩,⟨(R u62 Z2781 62),Z5848,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4139 u20 20) u84 84),Z7825,(R u76 Z587 76)⟩,⟨Z1487,(R (R Z5062 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2219,Z5439,Z2219,Z2219⟩,⟨(R u121 Z2963 121),Z6766,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4324 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z5138 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z5562,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,Z6928,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4340,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u50 50),(R (R Z5144 u20 20) u84 84),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2396,Z5581,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3615,(R Z7195 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1078,Z4583,Z1078,Z1078⟩,⟨Z1914,Z5240,Z1914,Z1914⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5690 u100 100),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3826,Z7492,(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z4944,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z5350,Z2059,Z2059⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6031,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z4150 u20 20) u84 84),Z7843,(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5068 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2225,(R Z5446 u100 100),Z2225,Z2225⟩,⟨Z3018,(R Z6782 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3469,Z6966,(R u65 Z24 65)⟩,⟨(R Z885 u20 20),Z4391,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,(R (R Z5165 u20 20) u84 84),Z1803,Z1803⟩,⟨(R u127 Z2437 127),Z5604,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z288,Z3670,Z7285,Z288⟩,⟨Z1118,Z4637,Z1118,Z1118⟩,⟨(R Z1950 u46 46),Z5265,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2642,Z5735,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z431 65),Z3862,Z7612,(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4969,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u57 Z2100 57),Z5370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6383,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z646,(R (R Z4180 u20 20) u84 84),Z646,Z646⟩,⟨(R Z1576 u63 63),(R (R Z5086 u20 20) u84 84),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2244,Z5468,Z2244,Z2244⟩,⟨(R u121 Z3060 121),Z6824,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7037,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4454,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,Z5194,Z1827,Z1827⟩,⟨Z2481,Z5627,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z316 7),Z3715,Z7338,(R u7 Z316 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z4724,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1973,Z5308,Z1973,Z1973⟩,⟨Z2672,Z5766,Z2672,Z2672⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4052 u20 20) u84 84),Z7701,(R u76 Z478 76)⟩,⟨Z1385,(R Z4992 u100 100),Z1385,Z1385⟩,⟨(R Z2162 u46 46),Z5392,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u119 Z2905 119),Z6673,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z687,Z4240,Z687,Z687⟩,⟨(R u127 Z1598 127),(R (R Z5105 u20 20) u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u76 Z2287 76),Z5491,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),Z6874,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3575,(R Z7075 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z4504 u100 100),Z1044,Z1044⟩,⟨Z1874,Z5213,Z1874,Z1874⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5661 u100 100),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3759,(R Z7436 u80 80),(R u71 Z333 71)⟩,⟨Z1217,Z4921,Z1217,Z1217⟩,⟨(R u71 Z2018 71),Z5330,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2748 119),Z5811,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4124 u20 20) u84 84),Z7800,(R u76 Z523 76)⟩,⟨Z1447,Z5040,Z1447,Z1447⟩,⟨Z2196,Z5424,Z2196,Z2196⟩,⟨(R u57 Z2941 57),Z6743,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4284,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z5124 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,(R Z5529 u100 100),Z2339,Z2339⟩,⟨Z3352,Z6897,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R Z6937 u80 80),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z4354,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u114 Z1755 114),(R (R Z5149 u20 20) u84 84),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2408,(R Z5588 u100 100),Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3642,Z7220,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z4595,Z1088,Z1088⟩,⟨Z1922,Z5245,Z1922,Z1922⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z5703 u100 100),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7541,(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z4950,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,(R Z5355 u100 100),Z2072,Z2072⟩,⟨(R u126 Z2812 126),Z6087,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z605,(R (R Z4156 u20 20) u84 84),Z605,Z605⟩,⟨(R u62 Z1509 62),(R (R Z5073 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2232,(R Z5452 u100 100),Z2232,Z2232⟩,⟨(R u57 Z3032 57),(R Z6790 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z6985,(R u65 Z28 65)⟩,⟨(R Z889 u50 50),Z4412,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R Z1814 u100 100),(R (R Z5170 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2443 127),Z5610,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z292,Z3677,(R Z7295 u80 80),Z292⟩,⟨(R Z1127 u94 94),Z4643,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1955,Z5274,Z1955,Z1955⟩,⟨Z2647,Z5745,Z2647,Z2647⟩⟩,⟨⟨Z450,Z3873,Z7639,Z450⟩,⟨(R u28 Z1343 28),Z4977,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u121 Z2117 121),Z5375,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6507,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z651,Z4195,Z651,Z651⟩,⟨Z1581,(R (R Z5091 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2250,Z5473,Z2250,Z2250⟩,⟨Z3105,Z6856,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,Z7059,(R u1 Z45 1)⟩,⟨Z954,Z4460,Z954,Z954⟩,⟨Z1831,Z5198,Z1831,Z1831⟩,⟨(R Z2501 u128 128),Z5633,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3722,Z7379,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z4907 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z5315 u100 100),Z1977,Z1977⟩,⟨(R u114 Z2693 114),Z5780,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u76 Z482 76),Z4064,Z7712,(R u76 Z482 76)⟩,⟨(R Z1389 u92 92),(R Z5000 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2171,Z5399,Z2171,Z2171⟩,⟨(R u119 Z2911 119),Z6695,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4254,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u28 Z1612 28),(R (R Z5110 u20 20) u84 84),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2313,Z5503,Z2313,Z2313⟩,⟨(R u127 Z3256 127),Z6884,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3586,Z7146,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z4540,Z1054,Z1054⟩,⟨Z1893,Z5219,Z1893,Z1893⟩,⟨(R u121 Z2548 121),(R Z5668 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3763,(R Z7441 u80 80),(R u7 Z337 7)⟩,⟨Z1228,(R Z4925 u100 100),Z1228,Z1228⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5336,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2758 119),Z5820,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z531,(R (R Z4130 u20 20) u84 84),Z7809,Z531⟩,⟨Z1464,Z5052,Z1464,Z1464⟩,⟨Z2206,(R Z5431 u100 100),Z2206,Z2206⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4306,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),Z5540,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,(R Z6902 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,(R Z6942 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4362,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),(R (R Z5154 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2427 u63 63),(R Z5593 u100 100),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z247,Z3649,Z7239,Z247⟩,⟨Z1101,Z4610,Z1101,Z1101⟩,⟨Z1928,(R Z5251 u100 100),Z1928,Z1928⟩,⟨Z2621,Z5715,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z415 65),Z3839,Z7557,(R u65 Z415 65)⟩,⟨Z1282,Z4955,Z1282,Z1282⟩,⟨(R Z2079 u100 100),(R Z5360 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z2818 126),Z6155,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z625,(R (R Z4164 u20 20) u84 84),Z625,Z625⟩,⟨(R u62 Z1516 62),(R (R Z5077 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2236,Z5457,Z2236,Z2236⟩,⟨(R u121 Z3046 121),Z6800,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7011,(R u65 Z32 65)⟩,⟨(R u114 Z899 114),Z4428,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1819,(R (R Z5176 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2454,Z5615,Z2454,Z2454⟩⟩,⟨⟨Z296,Z3691,(R Z7301 u80 80),Z296⟩,⟨(R u7 Z1135 7),Z4665,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z5283,Z1961,Z1961⟩,⟨Z2655,Z5753,Z2655,Z2655⟩⟩,⟨⟨(R Z462 u12 12),Z3877,Z7667,(R Z462 u12 12)⟩,⟨Z1352,Z4982,Z1352,Z1352⟩,⟨(R u121 Z2125 121),Z5380,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2890,Z6519,Z2890,Z2890⟩⟩,⟨⟨Z657,Z4203,Z657,Z657⟩,⟨(R u127 Z1586 127),(R (R Z5095 u20 20) u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2259,Z5478,Z2259,Z2259⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6860,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,Z7063,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z4476 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,Z5204,Z1835,Z1835⟩,⟨(R (R Z2506 u80 80) u128 128),Z5643,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3738,Z7392,(R u71 Z325 71)⟩,⟨Z1184,(R (R Z4911 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z5319,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2719,Z5786,Z2719,Z2719⟩⟩,⟨⟨Z491,Z4091,Z7723,Z491⟩,⟨Z1393,Z5017,Z1393,Z1393⟩,⟨Z2180,Z5412,Z2180,Z2180⟩,⟨Z2923,(R Z6716 u80 80),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z707 7),(R Z4267 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1630 u64 64),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2320 u46 46),Z5511,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3594,Z7161,Z141⟩,⟨Z1067,Z4554,Z1067,Z1067⟩,⟨Z1899,Z5231,Z1899,Z1899⟩,⟨(R u114 Z2590 114),(R Z5673 u100 100),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z341 7),Z3791,(R Z7463 u80 80),(R u7 Z341 7)⟩,⟨Z1232,Z4935,Z1232,Z1232⟩,⟨Z2042,Z5341,Z2042,Z2042⟩,⟨Z2772,Z5832,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4136 u20 20) u84 84),Z7820,(R u76 Z574 76)⟩,⟨Z1472,(R (R Z5059 u20 20) u84 84),Z1472,Z1472⟩,⟨Z2212,Z5435,Z2212,Z2212⟩,⟨(R u121 Z2957 121),Z6759,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4318,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),Z5549,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,Z6912,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z6951,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4375 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R (R Z5160 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2431,Z5598,Z2431,Z2431⟩⟩,⟨⟨Z270,Z3656,Z7261,Z270⟩,⟨Z1108,Z4616,Z1108,Z1108⟩,⟨Z1937,Z5258,Z1937,Z1937⟩,⟨(R Z2634 u55 55),Z5728,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,Z7599,(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),Z4963,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2083,Z5365,Z2083,Z2083⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6275,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z632,(R (R Z4176 u20 20) u84 84),Z632,Z632⟩,⟨Z1553,(R (R Z5081 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2240,Z5462,Z2240,Z2240⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6810,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7023,(R u1 Z36 1)⟩,⟨(R u114 Z910 114),Z4440,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1823,(R (R Z5187 u20 20) u84 84),Z1823,Z1823⟩,⟨Z2472,Z5621,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z306 7),Z3708,Z7321,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z4700,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,Z5294,Z1966,Z1966⟩,⟨Z2659,Z5759,Z2659,Z2659⟩⟩,⟨⟨Z472,Z3910,Z7678,Z472⟩,⟨Z1378,Z4987,Z1378,Z1378⟩,⟨Z2136,Z5386,Z2136,Z2136⟩,⟨(R (R Z2900 u55 55) u64 64),Z6635,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4223,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u127 Z1592 127),(R (R Z5100 u20 20) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u76 Z2275 76),Z5484,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3181 62),Z6865,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R Z7069 u80 80),(R u65 Z69 65)⟩,⟨Z1023,(R Z4487 u100 100),Z1023,Z1023⟩,⟨Z1839,Z5209,Z1839,Z1839⟩,⟨(R u57 Z2522 57),Z5650,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3754,(R Z7415 u80 80),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R (R Z4916 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),Z5324,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2740 u55 55),Z5799,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R Z517 u12 12),Z4107,Z7776,(R Z517 u12 12)⟩,⟨(R u28 Z1407 28),Z5027,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2187 u122 122),Z5420,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2936 57),Z6725,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4276,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5119 u20 20) u84 84),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2330,Z5518,Z2330,Z2330⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3609,Z7177,(R (R Z165 u12 12) u20 20)⟩,⟨Z1074,Z4559,Z1074,Z1074⟩,⟨Z1905,Z5236,Z1905,Z1905⟩,⟨(R u114 Z2598 114),(R Z5683 u100 100),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z361 71),Z3805,(R Z7472 u80 80),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z4940 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z5345,Z2053,Z2053⟩,⟨(R u62 Z2786 62),Z5850,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z4140 u20 20) u84 84),Z7827,(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1490,(R (R Z5063 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2220,Z5440,Z2220,Z2220⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6772,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z780 u12 12),Z4328,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R (R Z5139 u20 20) u84 84),Z1706,Z1706⟩,⟨(R u126 Z2390 126),Z5563,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6923,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R Z6932 u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z4344,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1743,(R (R Z5145 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2401,Z5582,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3619,(R Z7199 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4584,Z1079,Z1079⟩,⟨Z1919,Z5242,Z1919,Z1919⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z5691 u100 100),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z3827,Z7508,(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z4947,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2064,(R Z5352 u100 100),Z2064,Z2064⟩,⟨(R u126 Z2806 126),Z6039,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z4151 u20 20) u84 84),Z7844,(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1499 u125 125),(R (R Z5069 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2226,(R Z5447 u100 100),Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R Z6785 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,Z6976,(R u65 Z25 65)⟩,⟨(R (R Z886 u20 20) u50 50),Z4407,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1805,(R (R Z5167 u20 20) u84 84),Z1805,Z1805⟩,⟨(R u127 Z2439 127),Z5605,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z289,Z3672,Z7288,Z289⟩,⟨(R Z1123 u94 94),Z4638,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z5266,Z1951,Z1951⟩,⟨(R u119 Z2644 119),Z5736,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨Z436,Z3863,Z7613,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),Z4972,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2102 57),Z5371,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u119 Z2863 119),Z6387,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z647,(R (R Z4182 u20 20) u84 84),Z647,Z647⟩,⟨(R Z1578 u63 63),(R (R Z5088 u20 20) u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2245,Z5469,Z2245,Z2245⟩,⟨Z3071,Z6831,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z7054,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z4455,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1828,Z5195,Z1828,Z1828⟩,⟨Z2482,Z5628,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z317 7),Z3716,Z7339,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z4904 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1974,Z5310,Z1974,Z1974⟩,⟨Z2674,Z5769,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z479 76),Z4055,Z7705,(R u76 Z479 76)⟩,⟨Z1386,(R Z4995 u100 100),Z1386,Z1386⟩,⟨Z2164,Z5393,Z2164,Z2164⟩,⟨(R u119 Z2907 119),Z6675,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨Z696,Z4244,Z696,Z696⟩,⟨Z1600,(R (R Z5106 u20 20) u84 84),Z1600,Z1600⟩,⟨(R Z2289 u100 100),Z5492,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6875,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3581,(R Z7077 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z4508 u100 100),Z1046,Z1046⟩,⟨Z1877,Z5214,Z1877,Z1877⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5663 u100 100),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z334,Z3760,(R Z7437 u80 80),Z334⟩,⟨Z1222,Z4922,Z1222,Z1222⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5331,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2749 119),Z5812,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4126 u20 20) u84 84),Z7801,(R u76 Z525 76)⟩,⟨Z1455,Z5048,Z1455,Z1455⟩,⟨Z2198,Z5427,Z2198,Z2198⟩,⟨(R u57 Z2943 57),Z6748,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4288,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5125 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u125 125),(R Z5530 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z6898,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,(R Z6938 u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4356,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R (R Z5150 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2423,(R Z5589 u100 100),Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3644,Z7221,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,Z4596,Z1089,Z1089⟩,⟨Z1923,(R Z5247 u100 100),Z1923,Z1923⟩,⟨Z2613,(R Z5705 u100 100),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3831,Z7546,(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z4952,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2076,(R Z5356 u100 100),Z2076,Z2076⟩,⟨(R u126 Z2813 126),Z6095,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z609,(R (R Z4158 u20 20) u84 84),Z609,Z609⟩,⟨(R u62 Z1510 62),(R (R Z5074 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2233,Z5454,Z2233,Z2233⟩,⟨(R u57 Z3033 57),(R Z6791 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z6987,(R u65 Z29 65)⟩,⟨(R (R Z890 u20 20) u50 50),Z4415,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1815 u100 100),(R (R Z5173 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2444 127),Z5612,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z293,Z3679,(R Z7298 u80 80),Z293⟩,⟨(R Z1128 u94 94),Z4644,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,Z5275,Z1956,Z1956⟩,⟨Z2649,Z5747,Z2649,Z2649⟩⟩,⟨⟨Z458,Z3874,Z7656,Z458⟩,⟨(R u28 Z1346 28),(R Z4979 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2119 121),Z5377,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6509,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z652,Z4196,Z652,Z652⟩,⟨Z1582,(R (R Z5092 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2253,Z5474,Z2253,Z2253⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6857,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z7060,(R u65 Z62 65)⟩,⟨Z958,Z4462,Z958,Z958⟩,⟨Z1832,Z5199,Z1832,Z1832⟩,⟨(R (R Z2503 u80 80) u128 128),Z5634,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3733,Z7383,(R u71 Z321 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z4908 u20 20) u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u7 Z1981 7),Z5316,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u114 Z2694 114),Z5781,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z483,Z4072,Z7713,Z483⟩,⟨(R Z1390 u92 92),Z5009,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2173,Z5400,Z2173,Z2173⟩,⟨(R u119 Z2914 119),Z6713,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z703 u94 94),Z4256,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1614,(R (R Z5111 u20 20) u84 84),Z1614,Z1614⟩,⟨(R Z2316 u46 46),Z5504,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6885,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,Z7147,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z4542,Z1056,Z1056⟩,⟨Z1894,Z5222,Z1894,Z1894⟩,⟨(R u121 Z2550 121),(R Z5669 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3773,(R Z7456 u80 80),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z4926,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2030,Z5337,Z2030,Z2030⟩,⟨(R u119 Z2761 119),Z5821,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z535,(R (R Z4131 u20 20) u84 84),Z7810,Z535⟩,⟨Z1469,Z5054,Z1469,Z1469⟩,⟨Z2207,Z5432,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6752,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4307,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),Z5546,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z6903,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R Z6943 u80 80),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4364,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5155 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2428,(R Z5594 u100 100),Z2428,Z2428⟩⟩,⟨⟨Z267,Z3651,Z7244,Z267⟩,⟨Z1102,Z4612,Z1102,Z1102⟩,⟨Z1930,(R Z5254 u100 100),Z1930,Z1930⟩,⟨Z2623,Z5717,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z3840,Z7579,(R u65 Z418 65)⟩,⟨Z1288,Z4958,Z1288,Z1288⟩,⟨Z2080,(R Z5361 u100 100),Z2080,Z2080⟩,⟨(R u119 Z2852 119),Z6219,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z628,(R (R Z4170 u20 20) u84 84),Z628,Z628⟩,⟨(R u62 Z1518 62),(R (R Z5078 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2237,Z5459,Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z6801,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3500,Z7012,(R u65 Z33 65)⟩,⟨Z907,Z4432,Z907,Z907⟩,⟨Z1820,(R (R Z5183 u20 20) u84 84),Z1820,Z1820⟩,⟨Z2459,Z5617,Z2459,Z2459⟩⟩,⟨⟨Z297,Z3694,(R Z7302 u80 80),Z297⟩,⟨(R u7 Z1137 7),Z4667,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1962,Z5288,Z1962,Z1962⟩,⟨(R u119 Z2656 119),Z5754,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u76 Z467 76),Z3878,Z7668,(R u76 Z467 76)⟩,⟨Z1358,Z4983,Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2894,Z6527,Z2894,Z2894⟩⟩,⟨⟨Z663,Z4204,Z663,Z663⟩,⟨(R u127 Z1588 127),(R (R Z5097 u20 20) u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2269,Z5479,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6861,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7064,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4478 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5205,Z1836,Z1836⟩,⟨Z2507,Z5644,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z326 71),Z3739,Z7393,(R u71 Z326 71)⟩,⟨Z1196,(R (R Z4912 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z5320,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2725,Z5789,Z2725,Z2725⟩⟩,⟨⟨Z493,Z4095,Z7725,Z493⟩,⟨(R u28 Z1395 28),Z5018,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2183 u122 122),Z5413,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2930 u128 128),Z6718,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4268 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5116 u20 20) u84 84),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2323,Z5513,Z2323,Z2323⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3595,Z7163,(R (R Z162 u12 12) u20 20)⟩,⟨Z1070,Z4555,Z1070,Z1070⟩,⟨Z1900,Z5232,Z1900,Z1900⟩,⟨(R u114 Z2592 114),(R Z5676 u100 100),(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 Z342 7),Z3799,(R Z7466 u80 80),(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),Z4937,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2044,Z5342,Z2044,Z2044⟩,⟨(R u62 Z2774 62),Z5833,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4137 u20 20) u84 84),Z7823,(R u76 Z576 76)⟩,⟨Z1484,(R (R Z5060 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2213,Z5436,Z2213,Z2213⟩,⟨(R u121 Z2961 121),(R Z6764 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z773,Z4320,Z773,Z773⟩,⟨(R u65 Z1701 65),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),Z5556,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6952,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4376 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R (R Z5161 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u127 Z2433 127),Z5599,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z284,Z3658,Z7265,Z284⟩,⟨Z1112,Z4623,Z1112,Z1112⟩,⟨(R Z1945 u46 46),Z5260,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2635 u55 55),Z5729,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u65 Z427 65),Z3859,Z7601,(R u65 Z427 65)⟩,⟨Z1313,Z4964,Z1313,Z1313⟩,⟨(R u57 Z2086 57),Z5366,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u119 Z2857 119),(R Z6305 u80 80),(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z635,(R (R Z4177 u20 20) u84 84),Z635,Z635⟩,⟨Z1554,(R (R Z5083 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2241,Z5464,Z2241,Z2241⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6811,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z7027,(R u1 Z37 1)⟩,⟨(R Z911 u84 84),Z4441,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1824,(R (R Z5188 u20 20) u84 84),Z1824,Z1824⟩,⟨(R (R Z2475 u46 46) u64 64),Z5622,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3710,Z7328,(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z4710,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,Z5295,Z1968,Z1968⟩,⟨Z2663,Z5763,Z2663,Z2663⟩⟩,⟨⟨Z473,(R Z3927 u100 100),Z7680,Z473⟩,⟨Z1379,Z4988,Z1379,Z1379⟩,⟨(R Z2157 u46 46),Z5387,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2902 u55 55) u64 64),Z6639,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4224,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u127 Z1594 127),(R (R Z5102 u20 20) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u76 Z2278 76),Z5485,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3183 62),Z6866,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R Z7070 u80 80),(R u65 Z70 65)⟩,⟨Z1032,(R Z4494 u100 100),Z1032,Z1032⟩,⟨Z1843,(R Z5210 u100 100),Z1843,Z1843⟩,⟨(R Z2530 u50 50),(R Z5653 u100 100),(R Z2530 u50 50),(R Z2530 u50 50)⟩⟩,⟨⟨(R u71 Z330 71),Z3756,(R Z7416 u80 80),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R (R Z4917 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),Z5327,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2741 u55 55),Z5800,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R Z518 u12 12),Z4112,Z7797,(R Z518 u12 12)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5033,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R Z2188 u122 122),Z5421,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2938 57),Z6726,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4279,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5120 u20 20) u84 84),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2332,Z5519,Z2332,Z2332⟩,⟨Z3335,Z6894,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3610,(R Z7190 u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨Z1075,Z4564,Z1075,Z1075⟩,⟨Z1908,Z5237,Z1908,Z1908⟩,⟨(R u114 Z2599 114),(R Z5684 u100 100),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z363 71),Z3806,(R Z7479 u80 80),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z4941,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2054,Z5347,Z2054,Z2054⟩,⟨(R u62 Z2787 62),Z5863,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7828,(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5064 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2222,(R Z5443 u100 100),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6774,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z783 u12 12),Z4332,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,(R (R Z5140 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z5564,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,(R Z6933 u80 80),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4350,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1744 114),(R (R Z5146 u20 20) u84 84),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2402,Z5584,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3620,Z7202,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1080,Z4590,Z1080,Z1080⟩,⟨Z1920,Z5243,Z1920,Z1920⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z5699 u100 100),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R Z386 u80 80),Z3828,Z7517,(R Z386 u80 80)⟩,⟨(R u121 Z1271 121),Z4948,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,(R Z5353 u100 100),Z2070,Z2070⟩,⟨(R u126 Z2807 126),Z6057,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z599,(R (R Z4152 u20 20) u84 84),Z7849,Z599⟩,⟨(R u62 Z1504 62),(R (R Z5070 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2228,(R Z5450 u100 100),Z2228,Z2228⟩,⟨(R u57 Z3021 57),(R Z6786 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,Z6977,(R u65 Z26 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4408,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1808,(R (R Z5168 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2440,Z5606,Z2440,Z2440⟩⟩,⟨⟨Z290,Z3674,(R Z7293 u80 80),Z290⟩,⟨(R Z1124 u94 94),Z4639,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1953,Z5270,Z1953,Z1953⟩,⟨(R u119 Z2645 119),Z5743,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z440,Z3866,Z7625,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4975,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z5373,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6435,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z649,(R (R Z4183 u20 20) u84 84),Z649,Z649⟩,⟨(R Z1579 u63 63),(R (R Z5089 u20 20) u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2247,Z5470,Z2247,Z2247⟩,⟨(R u28 Z3091 28),Z6832,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7055,(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z4456,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,(R Z5196 u100 100),Z1829,Z1829⟩,⟨Z2485,Z5629,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z318 71),Z3718,Z7349,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z4905 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1975,Z5313,Z1975,Z1975⟩,⟨Z2683,Z5771,Z2683,Z2683⟩⟩,⟨⟨(R u76 Z480 76),Z4060,Z7707,(R u76 Z480 76)⟩,⟨Z1387,(R Z4998 u100 100),Z1387,Z1387⟩,⟨Z2166,Z5394,Z2166,Z2166⟩,⟨(R u119 Z2908 119),Z6683,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4247,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1606,(R (R Z5107 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2295,Z5500,Z2295,Z2295⟩,⟨(R u127 (R u119 Z3254 119) 127),Z6876,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3583,(R Z7078 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z4523,Z1049,Z1049⟩,⟨Z1879,Z5215,Z1879,Z1879⟩,⟨(R u121 Z2544 121),(R Z5664 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3761,(R Z7439 u80 80),(R u7 Z335 7)⟩,⟨Z1223,Z4923,Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z5332,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2755,Z5814,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4127 u20 20) u84 84),Z7804,(R u76 Z526 76)⟩,⟨Z1458,Z5049,Z1458,Z1458⟩,⟨Z2200,Z5428,Z2200,Z2200⟩,⟨(R u57 Z2945 57),(R Z6749 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4300,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2344 u125 125),Z5532,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,Z6899,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R Z6939 u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4358,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1757 114),(R (R Z5152 u20 20) u84 84),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2425 u63 63),(R Z5590 u100 100),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3645,Z7223,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1098,Z4602,Z1098,Z1098⟩,⟨Z1924,(R Z5248 u100 100),Z1924,Z1924⟩,⟨Z2616,Z5713,Z2616,Z2616⟩⟩,⟨⟨(R u1 Z398 1),Z3833,Z7547,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4953,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u100 100),(R Z5358 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6143,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z620,(R (R Z4160 u20 20) u84 84),Z620,Z620⟩,⟨(R u62 Z1513 62),(R (R Z5075 u20 20) u84 84),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2234,Z5455,Z2234,Z2234⟩,⟨(R u57 Z3034 57),Z6798,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z6988,(R u65 Z30 65)⟩,⟨Z895,Z4416,Z895,Z895⟩,⟨(R Z1816 u100 100),(R (R Z5174 u20 20) u84 84),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u127 Z2446 127),Z5613,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z294,Z3689,(R Z7299 u80 80),Z294⟩,⟨Z1129,Z4659,Z1129,Z1129⟩,⟨Z1957,Z5281,Z1957,Z1957⟩,⟨(R u119 Z2651 119),Z5748,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z459,Z3875,Z7662,Z459⟩,⟨(R u28 Z1347 28),Z4980,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2121 121),Z5378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u119 Z2874 119),Z6513,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z653,Z4199,Z653,Z653⟩,⟨(R u127 Z1583 127),(R (R Z5093 u20 20) u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2254,Z5476,Z2254,Z2254⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6858,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7061,(R u65 Z63 65)⟩,⟨Z961,(R Z4469 u100 100),Z961,Z961⟩,⟨Z1833,Z5200,Z1833,Z1833⟩,⟨(R (R Z2504 u80 80) u128 128),Z5635,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3735,Z7384,(R u71 Z322 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u7 Z1984 7),Z5317,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u114 Z2703 114),Z5783,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z485,(R Z4076 u100 100),Z7714,Z485⟩,⟨(R Z1391 u92 92),Z5010,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2175,Z5401,Z2175,Z2175⟩,⟨Z2917,Z6714,Z2917,Z2917⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4262,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u28 Z1618 28),(R (R Z5112 u20 20) u84 84),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2318 u46 46),Z5506,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6886 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,Z7154,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,Z4544,Z1058,Z1058⟩,⟨Z1897,(R Z5223 u100 100),Z1897,Z1897⟩,⟨(R u121 Z2551 121),(R Z5670 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3784,(R Z7457 u80 80),(R u7 Z339 7)⟩,⟨(R Z1230 u84 84),Z4933,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2035,Z5338,Z2035,Z2035⟩,⟨Z2764,Z5829,Z2764,Z2764⟩⟩,⟨⟨Z538,(R (R Z4132 u20 20) u84 84),Z7813,Z538⟩,⟨Z1470,(R (R Z5057 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2209,Z5433,Z2209,Z2209⟩,⟨(R u121 Z2955 121),Z6756,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4308,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z5547,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6905,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z6946,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4370,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R (R Z5157 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2429,(R Z5595 u100 100),Z2429,Z2429⟩⟩,⟨⟨Z268,Z3653,Z7258,Z268⟩,⟨Z1103,Z4614,Z1103,Z1103⟩,⟨Z1931,(R Z5255 u100 100),Z1931,Z1931⟩,⟨Z2629,Z5722,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z421 65),Z3841,Z7583,(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),Z4959,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2081 u100 100),Z5363,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6245,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z629,(R (R Z4171 u20 20) u84 84),Z629,Z629⟩,⟨(R u62 Z1519 62),(R (R Z5079 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2238,Z5460,Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z6803,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7016,(R u65 Z34 65)⟩,⟨(R u114 Z908 114),Z4434,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1821,(R (R Z5184 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2461,Z5618,Z2461,Z2461⟩⟩,⟨⟨Z298,Z3696,(R Z7303 u80 80),Z298⟩,⟨(R u7 Z1141 7),Z4668,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,Z5289,Z1963,Z1963⟩,⟨(R u119 Z2657 119),Z5757,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u76 Z469 76),Z3879,Z7673,(R u76 Z469 76)⟩,⟨Z1359,Z4984,Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z5383,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,Z6575,Z2897,Z2897⟩⟩,⟨⟨(R Z675 u46 46),(R Z4208 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u127 Z1589 127),(R (R Z5098 u20 20) u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2271,Z5481,Z2271,Z2271⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6863,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,Z7066,(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z4483 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z5206,Z1837,Z1837⟩,⟨(R u57 Z2518 57),Z5647,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3741,(R Z7406 u80 80),(R u71 Z327 71)⟩,⟨Z1197,(R (R Z4913 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u7 Z1995 7),Z5322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2729,Z5793,Z2729,Z2729⟩⟩,⟨⟨(R Z514 u12 12),Z4096,Z7727,(R Z514 u12 12)⟩,⟨(R u28 Z1398 28),Z5019,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2185 u122 122),Z5415,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2933 57),Z6723,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4272,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5117 u20 20) u84 84),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2325,Z5514,Z2325,Z2325⟩,⟨Z3321,Z6890,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3596,Z7170,(R Z163 u12 12)⟩,⟨Z1072,Z4556,Z1072,Z1072⟩,⟨Z1902,Z5233,Z1902,Z1902⟩,⟨(R u114 Z2593 114),(R Z5677 u100 100),(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u7 Z343 7),Z3801,(R Z7468 u80 80),(R u7 Z343 7)⟩,⟨(R Z1234 u84 84),Z4938,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2047,Z5343,Z2047,Z2047⟩,⟨(R u62 Z2780 62),Z5845,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4138 u20 20) u84 84),Z7824,(R u76 Z581 76)⟩,⟨Z1485,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1485,Z1485⟩,⟨Z2217,Z5438,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z6765,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z774,(R Z4322 u100 100),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z5557,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z6955,(R u65 Z22 65)⟩,⟨Z859,Z4383,Z859,Z859⟩,⟨Z1790,(R (R Z5162 u20 20) u84 84),Z1790,Z1790⟩,⟨Z2434,Z5601,Z2434,Z2434⟩⟩,⟨⟨Z285,Z3661,Z7267,Z285⟩,⟨Z1114,Z4635,Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z5261,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2638 u55 55),Z5730,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u65 Z428 65),Z3860,Z7605,(R u65 Z428 65)⟩,⟨Z1322,Z4966,Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z5368,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z6329 u80 80),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z641,(R (R Z4178 u20 20) u84 84),Z641,Z641⟩,⟨Z1574,(R (R Z5084 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2242,Z5465,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6813,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7029,(R u1 Z38 1)⟩,⟨Z917,Z4444,Z917,Z917⟩,⟨Z1825,(R (R Z5190 u20 20) u84 84),Z1825,Z1825⟩,⟨(R (R Z2477 u46 46) u64 64),Z5623,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3712,Z7332,(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z4712,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1971,Z5296,Z1971,Z1971⟩,⟨Z2666,Z5764,Z2666,Z2666⟩⟩,⟨⟨Z476,(R (R Z4050 u20 20) u84 84),Z7683,Z476⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨(R Z2159 u46 46),Z5388,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2903 u55 55) u64 64),Z6653,(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩⟩,⟨⟨Z683,Z4227,Z683,Z683⟩,⟨(R u127 Z1595 127),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u76 Z2281 76),Z5486,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3192 62),Z6867,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R Z7073 u80 80),(R u65 Z71 65)⟩,⟨Z1038,(R Z4499 u100 100),Z1038,Z1038⟩,⟨Z1844,Z5211,Z1844,Z1844⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5655 u100 100),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3757,(R Z7418 u80 80),(R u71 Z331 71)⟩,⟨Z1210,(R (R Z4918 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5328 u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R Z2743 u55 55),Z5808,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨Z519,Z4115,Z7798,Z519⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5034,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2189,Z5422,Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6732,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4282,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z5122 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2334,(R Z5522 u100 100),Z2334,Z2334⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3611,(R Z7193 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,Z4575,Z1076,Z1076⟩,⟨Z1909,Z5238,Z1909,Z1909⟩,⟨(R u114 Z2602 114),(R Z5685 u100 100),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z364 71),Z3808,(R Z7480 u80 80),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z4942,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5348,Z2055,Z2055⟩,⟨(R u62 Z2792 62),Z5869,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7834,(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5065 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2223,(R Z5444 u100 100),Z2223,Z2223⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6775,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z811,Z4334,Z811,Z811⟩,⟨Z1723,(R (R Z5141 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u126 Z2393 126),Z5570,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z6925,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40166 ok40166)
